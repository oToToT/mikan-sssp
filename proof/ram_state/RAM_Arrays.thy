section \<open>Arrays using just word indices, handles and direct table accesses\<close>
theory RAM_Arrays
  imports LLVM_Array_Steps
begin

definition ram_address :: "'w::len word_store \<Rightarrow> 'w handle_words \<Rightarrow> 'w word \<Rightarrow> 'w word" where
  "ram_address s p j = starts s (fst p) + (snd p + j)"

definition ram_nth :: "'w::len2 handle_words \<Rightarrow> 'w word \<Rightarrow> ('w,'v::ram_fields) ram_prog" where
  "ram_nth p j = M.M (\<lambda>s. SUCC (read_fields (slots s (ram_address s p j))) 2 s)"

definition ram_upd :: "'w::len2 handle_words \<Rightarrow> 'w word \<Rightarrow> 'v::ram_fields \<Rightarrow> ('w,'w handle_words) ram_prog" where
  "ram_upd p j v = M.M (\<lambda>s. SUCC p 2 (put_slot s (ram_address s p j) (write_fields v)))"

definition ram_new :: "'v::ram_fields itself \<Rightarrow> 'w::len2 word \<Rightarrow> ('w,'w handle_words) ram_prog" where
  "ram_new TYPE('v) n = M.M (\<lambda>s.
    if n=0 then SUCC (0,0) 2 s
    else SUCC (allocated s + 1, 0) (2 + unat n)
             (extend_store s n (replicate (field_count TYPE('v)) 0)))"

definition ram_release :: "'w::len2 handle_words \<Rightarrow> ('w,unit) ram_prog" where
  "ram_release p = M.M (\<lambda>s. SUCC () (if fst p=0 then 2 else 3) s)"

lemma address_eq:
  fixes j :: "'w::len2 word"
  assumes nn: "0 \<le> i+sint j"
  shows "ram_address s (word_handle (element_ptr k i)) j = slot_index s k (nat (i+sint j))"
proof -
  have eq: "(of_nat (nat (i+sint j))::'w word) = word_of_int i + j"
    using nn by (metis of_int_add of_int_of_nat_eq of_nat_nat word_sint.Rep_inverse)
  show ?thesis
    by (simp add: ram_address_def word_handle_def handle_of_def slot_index_def
        start_index_def of_nat_add eq)
qed

lemma ram_nth_direct:
  fixes j :: "'w::len2 word" and p :: "'a::llvm_rep ptr" and q :: "'w handle_words"
  assumes codec: "word_codec TYPE('w) (R::'a \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)" and hdl: "handle_rel p q"
  shows "ram_rel R (array_nth p j) (ram_nth q j)"
proof (rule ram_relI)
  fix h x c h' and s :: "'w word_store"
  assume read: "run (array_nth p j) h = SUCC x c h'" and mem: "stores h s"
  obtain k i xs where parts: "p=element_ptr k i" "in_heap (heap_blocks h) k xs"
    "0 \<le> i+sint j" "nat (i+sint j) < length xs"
    "llvm_val.the_val (to_val x) = xs!nat (i+sint j)" "h'=h" "charges c=2"
    by (rule source_read[OF read])
  have table: "word_table (heap_blocks h) s" using mem by (simp add: stores_def)
  have addr: "ram_address s q j = slot_index s k (nat (i+sint j))"
    by (simp only: hdl[unfolded handle_rel_def, symmetric] parts(1) address_eq[OF parts(3)])
  have cells: "slots s (ram_address s q j) = value_words x"
    by (simp only: addr table_slot[OF table parts(2,4)] value_words_def parts(5))
  have val: "R x (read_fields (value_words x::'w word list))"
    using codec by (simp add: word_codec_def Let_def)
  show "\<exists>y s'. run (ram_nth q j) s = SUCC y (charges c) s' \<and> R x y \<and> stores h' s' \<and>
      unat (frontier s') \<le> unat (frontier s) + charges c"
    using parts(6,7) mem val by (simp add: ram_nth_def cells)
qed

lemma ram_nth_transfer:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)"
  shows "rel_fun handle_rel (rel_fun (=) (ram_rel R))
      (array_nth :: 'a ptr \<Rightarrow> 'w word \<Rightarrow> _) ram_nth"
  by (rule rel_funI, rule rel_funI) (simp add: ram_nth_direct[OF codec])

lemma ram_upd_direct:
  fixes j :: "'w::len2 word" and p :: "'a::llvm_rep ptr" and q :: "'w handle_words"
  assumes codec: "word_codec TYPE('w) (R::'a \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)"
    and bound: "field_count TYPE('b) \<le> bank_count"
    and hdl: "handle_rel p q" and val: "R x y"
  shows "ram_rel handle_rel (array_upd p j x) (ram_upd q j y)"
proof (rule ram_relI)
  fix h p' c h' and s :: "'w word_store"
  assume step: "run (array_upd p j x) h = SUCC p' c h'" and mem: "stores h s"
  obtain k i xs where parts: "p=element_ptr k i" "in_heap (heap_blocks h) k xs"
    "0 \<le> i+sint j" "nat (i+sint j) < length xs"
    "heap_blocks h'=(heap_blocks h)[k:=Some (xs[nat (i+sint j):=llvm_val.the_val (to_val x)])]"
    "p'=p" "charges c=2" by (rule source_write[OF step])
  have table: "word_table (heap_blocks h) s" and banks: "banks_fit s"
    using mem by (simp_all add: stores_def)
  have addr: "ram_address s q j = slot_index s k (nat (i+sint j))"
    by (simp only: hdl[unfolded handle_rel_def, symmetric] parts(1) address_eq[OF parts(3)])
  have fields: "(write_fields y::'w word list) = value_words x"
    using codec val unfolding word_codec_def by (metis)
  have fit: "length (value_words x::'w word list) \<le> bank_count"
    using codec bound by (simp add: word_codec_def Let_def)
  have out: "stores h' (put_slot s (ram_address s q j) (write_fields y))"
    by (simp only: stores_def parts(5) addr fields value_words_def table_put[OF table parts(2,4)]
       banks_put[OF banks fit[unfolded value_words_def]] simp_thms)
  show "\<exists>z s'. run (ram_upd q j y) s = SUCC z (charges c) s' \<and> handle_rel p' z \<and> stores h' s' \<and>
      unat (frontier s') \<le> unat (frontier s) + charges c"
    by (simp add: ram_upd_def parts(6,7) hdl out)
qed

lemma ram_upd_transfer:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)"
    and bound: "field_count TYPE('b) \<le> bank_count"
  shows "rel_fun handle_rel (rel_fun (=) (rel_fun R (ram_rel handle_rel)))
      (array_upd :: 'a ptr \<Rightarrow> 'w word \<Rightarrow> _) ram_upd"
  by (rule rel_funI, rule rel_funI, rule rel_funI) (simp add: ram_upd_direct[OF codec bound])

lemma ram_new_direct:
  fixes n :: "'w::len2 word"
  assumes codec: "word_codec TYPE('w) (R::'a::llvm_rep \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)"
    and size: "field_count TYPE('b) \<le> bank_count"
  shows "ram_rel handle_rel (narray_new TYPE('a) n) (ram_new TYPE('b) n)"
proof (rule ram_relI)
  fix h p c h' and s :: "'w word_store"
  assume act: "run (narray_new TYPE('a) n) h = SUCC p c h'" and mem: "stores h s"
    and room: "room_for s c"
  note new = source_new[OF act]
  have table: "word_table (heap_blocks h) s" and banks: "banks_fit s"
    using mem by (simp_all add: stores_def)
  show "\<exists>y s'. run (ram_new TYPE('b) n) s = SUCC y (charges c) s' \<and> handle_rel p y \<and> stores h' s' \<and>
      unat (frontier s') \<le> unat (frontier s) + charges c"
  proof (cases "n=0")
    case True
    then show ?thesis using mem new by (simp add: ram_new_def handle_rel_def)
  next
    case False
    let ?v = "replicate (field_count TYPE('b)) (0::'w word)"
    have pos: "0<unat n" using False by (simp add: unat_gt_0)
    have lim: "unat (frontier s) + unat n < max_snat LENGTH('w)"
      using room unfolding room_for_def new(1) by arith
    have z: "?v = flatten_value (llvm_val.the_val (to_val (init::'a)))"
      using codec by (simp add: word_codec_def value_words_def)
    have app: "heap_blocks h'=heap_blocks h @
           [Some (replicate (unat n) (llvm_val.the_val (to_val (init::'a))))]"
      and p: "p=PTR (block_root (length (heap_blocks h)))"
      using new False by (auto simp: if_splits)
    have fresh: "stores h' (extend_store s n ?v)"
      unfolding stores_def
      apply (intro conjI)
      subgoal by (simp only: app z table_append[OF table pos lim])
      by (rule banks_extend[OF banks]) (simp add: size)
    have ptr: "handle_rel p (allocated s + 1,0)"
      by (simp only: handle_rel_def p handle_root table_shape(1)[OF table]) (simp add: ac_simps)
    show ?thesis by (simp add: ram_new_def False new(1) ptr fresh advance_word[OF lim])
  qed
qed

lemma ram_new_transfer:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)"
    and bound: "field_count TYPE('b) \<le> bank_count"
  shows "rel_fun (=) (ram_rel handle_rel)
       (narray_new TYPE('a) :: 'w word \<Rightarrow> _) (ram_new TYPE('b))"
  by (rule rel_funI) (simp add: ram_new_direct[OF codec bound])

lemma ram_free_direct:
  assumes ptr: "handle_rel p (q::'w::len2 handle_words)"
  shows "ram_rel (=) (narray_free p) (ram_release q)"
proof (rule ram_relI)
  fix h x c h' and s :: "'w word_store"
  assume ok: "run (narray_free p) h = SUCC x c h'" and mem: "stores h s"
  have table: "word_table (heap_blocks h) s" and banks: "banks_fit s"
    using mem by (simp_all add: stores_def)
  show "\<exists>y s'. run (ram_release q) s = SUCC y (charges c) s' \<and> x=y \<and> stores h' s' \<and>
      unat (frontier s') \<le> unat (frontier s) + charges c"
  proof (rule source_free[OF ok])
    assume a: "p=null" "h'=h" "charges c=2"
    show ?thesis using ptr mem by (auto simp: a handle_rel_def ram_release_def)
  next
    fix k xs
    assume a: "p=PTR (block_root k)" "in_heap (heap_blocks h) k xs"
      "heap_blocks h'=(heap_blocks h)[k:=None]" "charges c=3"
    have k: "k < length (heap_blocks h)" using a by (simp add: in_heap_def)
    have limit: "Suc k < max_snat LENGTH('w)"
      using k table_shape(2,3)[OF table] by arith
    have valid: "fst q \<noteq> 0"
      using ptr a(1) small_word[OF limit] by (auto simp: handle_rel_def)
    have post: "stores h' s"
      by (simp only: stores_def a(3) table_forget[OF table k] banks simp_thms)
    show ?thesis by (simp add: ram_release_def valid a(4) post)
  qed
qed

lemma ram_free_transfer:
  "rel_fun handle_rel (ram_rel (=)) narray_free ram_release"
  by (rule rel_funI, rule ram_free_direct)

lemma ram_newo_transfer:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'b::ram_fields \<Rightarrow> bool)"
    and bound: "field_count TYPE('b) \<le> bank_count"
  shows "rel_fun (=) (ram_rel handle_rel)
       (narrayo_new TYPE('a) :: 'w word \<Rightarrow> _) (ram_new TYPE('b))"
  by (rule rel_funI, unfold narrayo_new_def) (simp add: ram_new_direct[OF codec bound])

end
