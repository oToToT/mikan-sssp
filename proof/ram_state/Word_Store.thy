section \<open>A word-addressed store with successive array allocations\<close>
theory Word_Store
  imports Word_Cells
begin

text \<open>Block identifiers and addresses of array elements fit into the
  lower half of the address space. Zero is the null handle. An allocation
  appends a block even if earlier blocks have been freed. The target
  keeps no list of lengths or proofs of validity.\<close>

record 'a memory_banks =
  allocated :: "'a"
  frontier :: "'a"
  starts :: "'a \<Rightarrow> 'a"
  slots :: "'a \<Rightarrow> 'a list"

type_synonym 'w word_store = "'w word memory_banks"
type_synonym block_list = "base_llvm_block option list"

definition in_heap :: "block_list \<Rightarrow> nat \<Rightarrow> base_llvm_block \<Rightarrow> bool" where
  "in_heap bs k xs \<longleftrightarrow> k < length bs \<and> bs!k=Some xs"

definition start_index :: "'w::len word_store \<Rightarrow> nat \<Rightarrow> nat" where
  "start_index s k = unat (starts s (of_nat (Suc k)))"

definition slot_index :: "'w::len word_store \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w word" where
  "slot_index s k i = of_nat (start_index s k + i)"

definition word_table :: "block_list \<Rightarrow> 'w::len2 word_store \<Rightarrow> bool" where
  "word_table bs s \<longleftrightarrow>
    length bs = unat (allocated s) \<and> length bs \<le> unat (frontier s) \<and>
    unat (frontier s) < max_snat LENGTH('w) \<and>
    (\<forall>k xs. in_heap bs k xs \<longrightarrow> start_index s k + length xs \<le> unat (frontier s)) \<and>
    (\<forall>k xs j ys. in_heap bs k xs \<longrightarrow> in_heap bs j ys \<longrightarrow> k < j \<longrightarrow>
       start_index s k + length xs \<le> start_index s j) \<and>
    (\<forall>k xs i. in_heap bs k xs \<longrightarrow> i < length xs \<longrightarrow>
       slots s (slot_index s k i) = flatten_value (xs!i))"

text \<open>The bank count is independent of the word length. The code
  generation proof checks it at every allocation.\<close>

definition bank_count :: nat where "bank_count = 256"

definition banks_fit :: "'w::len word_store \<Rightarrow> bool" where
  "banks_fit s \<longleftrightarrow> (\<forall>a. length (slots s a) \<le> bank_count)"

definition stores :: "llvm_memory \<Rightarrow> 'w::len2 word_store \<Rightarrow> bool" where
  "stores h s \<longleftrightarrow> word_table (heap_blocks h) s \<and> banks_fit s"

lemma small_word:
  assumes "x < max_snat LENGTH('w::len2)"
  shows "unat (of_nat x::'w word) = x"
  using assms by (simp add: unat_of_nat max_snat_def mod_less
    less_le_trans[OF _ power_increasing[OF diff_le_self]])

lemma advance_word:
  assumes "unat a + unat b < max_snat LENGTH('w::len2)"
  shows "unat ((a::'w word)+b) = unat a + unat b"
  using small_word[OF assms] by (simp add: of_nat_add)

context
  fixes bs :: block_list and s :: "'w::len2 word_store"
  assumes wt: "word_table bs s"
begin

lemma table_shape:
  "length bs = unat (allocated s)" "length bs \<le> unat (frontier s)"
  "unat (frontier s) < max_snat LENGTH('w)"
  using wt by (simp_all add: word_table_def)

lemma table_range:
  "in_heap bs k xs \<Longrightarrow> start_index s k + length xs \<le> unat (frontier s)"
  using wt unfolding word_table_def by blast

lemma table_order:
  "in_heap bs k xs \<Longrightarrow> in_heap bs j ys \<Longrightarrow> k < j \<Longrightarrow> start_index s k + length xs \<le> start_index s j"
  using wt unfolding word_table_def by blast

lemma table_slot:
  "in_heap bs k xs \<Longrightarrow> i < length xs \<Longrightarrow> slots s (slot_index s k i) = flatten_value (xs!i)"
  using wt unfolding word_table_def by blast

lemma slot_range:
  assumes "in_heap bs k xs" "i < length xs"
  shows "start_index s k + i < unat (frontier s)"
  using table_range[OF assms(1)] assms(2) by simp

lemma slot_address:
  assumes "in_heap bs k xs" "i < length xs"
  shows "unat (slot_index s k i) = start_index s k + i"
  unfolding slot_index_def by (rule small_word[OF less_trans[OF slot_range[OF assms] table_shape(3)]])

lemma slot_unique:
  assumes x: "in_heap bs k xs" "i < length xs"
    and y: "in_heap bs j ys" "l < length ys"
  shows "slot_index s k i = slot_index s j l \<longleftrightarrow> k=j \<and> i=l"
proof -
  have eq: "slot_index s k i = slot_index s j l \<longleftrightarrow> start_index s k + i = start_index s j + l"
    by (simp only: word_unat_eq_iff slot_address[OF x] slot_address[OF y])
  show ?thesis
  proof (cases k j rule: linorder_cases)
    case less then show ?thesis using table_order[OF x(1) y(1) less] x(2) unfolding eq by arith
  next
    case equal then show ?thesis unfolding eq by simp
  next
    case greater then show ?thesis using table_order[OF y(1) x(1) greater] y(2) unfolding eq by arith
  qed
qed

end

definition put_slot :: "'w::len word_store \<Rightarrow> 'w word \<Rightarrow> 'w word list \<Rightarrow> 'w word_store" where
  "put_slot s a ys = s\<lparr>slots := (slots s)(a := ys)\<rparr>"

lemma put_fields [simp]:
  "allocated (put_slot s a ys) = allocated s"
  "frontier (put_slot s a ys) = frontier s"
  "start_index (put_slot s a ys) k = start_index s k"
  "slot_index (put_slot s a ys) k i = slot_index s k i"
  "slots (put_slot s a ys) = (slots s)(a:=ys)"
  by (simp_all add: put_slot_def slot_index_def start_index_def)

lemma banks_put:
  assumes "banks_fit s" "length ys \<le> bank_count"
  shows "banks_fit (put_slot s a ys)"
  using assms unfolding banks_fit_def by simp

lemma updated_blockE:
  assumes kb: "k < length bs" and block: "in_heap (bs[k:=z]) j ys"
  obtains (same) "j=k" "z=Some ys" | (other) "j\<noteq>k" "in_heap bs j ys"
  using assms by (cases "j=k") (auto simp: in_heap_def)

lemma word_tableI:
  fixes s :: "'w::len2 word_store"
  assumes "length bs = unat (allocated s)" "length bs \<le> unat (frontier s)"
    "unat (frontier s) < max_snat LENGTH('w)"
    "\<And>k xs. in_heap bs k xs \<Longrightarrow> start_index s k + length xs \<le> unat (frontier s)"
    "\<And>k xs j ys. in_heap bs k xs \<Longrightarrow> in_heap bs j ys \<Longrightarrow> k < j \<Longrightarrow>
       start_index s k + length xs \<le> start_index s j"
    "\<And>k xs i. in_heap bs k xs \<Longrightarrow> i < length xs \<Longrightarrow>
       slots s (slot_index s k i) = flatten_value (xs!i)"
  shows "word_table bs s"
  using assms unfolding word_table_def by blast

lemma table_forget:
  assumes wt: "word_table bs s" and k: "k < length bs"
  shows "word_table (bs[k:=None]) s"
proof -
  have old: "in_heap (bs[k:=None]) j ys \<Longrightarrow> in_heap bs j ys" for j ys
    by (auto elim: updated_blockE[OF k])
  show ?thesis
    apply (rule word_tableI)
    using table_shape[OF wt] apply simp_all
    by (auto intro: table_range[OF wt] table_order[OF wt] table_slot[OF wt] old)
qed

lemma table_put:
  assumes wt: "word_table bs s" and b: "in_heap bs k xs" "i < length xs"
  shows "word_table (bs[k:=Some (xs[i:=x])]) (put_slot s (slot_index s k i) (flatten_value x))"
proof -
  let ?bs = "bs[k:=Some (xs[i:=x])]"
  have k: "k < length bs" using b by (simp add: in_heap_def)
  have old: "in_heap ?bs j ys \<Longrightarrow> \<exists>zs. in_heap bs j zs \<and> length ys = length zs" for j ys
    apply (erule updated_blockE[OF k])
    subgoal using b(1) by (auto intro!: exI[where x=xs])
    by blast
  show ?thesis
    apply (rule word_tableI)
       apply (simp_all only: put_fields length_list_update table_shape[OF wt])
    subgoal using table_shape[OF wt] by simp
    subgoal for j ys
      using old[of j ys] by (metis table_range[OF wt])
    subgoal for j ys l zs
      using old[of j ys] old[of l zs] by (metis table_order[OF wt])
    subgoal for j ys l
    proof -
      assume y: "in_heap ?bs j ys" and l: "l < length ys"
      show ?thesis
      proof (rule updated_blockE[OF k y])
        assume "j=k" "Some (xs[i:=x])=Some ys"
        then have e: "j=k" "ys=xs[i:=x]" "l<length xs" using l by auto
        show ?thesis unfolding e
          using e(3) slot_unique[OF wt b b(1) e(3)] table_slot[OF wt b(1) e(3)]
          by (cases "i=l") (auto simp: nth_list_update)
      next
        assume other: "j\<noteq>k" "in_heap bs j ys"
        then show ?thesis using slot_unique[OF wt b other(2) l] table_slot[OF wt other(2) l]
          by auto
      qed
    qed
    done
qed

definition fill_slots :: "'w::len word \<Rightarrow> 'w word \<Rightarrow> 'a \<Rightarrow> ('w word \<Rightarrow> 'a) \<Rightarrow> 'w word \<Rightarrow> 'a" where
  "fill_slots a n v f = (\<lambda>i. if a \<le> i \<and> i < a+n then v else f i)"

definition extend_store :: "'w::len word_store \<Rightarrow> 'w word \<Rightarrow> 'w word list \<Rightarrow> 'w word_store" where
  "extend_store s n v = s\<lparr>
    allocated := allocated s + 1,
    frontier := frontier s + n,
    starts := (starts s)(allocated s + 1 := frontier s),
    slots := fill_slots (frontier s) n v (slots s)\<rparr>"

lemma extend_fields [simp]:
  "allocated (extend_store s n v) = allocated s + 1"
  "frontier (extend_store s n v) = frontier s + n"
  "starts (extend_store s n v) = (starts s)(allocated s + 1 := frontier s)"
  "slots (extend_store s n v) = fill_slots (frontier s) n v (slots s)"
  by (simp_all add: extend_store_def)

lemma banks_extend:
  assumes "banks_fit s" "length v \<le> bank_count"
  shows "banks_fit (extend_store s n v)"
  using assms unfolding banks_fit_def by (auto simp: fill_slots_def)

lemma appended_blockE:
  assumes block: "in_heap (bs@[Some xs]) j ys"
  obtains (fresh) "j=length bs" "ys=xs" | (old) "j<length bs" "in_heap bs j ys"
  using assms by (cases "j<length bs") (auto simp: in_heap_def nth_append)

context
  fixes bs :: block_list and s :: "'w::len2 word_store" and n :: "'w word"
  assumes wt: "word_table bs s" and pos: "0 < unat n"
    and limit: "unat (frontier s) + unat n < max_snat LENGTH('w)"
begin

lemma next_fits: "Suc (length bs) < max_snat LENGTH('w)"
  using table_shape(2)[OF wt] pos limit by arith

lemma next_exact: "unat (allocated s + 1) = Suc (length bs)"
  using small_word[OF next_fits] by (simp add: table_shape(1)[OF wt] ac_simps)

lemma start_fresh:
  "start_index (extend_store s n v) (length bs) = unat (frontier s)"
  by (simp add: start_index_def table_shape(1)[OF wt] ac_simps)

lemma start_preserved:
  assumes k: "k < length bs"
  shows "start_index (extend_store s n v) k = start_index s k"
proof -
  have ne: "(of_nat (Suc k)::'w word) \<noteq> allocated s + 1"
    by (simp only: word_unat_eq_iff small_word[OF less_trans[OF Suc_mono[OF k] next_fits]]
          next_exact) (use k in arith)
  show ?thesis by (simp only: start_index_def extend_fields fun_upd_apply if_not_P[OF ne])
qed

lemma fresh_slot:
  assumes i: "i < unat n"
  shows "slots (extend_store s n v) (slot_index (extend_store s n v) (length bs) i) = v"
proof -
  have fits: "unat (frontier s) + i < max_snat LENGTH('w)" using i limit by arith
  show ?thesis
    by (simp only: extend_fields slot_index_def start_fresh fill_slots_def word_le_nat_alt
       word_less_nat_alt small_word[OF fits] advance_word[OF limit]) (simp add: i)
qed

lemma slot_preserved:
  assumes k: "in_heap bs k xs" "i < length xs"
  shows "slots (extend_store s n v) (slot_index (extend_store s n v) k i) = flatten_value (xs ! i)"
proof -
  have old: "k < length bs" using k by (simp add: in_heap_def)
  have neq: "\<not> (frontier s \<le> slot_index s k i)"
    using slot_range[OF wt k] by (simp only: word_le_nat_alt slot_address[OF wt k])
  have eq: "slot_index (extend_store s n v) k i = slot_index s k i"
    by (simp add: slot_index_def start_preserved[OF old])
  show ?thesis by (simp add: eq fill_slots_def neq table_slot[OF wt k])
qed

lemma table_append:
  "word_table (bs@[Some (replicate (unat n) x)]) (extend_store s n (flatten_value x))"
proof -
  let ?xs = "replicate (unat n) x"
  let ?new = "bs@[Some ?xs]"
  let ?s = "extend_store s n (flatten_value x)"
  have old: "in_heap bs j ys" if "in_heap ?new j ys" "j < length bs" for j ys
    using that by (simp add: in_heap_def nth_append)
  have small: "k \<le> length bs" if "in_heap ?new k xs" for k xs
    using that by (simp add: in_heap_def)
  show ?thesis
  proof (rule word_tableI)
    show "length ?new = unat (allocated ?s)" by (simp only: extend_fields next_exact) simp
    show "length ?new \<le> unat (frontier ?s)"
      using table_shape(2)[OF wt] pos by (simp add: advance_word[OF limit])
    show "unat (frontier ?s) < max_snat LENGTH('w)" by (simp only: extend_fields advance_word[OF limit] limit)
    fix k xs assume k: "in_heap ?new k xs"
    show "start_index ?s k + length xs \<le> unat (frontier ?s)"
      apply (rule appended_blockE[OF k])
      subgoal by (simp add: start_fresh advance_word[OF limit])
      subgoal by (simp add: start_preserved advance_word[OF limit]
            order_trans[OF table_range[OF wt] le_add1])
      done
    show "start_index ?s k + length xs \<le> start_index ?s j"
      if j: "in_heap ?new j ys" and kj: "k<j" for j ys
    proof -
      have kb: "k<length bs" using kj small[OF j] by simp
      have ko: "in_heap bs k xs" by (rule old[OF k kb])
      show ?thesis
        apply (rule appended_blockE[OF j])
        subgoal by (simp add: start_preserved[OF kb] start_fresh table_range[OF wt ko])
        subgoal by (simp add: start_preserved[OF kb] start_preserved table_order[OF wt ko _ kj])
        done
    qed
    show "slots ?s (slot_index ?s k i) = flatten_value (xs!i)" if "i<length xs" for i
      apply (rule appended_blockE[OF k])
      subgoal using that by (simp add: fresh_slot del: extend_fields)
      subgoal using that by (simp add: slot_preserved del: extend_fields)
      done
  qed
qed

end

text \<open>A range update is a loop of individual indexed writes.
  Unused memory can start with arbitrary contents.\<close>

fun fill_writes :: "nat \<Rightarrow> 'w::len word \<Rightarrow> 'a \<Rightarrow> ('w word \<Rightarrow> 'a) \<Rightarrow> 'w word \<Rightarrow> 'a" where
  "fill_writes 0 a v f = f"
| "fill_writes (Suc n) a v f = (fill_writes n a v f)(a+of_nat n:=v)"

lemma fill_writes_exact:
  fixes a :: "'w::len2 word"
  assumes bound: "unat a + n < max_snat LENGTH('w)"
  shows "fill_writes n a v f = fill_slots a (of_nat n) v f"
proof -
  have eq: "fill_writes n a v f i =
    (if unat a \<le> unat i \<and> unat i < unat a+n then v else f i)" for i
    using bound
  proof (induction n)
    case 0 then show ?case by auto
  next
    case (Suc n)
    have old: "unat a + n < max_snat LENGTH('w)" using Suc.prems by simp
    have endp: "unat (a+of_nat n) = unat a + n"
      using small_word[OF old] by (simp add: of_nat_add)
    show ?case by (simp only: fill_writes.simps fun_upd_apply Suc.IH[OF old] word_unat_eq_iff endp)
      (auto split: if_splits)
  qed
  have endp: "unat (a+of_nat n) = unat a + n"
    using small_word[OF bound] by (simp add: of_nat_add)
  show ?thesis
    by (rule ext, simp only: eq fill_slots_def word_le_nat_alt word_less_nat_alt endp)
qed

lemma fill_slots_loop:
  fixes a :: "'w::len2 word"
  assumes "unat a + unat n < max_snat LENGTH('w)"
  shows "fill_slots a n v f = fill_writes (unat n) a v f"
  using fill_writes_exact[OF assms, of v f] by simp

end
