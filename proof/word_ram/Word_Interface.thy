section \<open>Edge lists and answers in word-addressed memory\<close>
theory Word_Interface
  imports "Mikan_RAM_State.Word_Sim" "Mikan_Cycle.Cycle_Entry" "Mikan_LLVM_Run.Read_Witness"
begin
hide_const (open) Correctness.cost

lemma flag_codec:
  "word_codec TYPE('w::len2) ((=)::1 word \<Rightarrow> _)"
  by (rule scalar_codec) (simp add: Suc_le_eq)

text \<open>The reply of the LLVM program and of the word program: the tag with the arrays of
  marks and distances, and the length and array of the cycle.\<close>

abbreviation reply_rel where
  "reply_rel \<equiv> rel_prod (rel_prod (=) (rel_prod handle_rel handle_rel))
                   (rel_prod (=) handle_rel)"

type_synonym 'w ram_reply =
  "('w word \<times> 'w handle_words \<times> 'w handle_words) \<times> 'w word \<times> 'w handle_words"

definition input_handle :: "nat \<Rightarrow> 'w::len2 handle_words" where
  "input_handle m = (if m=0 then (0,0) else (1,0))"

definition input_store :: "'w::len2 itself \<Rightarrow> arc list \<Rightarrow> 'w word_store" where
  "input_store TYPE('w) A = \<lparr>
    allocated = (if A=[] then 0 else 1), frontier = of_nat (length A),
    starts = (\<lambda>_. 0), slots = (\<lambda>i. if unat i < length A then
      write_fields ((word_edges A::'w word_edge list) ! unat i) else [])\<rparr>"

text \<open>The input is laid down in the first rows of arbitrary memory.
  Initializing the optional first block entry costs at most one write.\<close>

definition flat_input :: "'w::len2 itself \<Rightarrow> arc list \<Rightarrow> ('w word \<Rightarrow> 'w word) \<Rightarrow> 'w flat_store" where
  "flat_input TYPE('w) A f = \<lparr>
    num_blocks = (if A=[] then 0 else 1), high_water = of_nat (length A),
    ram_cells = write_rows 0 (length A)
      (\<lambda>i. write_fields ((word_edges A::'w word_edge list)!i)) (f(cell_addr 1 0 := 0))\<rparr>"

definition read_slots ::
  "'w::len2 flat_store \<Rightarrow> 'w handle_words \<Rightarrow> nat \<Rightarrow> 'a::ram_fields list" where
  "read_slots t p n =
     map (\<lambda>i. field_load t (ram_address t p (of_nat i))) [0..<n]"

definition ram_edges :: "'w::len2 flat_store \<Rightarrow> 'w handle_words \<Rightarrow> nat \<Rightarrow> arc list" where
  "ram_edges t p k = map (\<lambda>(u,v,w). (unat u,unat v,sint w))
                         (read_slots t p k :: 'w word_edge list)"

definition ram_answer :: "'w::len2 flat_store \<Rightarrow> nat \<Rightarrow> 'w ram_reply \<Rightarrow> wpub_result \<times> nat \<times> arc list" where
  "ram_answer t n r =
    (case r of ((tag,bs,ds),k,zs) \<Rightarrow>
     ((unat tag, if unat tag=3 then
         (map to_bool (read_slots t bs n::1 word list), map sint (read_slots t ds n::'w word list)) else ([],[])),
           unat k, ram_edges t zs (unat k)))"

lemma input_handle_eq:
  "word_handle (array_base (word_edges A::'w::len2 word_edge list)) = input_handle (length A)"
  by (simp add: array_base_def word_edges_def input_handle_def)

lemma pair_equality: "rel_prod (=) (=) = (=)" by (intro ext) (auto simp: prod.rel_eq)

lemma codec_edge:
  "word_codec TYPE('w::len2) ((=)::'w word_edge \<Rightarrow> _)"
  by (simp only: pair_equality[symmetric]) (intro pair_codec scalar_codec order_refl)

lemma edge_fields:
  fixes x :: "'w::len2 word_edge"
  shows "value_words x = (write_fields x::'w word list)"
    "length (write_fields x::'w word list) = 3"
  by (cases x, simp add: write_fields_def field_list_prod_def field_list_word_def)+

lemma input_banks: "banks_fit (input_store TYPE('w::len2) A)"
  by (simp add: banks_fit_def input_store_def edge_fields(2) bank_count_def)

lemma input_table:
  assumes bound: "length A < max_snat LENGTH('w::len2)"
  shows "word_table (heap_blocks (array_memory (word_edges A::'w word_edge list)))
             (input_store TYPE('w) A)"
proof (cases "A=[]")
  case True then show ?thesis using bound
    by (simp add: input_store_def word_table_def array_memory_def llvm_empty_memory_def
       ab.ba.empty_memory_def in_heap_def word_edges_def)
next
  case False
  let ?s = "input_store TYPE('w) A"
  let ?ys = "word_edges A::'w word_edge list"
  let ?bs = "heap_blocks (array_memory ?ys)"
  have ne: "?ys\<noteq>[]" and len: "length ?ys=length A" using False by (simp_all add: word_edges_def)
  have bs: "?bs = [Some (initial_values ?ys)]" by (simp add: array_memory_def ne)
  have shape: "length ?bs = unat (allocated ?s)" "length ?bs \<le> unat (memory_banks.frontier ?s)"
    "unat (memory_banks.frontier ?s) < max_snat LENGTH('w)"
    using False bound small_word[OF bound] unfolding bs by (simp_all add: input_store_def)
  have one: "k=0 \<and> xs=initial_values ?ys" if "in_heap ?bs k xs" for k xs
    using that unfolding bs by (auto simp: in_heap_def)
  show ?thesis
  proof (rule word_tableI[OF shape])
    fix k xs assume k: "in_heap ?bs k xs"
    note loc = conjunct1[OF one[OF k]] conjunct2[OF one[OF k]]
    show "start_index ?s k + length xs \<le> unat (memory_banks.frontier ?s)"
      by (simp add: loc input_store_def start_index_def len small_word[OF bound])
    show "start_index ?s k + length xs \<le> start_index ?s j"
      if j: "in_heap ?bs j ys" "k<j" for j ys using j one[OF j(1)] by simp
    show "slots ?s (slot_index ?s k i) = flatten_value (xs!i)" if i: "i<length xs" for i
    proof -
      have il: "i<length A" using i by (simp add: loc len)
      have idx: "unat (of_nat i::'w word) = i" by (rule small_word[OF less_trans[OF il bound]])
      show ?thesis
        by (simp add: input_store_def slot_index_def start_index_def loc idx il nth_map
              len edge_fields(1)[symmetric] value_words_def)
    qed
  qed
qed

lemma input_layout:
  assumes fit: "rows_fit TYPE('w::len2) (length A)"
  shows "layout (input_store TYPE('w) A) (flat_input TYPE('w) A f)"
proof -
  let ?s = "input_store TYPE('w) A"
  let ?m = "flat_input TYPE('w) A f"
  let ?v = "\<lambda>i. write_fields ((word_edges A::'w word_edge list)!i)::'w word list"
  let ?f = "f(cell_addr 1 0 := 0)"
  have top: "unat (memory_banks.frontier ?s) = length A"
    by (simp add: input_store_def small_word[OF rows_index[OF fit]])
  have sizes: "length (?v i) \<le> bank_count" for i by (simp add: edge_fields(2) bank_count_def)
  have room: "unat (0::'w word) + length A \<le> length A" by simp
  show ?thesis unfolding layout_def
  proof (intro conjI allI impI)
    show "allocated ?s = num_blocks ?m" "memory_banks.frontier ?s = high_water ?m"
      by (simp_all add: input_store_def flat_input_def)
    fix a :: "'w word" assume lo: "0 < unat a" and hi: "unat a \<le> unat (allocated ?s)"
    have pos: "A\<noteq>[]" using lo hi by (auto simp: input_store_def split: if_splits)
    have eq: "a=1" using lo hi pos by (simp add: word_unat_eq_iff input_store_def)
    have bound: "unat (1::'w word) \<le> length A" using pos by simp
    have keep: "write_rows (0::'w word) (length A) ?v ?f (cell_addr 1 0) = ?f (cell_addr 1 0)"
      by (rule write_rows_keep[where xs="?v", OF fit room sizes bound zero_le disjI1[OF refl]])
    show "ram_cells ?m (cell_addr a 0) = starts ?s a"
      by (simp add: eq flat_input_def keep input_store_def)
  next
    fix a j assume hi: "unat a < unat (memory_banks.frontier ?s)" and j: "j < length (slots ?s a)"
    have idx: "unat a < length A" using hi by (simp only: top)
    have row: "slots ?s a = ?v (unat a)" by (simp add: input_store_def idx)
    have offset: "unat a = unat (0::'w word) + unat a" by simp
    have hit: "write_rows 0 (length A) ?v ?f (cell_addr a (Suc j)) = ?v (unat a) ! j"
      by (rule write_rows_data[where xs="?v", OF fit room sizes idx offset j[unfolded row]])
    show "ram_cells ?m (cell_addr a (Suc j)) = slots ?s a ! j"
      by (simp add: flat_input_def hit row)
  qed
qed

lemma input_state:
  assumes fit: "rows_fit TYPE('w::len2) (length A)"
  shows "materializes (array_memory (word_edges A::'w word_edge list)) (flat_input TYPE('w) A f)"
  unfolding materializes_def stores_def
  by (rule exI[where x="input_store TYPE('w) A"])
     (simp only: input_table[OF rows_index[OF fit]] input_banks input_layout[OF fit] simp_thms)

lemma read_slots_match:
  fixes p :: "'a::{llvm_rep,ram_fields} ptr" and t :: "'w::len2 flat_store"
  assumes mem: "materializes h t" and rep: "stored_block h p ys"
    and codec: "word_codec TYPE('w) ((=)::'a \<Rightarrow> _)"
  shows "read_slots t (word_handle p) (length ys) = ys"
proof (cases "ys=[]")
  case True then show ?thesis by (simp add: read_slots_def)
next
  case False
  obtain k where p: "p = PTR (block_root k)" and live: "in_heap (heap_blocks h) k (initial_values ys)"
    using rep False by (auto simp: stored_block_def in_heap_def)
  obtain s where tab: "word_table (heap_blocks h) s" and L: "layout s t"
    using mem unfolding materializes_def stores_def by blast
  have nth: "field_load t (ram_address t (word_handle p) (of_nat i)) = ys!i"
    if i: "i<length ys" for i
  proof -
    have ptr: "ram_address t (word_handle p) (of_nat i) = slot_index s k i"
      by (simp add: p ram_address_def slot_index_def start_index_def of_nat_add
            layout_start[OF L tab live, simplified of_nat_Suc])
    have len: "i < length (initial_values ys)" using i by simp
    have hit: "llvm_val.the_val (to_val (ys!i)) = initial_values ys ! i"
      by (simp add: nth_map i)
    show ?thesis unfolding ptr by (rule sym, rule field_load_at[OF L tab live len hit codec])
  qed
  show ?thesis
    by (rule nth_equalityI) (auto simp: read_slots_def nth_map nth)
qed

lemma preserved_edges:
  fixes t :: "'w::len2 flat_store"
  assumes mem: "materializes h t"
    and rep: "stored_block h (array_base (word_edges A)) (word_edges A::'w word_edge list)"
    and fit: "mag A < max_snat LENGTH('w)"
  shows "ram_edges t (input_handle (length A)) (length A) = A"
proof -
  have len: "length (word_edges A::'w word_edge list)=length A" by (simp add: word_edges_def)
  have read: "read_slots t (input_handle (length A)) (length A) = (word_edges A::'w word_edge list)"
    using read_slots_match[OF mem rep codec_edge] by (simp only: input_handle_eq len)
  show ?thesis
    unfolding ram_edges_def read
    using pack_edges[OF fit]
    by (induction rule: list_rel_induct)
       (auto simp: sint_rel_def sint.rel_def in_br_conv dest: unpack_index)
qed

lemma cycle_count:
  assumes c: "witness_contract n A s (z,k,xs)"
  shows "length xs = k"
  using c unfolding witness_contract_def reported_cycle_def by (auto split: if_splits)

lemma suppress_unused:
  assumes c: "witness_contract n A s ((t,p,q),k,zs)" and tag: "t\<noteq>3"
  shows "witness_contract n A s ((t,[],[]),k,zs)"
proof -
  have small: "t=0 \<or> t=1" using c tag
    by (auto simp: witness_contract_def public_contract_def wpub_layout_def)
  then show ?thesis
    by (elim disjE; use c in \<open>auto simp: witness_contract_def public_contract_def wpub_layout_def
       wpub_observe_def split: if_splits\<close>)
qed

type_synonym 'w reply_data = "1 word list \<times> 'w word list \<times> 'w word_edge list"

definition reply_arrays :: "'w::len2 flat_store \<Rightarrow> nat \<Rightarrow> 'w ram_reply \<Rightarrow> 'w reply_data" where
  "reply_arrays t n r = (case r of ((a,bs,ds),k,zs) \<Rightarrow>
     (if unat a=3 then read_slots t bs n else [],
      if unat a=3 then read_slots t ds n else [], read_slots t zs (unat k)))"

lemma arrays_from_blocks:
  fixes x :: "'w::len2 word_reply" and t :: "'w flat_store"
  assumes mem: "materializes h t" and rep: "readable_reply h x" and rel: "reply_rel x r"
    and c: "witness_contract n A s (read_witness h x)"
  shows "reply_arrays t n r = (case x of ((a,bs,ds),k,zs) \<Rightarrow>
     (if unat a=3 then read_block h bs else [],
      if unat a=3 then read_block h ds else [], read_block h zs))"
proof -
  obtain a bs ds k p where x: "x=((a,bs,ds),k,p)"
    by (cases x; rename_tac b c d; case_tac b; auto)
  have r: "r=((a,word_handle bs,word_handle ds),k,word_handle p)"
    using rel by (auto simp: x handle_rel_def rel_prod_conv)
  have readable: "readable_block h bs" "readable_block h ds" "readable_block h p"
    using rep by (simp_all add: x readable_reply_def)
  note spec = c[unfolded x read_witness_def prod.case]
  have len: "length (read_block h p) = unat k"
    using cycle_count[OF spec] by (simp add: read_edges_def)
  note edges = read_slots_match[OF mem readable(3) codec_edge, unfolded len]
  show ?thesis
  proof (cases "unat a=3")
    case True
    then have n: "length (read_block h bs) = n" "length (read_block h ds) = n"
      using spec by (auto simp: witness_contract_def public_contract_def wpub_layout_def)
    note marks = read_slots_match[OF mem readable(1) flag_codec, unfolded n(1)]
    note dists = read_slots_match[OF mem readable(2) scalar_codec[OF order_refl], unfolded n(2)]
    show ?thesis by (simp only: r x reply_arrays_def prod.case if_P[OF True] marks dists edges)
  next
    case False
    show ?thesis by (simp only: r x reply_arrays_def prod.case if_not_P[OF False] edges)
  qed
qed

definition decode_arrays ::
    "'w::len2 word \<Rightarrow> 'w word \<Rightarrow> 'w reply_data \<Rightarrow> wpub_result \<times> nat \<times> arc list" where
  "decode_arrays a k arrays = (case arrays of (bs,ds,zs) \<Rightarrow>
     ((unat a, map to_bool bs, map sint ds), unat k,
             map (\<lambda>(u,v,z). (unat u,unat v,sint z)) zs))"

lemma ram_answer_arrays:
  "ram_answer t n ((a,bs,ds),k,p) =
    decode_arrays a k (reply_arrays t n ((a,bs,ds),k,p))"
  by (simp add: ram_answer_def decode_arrays_def reply_arrays_def ram_edges_def split: if_splits)

lemma read_ram_result:
  fixes t :: "'w::len2 flat_store" and r :: "'w word_reply"
  assumes mem: "materializes h t" and rep: "readable_reply h r" and rel: "reply_rel r u"
    and c: "witness_contract n A s (read_witness h r)"
  shows "witness_contract n A s (ram_answer t n u)"
proof -
  obtain a bs ds k p where r: "r=((a,bs,ds),k,p)"
    by (cases r; rename_tac b c d; case_tac b; auto)
  have u: "u=((a,word_handle bs,word_handle ds),k,word_handle p)"
    using rel by (auto simp: r handle_rel_def rel_prod_conv)
  note spec = c[unfolded r read_witness_def prod.case]
  note arrays = arrays_from_blocks[OF mem rep rel c, unfolded r u prod.case]
  show ?thesis
  proof (cases "unat a = 3")
    case True
    show ?thesis using spec
      by (simp only: u ram_answer_arrays arrays if_P[OF True] decode_arrays_def prod.case read_edges_def)
  next
    case False
    show ?thesis using suppress_unused[OF spec False]
      by (simp only: u ram_answer_arrays arrays if_not_P[OF False] decode_arrays_def prod.case list.map read_edges_def)
  qed
qed

end
