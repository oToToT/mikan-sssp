section \<open>Reserving the upper half of memory for the result\<close>
theory Output_Zone
  imports Step_Bounds
begin

text \<open>Once the solver returns, its stack is no longer needed.
  The lower half of memory contains all live blocks. The upper half
  can hold an output buffer with consecutive addresses.\<close>

definition upper :: "'w::len2 itself \<Rightarrow> nat \<Rightarrow> 'w word" where
  "upper TYPE('w) i = of_nat (max_snat LENGTH('w)) + of_nat i"

lemma upper_exact:
  assumes i: "i < max_snat LENGTH('w::len2)"
  shows "unat (upper TYPE('w) i) = max_snat LENGTH('w) + i"
proof -
  have twice: "max_snat LENGTH('w) + max_snat LENGTH('w) = 2 ^ LENGTH('w)"
    by (simp add: max_snat_def flip: mult_2 power_Suc)
  have small: "max_snat LENGTH('w)+i < 2^LENGTH('w)"
    using i by (simp only: twice[symmetric])
  show ?thesis by (simp only: upper_def of_nat_add[symmetric] unat_of_nat mod_less[OF small])
qed

lemma upper_unique:
  assumes i: "i < max_snat LENGTH('w::len2)" and j: "j < max_snat LENGTH('w)"
  shows "upper TYPE('w) i = upper TYPE('w) j \<longleftrightarrow> i=j"
  by (simp only: word_unat_eq_iff upper_exact[OF i] upper_exact[OF j] add_left_cancel)

definition same_lower :: "'w::len2 flat_store \<Rightarrow> 'w flat_store \<Rightarrow> bool" where
  "same_lower t v \<longleftrightarrow> num_blocks v = num_blocks t \<and> high_water v = high_water t \<and>
     (\<forall>p. unat p < max_snat LENGTH('w) \<longrightarrow> ram_cells v p = ram_cells t p)"

lemma same_lower_refl [simp]: "same_lower t t" by (simp add: same_lower_def)
lemma same_lower_trans: "same_lower t u \<Longrightarrow> same_lower u v \<Longrightarrow> same_lower t v"
  by (auto simp: same_lower_def)

lemma lower_field:
  fixes t :: "'w::len2 flat_store"
  assumes eq: "same_lower t v" and fit: "rows_fit TYPE('w) (unat (high_water t))"
    and row: "unat p \<le> unat (high_water t)" and column: "j \<le> bank_count"
  shows "ram_cells v (cell_addr p j) = ram_cells t (cell_addr p j)"
proof -
  have below: "row_stride * unat p + j < max_snat LENGTH('w)"
    by (rule less_trans[OF below_next_row[OF le_imp_less_Suc[OF row] column] fit[unfolded rows_fit_def]])
  then have "unat (cell_addr p j) < max_snat LENGTH('w)" by (simp only: cell_exact[OF fit row column])
  then show ?thesis using eq unfolding same_lower_def by blast
qed

lemma lower_store:
  fixes t :: "'w::len2 flat_store"
  assumes eq: "same_lower t v" and fit: "rows_fit TYPE('w) (unat (high_water t))"
    and mem: "materializes h t"
  shows "materializes h v"
proof -
  obtain s where store: "stores h s" and L: "layout s t" using mem unfolding materializes_def by blast
  have blocks: "unat (num_blocks t) \<le> unat (high_water t)" by (rule materialized_shape[OF mem])
  have sz: "length (slots s a) \<le> bank_count" for a
    using store unfolding stores_def banks_fit_def by blast
  have tgt: "layout s v"
  proof (unfold layout_def, intro conjI allI impI)
    show "allocated s = num_blocks v" "frontier s = high_water v"
      using layout_regs[OF L] eq by (simp_all add: same_lower_def)
    fix a :: "'w word" assume lo: "0<unat a" and hi: "unat a \<le> unat (allocated s)"
    have row: "unat a \<le> unat (high_water t)" using hi blocks layout_regs[OF L] by simp
    show "ram_cells v (cell_addr a 0) = starts s a"
      by (subst lower_field[OF eq fit row zero_le]) (use L lo hi in \<open>unfold layout_def, blast\<close>)
  next
    fix a :: "'w word" and j :: nat assume hi: "unat a < unat (frontier s)" and j: "j<length (slots s a)"
    have row: "unat a \<le> unat (high_water t)" using hi by (simp add: layout_regs[OF L])
    have col: "Suc j \<le> bank_count" by (rule order_trans[OF _ sz[of a]]) (use j in simp)
    show "ram_cells v (cell_addr a (Suc j)) = slots s a ! j"
      by (subst lower_field[OF eq fit row col]) (use L hi j in \<open>unfold layout_def, blast\<close>)
  qed
  show ?thesis using store tgt unfolding materializes_def by blast
qed

lemma machine_blocks:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and pos: "row_stride \<le> b"
    and run: "machine_run TYPE('w) n A s f = SUCC r T t"
  obtains h x where "materializes h t" "readable_reply h x" "reply_rel x r"
    "witness_contract n A s (read_witness h x)"
    "stored_block h (array_base (word_edges A)) (word_edges A::'w word_edge list)"
proof (rule witness_reply[OF w])
  fix p c h
  assume ok: "witness_run TYPE('w) n A s = SUCC p c h"
    and rep: "readable_reply h p" and answer: "witness_contract n A s (read_witness h p)"
    and input: "stored_block h (array_base (word_edges A)) (word_edges A::'w word_edge list)"
    and wf: "wfR2 c"
    and space: "b * (ram_size n A s + charges c) < max_snat LENGTH('w)"
  obtain u v where out: "machine_run TYPE('w) n A s f = SUCC u (charges c) v"
      "reply_rel p u" "materializes h v"
    by (rule machine_simulation[OF w pos ok wf space]) (rule that, assumption+)
  have eq: "u=r" "v=t" using out(1) run by simp_all
  show thesis by (rule that[OF out(3)[unfolded eq] rep out(2)[unfolded eq] answer input])
qed

lemma safe_output_zone:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and pos: "row_stride \<le> b"
    and run: "machine_run TYPE('w) n A s f = SUCC r T t" and eq: "same_lower t v"
  shows "reply_arrays v n r = reply_arrays t n r"
    "ram_edges v (input_handle (length A)) (length A) = A"
proof -
  obtain h x where block: "materializes h t" "readable_reply h x" "reply_rel x r"
      "witness_contract n A s (read_witness h x)"
      "stored_block h (array_base (word_edges A)) (word_edges A::'w word_edge list)"
    by (rule machine_blocks[OF w pos run])
  have fit: "rows_fit TYPE('w) (unat (high_water t))"
    by (rule word_machine_execution[OF w pos, where f=f]) (use run in auto)
  note after = lower_store[OF eq fit block(1)]
  show "reply_arrays v n r = reply_arrays t n r"
    by (simp only: arrays_from_blocks[OF after block(2-4)] arrays_from_blocks[OF block(1-4)])
  show "ram_edges v (input_handle (length A)) (length A) = A"
    by (rule preserved_edges[OF after block(5) witness_inputs(4)[OF w]])
qed

lemma walk_targets_in_range:
  assumes valid: "valid_unbounded_input n A s" and w: "is_arc_walk A u zs v"
  shows "set (targets zs) \<subseteq> {..<n}"
  using w
proof (induction zs arbitrary: u)
  case Nil then show ?case by simp
next
  case (Cons a zs)
  obtain x y c where a: "a=(x,y,c)" by (cases a) auto
  have inA: "(x,y,c)\<in>set A" and tail: "is_arc_walk A y zs v" using Cons.prems by (auto simp: a)
  have range: "y<n" using valid inA unfolding valid_unbounded_input_def list_all_iff by fastforce
  show ?case using Cons.IH[OF tail] range by (simp add: a)
qed

lemma witness_count_bound:
  assumes c: "witness_contract n A s (z,k,zs)"
  shows "k \<le> n"
proof (cases "wpub_observe z = Some Negative_Cycle")
  case False then show ?thesis using c by (simp add: witness_contract_def)
next
  case True
  have valid: "valid_unbounded_input n A s" using c True
    by (auto simp: witness_contract_def public_contract_def split: if_splits)
  obtain u where walk: "is_arc_walk A u zs u" "distinct (targets zs)" "length zs=k"
    using c True by (auto simp: witness_contract_def reported_cycle_def cycle_witness_def)
  have "card (set (targets zs)) \<le> card {..<n}"
    by (rule card_mono[OF finite_lessThan walk_targets_in_range[OF valid walk(1)]])
  then show ?thesis by (simp only: distinct_card[OF walk(2)] card_lessThan length_map walk(3))
qed

lemma answer_count:
  assumes c: "witness_contract n A s (ram_answer t n ((a,bs,ds),k,p))"
  shows "unat k \<le> n"
  by (rule witness_count_bound[OF c[unfolded ram_answer_def prod.case]])

end
