section \<open>Payment for a recursive step from its subtree\<close>
theory Region_Step
  imports "Mikan_Region_Words.Region_Words"
begin
hide_const (open) Correctness.cost

context word_rows
begin

abbreviation "scheduled_trial c \<equiv> trial_region N (st True) (to True) (eid True) (costs c)"
abbreviation "scheduled_join c \<equiv> signed_rows.combine N (st True) (to True) (eid True) (costs c)"
abbreviation "base_model c \<equiv> band_regions scheduled_vertices (scheduled_trial c) (small_shape_at c) (scheduled_join c)"
abbreviation "deep_model c \<equiv> deep_regions scheduled_vertices (scheduled_trial c) grid_enabled (base_model c)
      (grid_shape_at c) (scheduled_join c)"
definition solver_model where
  "solver_model c k mode = (if mode then deep_model c k else base_model c k)"

abbreviation "next_model c k X \<equiv> solver_model c k (grid_enabled X)"
abbreviation "local_size X \<equiv> length (scheduled_vertices X) + sum_list (map (deg (st True)) (scheduled_vertices X))"
abbreviation "trial_price X \<equiv> 100 * (local_size X + 1)"
abbreviation "after_trial X t \<equiv> t - (trial_price X + 32)"

lemma region_list:
  assumes X: "X\<subseteq>V"
  shows "set (scheduled_vertices X) = X" "length (scheduled_vertices X)=card X"
    "local_size X \<le> region_mass X" "card X \<le> region_mass X"
proof -
  have f: "finite X" by (rule finite_subset[OF X], simp)
  show vs: "set (scheduled_vertices X)=X" "length (scheduled_vertices X)=card X" by (simp_all add: f)
  show "local_size X \<le> region_mass X" unfolding sum_list_distinct_conv_sum_set[OF distinct_sorted_list_of_set] vs
    by (simp only: card_eq_sum sum.distrib[symmetric], rule sum_mono) (use X in \<open>auto simp: masses_def\<close>)
  show "card X \<le> region_mass X" using G.card_le_vol[OF X] by (simp only: G.vol_def)
qed

lemma model_step:
  assumes order: "mode \<or> \<not>grid_enabled X"
  shows "solver_model c (Suc k) mode X incoming = (let vs=scheduled_vertices X; d=min incoming (4*length vs) in
     if vs=[] then Return [] else case scheduled_trial c vs of
       potential_ops.GNeg \<Rightarrow> NegCycle
     | potential_ops.GDone ys \<Rightarrow> Return ys
     | potential_ops.GMore \<Rightarrow> (if length vs \<le> 16 \<or> d<2 then NegCycle else
          if grid_enabled X then execute_deep_shape scheduled_vertices (scheduled_join c)
             (next_model c k X) (grid_shape_at c X d)
          else execute_band scheduled_vertices (scheduled_join c) (next_model c k X) (small_shape_at c X d)))"
  using order by (cases mode; cases "grid_enabled X"; simp only: solver_model_def deep_regions.simps(2)
      band_regions.simps(2) Let_def; simp)

context fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int" assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma base_context: "band_region_solver V masses bandL N (st True) (to True) (eid True)
     (st False) (to False) (eid False) (costs c) edges c (small_shape_at c)"
  apply (rule band_region_solver.intro[OF band_recursion signed_context[OF low]], assumption)
  apply (rule band_region_solver_axioms.intro, rule subset_refl)
  unfolding recursion.vol_def[OF band_recursion]
  by (rule small_layout[OF low], assumption+)

lemma deep_context: "deep_region_solver V masses bandL N (st True) (to True) (eid True)
     (st False) (to False) (eid False) (costs c) edges c (small_shape_at c) grid_enabled (grid_shape_at c)"
  by (rule deep_region_solver.intro[OF base_context], rule deep_region_solver_axioms.intro,
      rule grid_shape_at_post[OF low], assumption+)

lemma model_answer:
  assumes X: "X\<subseteq>V" and d: "1\<le>incoming" "call_inv edges c X incoming"
    and fuel: "region_mass X + incoming < k"
  shows "region_answer edges c X (scheduled_vertices X) (solver_model c k mode X incoming)"
proof -
  have cap: "recursion.vol ((!) masses) X + incoming < k"
    using fuel by (simp only: recursion.vol_def[OF band_recursion])
  show ?thesis unfolding solver_model_def
    by (cases mode, simp only: if_True, rule deep_region_solver.deep_region_answer[OF deep_context X d cap],
        simp only: if_False, rule band_region_solver.band_region_answer[OF base_context X d cap])
qed

lemma child_replies:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and inv: "call_inv edges c X d"
    and d: "2\<le>d" "d\<le>4*card X" and cap: "region_mass X+d\<le>k"
  shows "replies_ok edges c (next_model c k X) (region_requests c X d)"
proof (unfold replies_ok_def, intro ballI, clarify)
  fix Y e assume m: "(Y,e)\<in>set (region_requests c X d)"
  have "call_inv edges c Y e \<and> Y\<subseteq>X \<and> 1\<le>e \<and> region_mass Y+e < region_mass X+d"
    using bspec[OF clock_requests(1)[OF low X inv d] m] by simp
  then show "region_answer edges c Y (scheduled_vertices Y) (next_model c k X Y e)"
    by (intro model_answer) (use X cap in auto)
qed

context
  fixes TY :: "'l::len2 itself"
  assumes fit: "work_max c < max_snat LENGTH('l)"
begin

lemma solver_data_mono: "increasing_memory (solver_data c)"
proof -
  have d: "2\<le>4*card V" using npos by simp
  interpret R: nested_word_ram V masses bandL N st to eid "costs c" edges c "2 div 32" 2 "\<lambda>_ h. h"
      bandb 1 rank_bits rank_bits rank_table level_cache level_cap "TYPE('l)" "work_limit c" row_capacity
    by (rule solver_grid[OF low fit subset_refl order_refl d], assumption)
  show ?thesis by (rule R.region_data_mono)
qed

lemma split_from_clock:
  fixes F :: wregion_callback and C :: "(char list,nat) acost"
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d = min incoming (4 * card X)" and large: "16 < card X"
    and go: "scheduled_trial c (scheduled_vertices X) = potential_ops.GMore"
    and mode: "mode \<or> \<not>grid_enabled X"
    and fuel: "region_mass X + d \<le> k"
    and cost: "Knode_action \<le> C" "wfR2 C"
    and children: "all_prepaid F C (work_credit c) (solver_state c) (next_model c k X)
        (price_at c k) (region_requests c X d)"
    and budget: "p + region_price c (Suc k) X incoming \<le> work_credit c"
    and mem: "solver_state c p env"
  defines "t \<equiv> region_price c (Suc k) X incoming"
  shows "trial_price X + 32 \<le> t"
    "wsplit_action TYPE('l) F (scheduled_vertices X) (length (scheduled_vertices X)) d env \<le>
      SPECT (emb (node_reply N (solver_graph c) (solver_data c (p+t)) (solver_model c (Suc k) mode X incoming))
        (lift_acost (after_trial X t *m C)))"
proof -
  have d4: "d\<le>4*card X" by (simp add: d(2))
  interpret R: nested_word_ram V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h"
      bandb 1 rank_bits rank_bits rank_table level_cache level_cap "TYPE('l)" "work_limit c" row_capacity
    by (rule solver_grid[OF low fit X(1) d(1) d4], assumption)
  let ?price = "price_at c k"
  let ?work = "R.call_work X ?price"
  let ?ct = "R.call_time X ?price"
  let ?S = "next_model c k X"
  note vs = region_list[OF X(1)]
  have pos: "0<R.G.vol X" using vs(4) large unfolding R.G.vol_def by arith
  have flag: "grid_enabled X = R.enabled X" by (simp only: grid_enabled_def R.G.vol_def)
  have ks: "region_requests c X d = R.recursive_requests X"
    by (simp only: region_requests_def flag grid_shape_at_def small_shape_at_def)
  have funds: "real (R.correction_units X) \<le> region_charge c X d"
  proof (cases "R.enabled X")
    case True
    show ?thesis unfolding region_charge_def flag if_P[OF True] grid_node_bill_def R.grid_work_def
      by (simp only: of_nat_add of_nat_mult[symmetric] distrib_left; linarith)
  next
    case False
    have a: "R.Gr.tn * R.G.vol X \<le> 2 * bandb * (R.grid_division_searches X 1 X + R.Gr.tn * R.G.vol X)"
      by (rule order_trans[OF le_add2], rule mult_le_mono1[of 1, unfolded mult_1])
         (use R.b_pos in arith)
    show ?thesis unfolding region_charge_def flag if_not_P[OF False] small_bill_at_def R.small_bill_def
      by (rule order_trans[OF of_nat_mono[OF add_left_mono[OF a]]], simp add: sum_nonneg)
  qed
  have pay: "R.split_price X + kid_time ?price (R.recursive_requests X) + 64 \<le> t"
    unfolding t_def ks[symmetric] by (rule clock_pay[OF low X inv d large go _ funds], assumption,
      unfold ks, rule R.split_charge_bound[OF X(1) inv pos])
  have allot: "trial_price X + 32 + ?ct \<le> t" using pay vs(2-4) large
    unfolding R.G.vol_def distrib_left by linarith
  then show "trial_price X + 32 \<le> t" by linarith
  have cap: "p+?work \<le> work_credit c" using allot budget t_def by linarith
  have B: "length (to True) \<le> work_credit c" by (rule order_trans[OF room_rows(1) credit_bounds(2)])
  note replies = child_replies[OF X inv d(1) d4 fuel]
  have ok: "signed_rows N (st True) (to True) (eid True) (costs c) edges c"
    by (rule solver_signed[OF low fit], assumption)
  have init: "R.node_state p env" unfolding R.G.vol_def by (rule mem)
  have step: "all_prepaid F C (work_credit c) R.node_state ?S ?price (R.recursive_requests X)"
    unfolding R.G.vol_def using children[unfolded ks R.G.vol_def] .
  have room: "R.sufficient_grid TYPE('l)" by (rule grid_room[OF low fit], assumption)
  note run = R.split_action_bound[OF ok X(1) inv replies[unfolded ks] cost step cap B
    solver_ceiling(3)[OF fit] credit_bounds(1) refl room init]
  have neq: "scheduled_vertices X \<noteq> []" using X vs(1) by fastforce
  have no: "\<not>(card X \<le> 16 \<or> d<2)" using d(1) large by arith
  have answer: "solver_model c (Suc k) mode X incoming = R.shape_result X ?S"
    unfolding model_step[OF mode] Let_def if_not_P[OF neq] go vs(2) d(2)[symmetric]
    by (simp only: flag grid_shape_at_def small_shape_at_def potential_ops.gres.case
        if_not_P[OF no])
  have fee: "?ct \<le> after_trial X t" using allot by arith
  have pq: "p+?work \<le> p+t" using allot by arith
  show "wsplit_action TYPE('l) F (scheduled_vertices X) (length (scheduled_vertices X)) d env \<le>
      SPECT (emb (node_reply N (solver_graph c) (solver_data c (p+t)) (solver_model c (Suc k) mode X incoming))
        (lift_acost (after_trial X t *m C)))"
    unfolding answer by (rule spec_postK[OF spec_moreK[OF run fee]],
      rule node_reply_mono[OF update_mem[OF solver_data_mono] pq], unfold R.G.vol_def, assumption)
qed

end
end
end

end
