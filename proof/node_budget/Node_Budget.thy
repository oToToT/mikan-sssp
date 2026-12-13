section \<open>One recursive node with the children prepaid by the correction tree\<close>
theory Node_Budget
  imports "Mikan_Node_Action.Node_Action_W"
begin
hide_const (open) Correctness.cost

context nested_word_ram
begin

abbreviation "node_cutoff \<equiv> fst (grid_config_of (G.vol V) b)"
abbreviation "run_mem \<equiv> region_data node_cutoff"
abbreviation "node_state p \<equiv> shape_mem run_mem p"
abbreviation "node_result p a y \<equiv> shape_reply run_mem p a y"
abbreviation "call_time X price \<equiv> (2 * length (scheduled_vertices X) + 65) + (call_work X price + 1)"

lemma test_for_grid:
  assumes X: "X \<subseteq> V"
  shows "wgrid_gate TYPE('l) mass (scheduled_vertices X) (length (scheduled_vertices X)) node_cutoff \<le>
    SPECT (emb (\<lambda>r. r = (enabled X,G.vol X))
      (lift_acost ((2 * length (scheduled_vertices X) + 4) *m Kgrid_gate)))"
proof -
  let ?vs = "scheduled_vertices X"
  note l = listed_region[OF X]
  have eq: "sum_list (map ((!) mass) ?vs) = G.vol X"
    by (simp only: sum_list_distinct_conv_sum_set[OF distinct_sorted_list_of_set] l(1) G.vol_def)
  have m: "sum_list (map ((!) mass) ?vs) < max_snat LENGTH('l)"
    using wide_space(4)[OF X] unfolding eq by linarith
  have v: "\<forall>i\<in>set ?vs. i < length mass" using X region by (auto simp: l(1) mass_len)
  have pay: "blk_sb + for_it_cost \<le> 2 *m Kgrid_gate" "for_exit_cost \<le> 1 *m Kgrid_gate"
    by (rule le_nK[OF grid_gate_parts(1)], simp, rule le_nK[OF grid_gate_parts(2)], simp)
  note sum = wsum_simr[OF refl l(4) v m pay, unfolded simr_def tick_simps eq]
  note answer = grid_cutoff_exact[where b=b, OF G.vol_mono[OF X subset_refl]]
  show ?thesis unfolding wgrid_gate_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF sum], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF grid_gate_parts(3)]], hypsubst)
     apply (rule spec_bindK[OF grid_compare], hypsubst)
     apply (rule spec_retK[where n=0], simp only: answer)
    by simp
qed

lemma call_config_bound:
  assumes X: "X\<subseteq>V" and exact: "D = d div 32" and room: "sufficient_grid TYPE('l)"
    and m: "run_mem p data" and K: "Knode_action \<le> C"
  shows "wcall_config TYPE('l) (scheduled_vertices X) (length (scheduled_vertices X)) d data \<le>
    SPECT (emb (\<lambda>r. r=(parameter_data,enabled X,G.vol X))
        (lift_acost ((2 * length (scheduled_vertices X) + 65) *m C)))"
proof -
  obtain W U where eq: "data=(scale_data node_cutoff,local_input,batch_input,W,U)"
    using m unfolding region_data_def by blast
  note pc = spec_weaken[OF parameters_bound[OF exact room]
    costmult_mono_right[OF acost_le_trans_nat[OF node_action_parts(4) K]]]
  note test = spec_weaken[OF test_for_grid[OF X]
    costmult_mono_right[OF acost_le_trans_nat[OF node_action_parts(3) K]]]
  show ?thesis unfolding wcall_config_def eq prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF pc], hypsubst)
     apply (rule spec_bindK[OF test], hypsubst, simp only: prod.case)
     apply (rule spec_retK[where n=0], simp only: prod.case)
    by arith
qed

end

lemma run_after_pair:
  fixes C :: "(char list,nat) acost"
  assumes x: "m \<le> SPECT (emb P (lift_acost (a *m C)))"
    and y: "\<And>u v. P (u,v) \<Longrightarrow> f u v \<le> SPECT (emb Q (lift_acost (b *m C)))"
  shows "doN { (u,v) \<leftarrow> m; f u v } \<le> SPECT (emb Q (lift_acost ((a+b) *m C)))"
  apply (rule spec_bindK[OF x])
  subgoal for z by (cases z, simp only: prod.case, rule y, assumption)
  done

lemma reply_later:
  fixes C :: "(char list,nat) acost"
  assumes run: "m \<le> SPECT (emb (node_reply N g (R (p+u+v)) y) (lift_acost ((u+v) *m C)))"
    and mono: "increasing_memory R" and le: "u+v \<le> t"
  shows "m \<le> SPECT (emb (node_reply N g (R (p+t)) y) (lift_acost (t *m C)))"
proof -
  have h: "p+u+v \<le> p+t" using le by arith
  show ?thesis by (rule spec_postK[OF spec_moreK[OF run le]],
    rule node_reply_mono[OF update_mem[OF mono] h], assumption)
qed

context nested_word_ram
begin

context
  fixes X :: "nat set"
    and S :: "nat set \<Rightarrow> nat \<Rightarrow> mresult" and price :: "nat set \<times> nat \<Rightarrow> nat"
    and C :: "(char list,nat) acost" and F :: wregion_callback and B p :: nat
  assumes signed: "signed_rows N (st True) (to True) (eid True) cst E c"
    and X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and A: "replies_ok E c S (recursive_requests X)"
    and cost: "Knode_action \<le> C" "wfR2 C"
    and pre: "all_prepaid F C B node_state S price (recursive_requests X)"
    and cap: "p + call_work X price \<le> B"
    and fit: "length (to True) \<le> B" "2*B+1 < max_snat LENGTH('l)"
    and graph: "2 * (mag cst + 5*N + 4) \<le> B"
begin

lemma small_action_bound:
  assumes off: "\<not>enabled X" and init: "node_state p (g,W,data)"
  shows "wsmall_action TYPE('l) F parameter_data (scheduled_vertices X) (length (scheduled_vertices X))
          (G.vol X) (g,W,data) \<le>
       SPECT (emb (node_result p (call_work X price) (shape_result X S))
         (lift_acost (call_work X price *m C)))"
proof -
  note funded = short_funded[OF off cap graph]
  have mem: "run_mem p data" using init by (simp add: node_memory_def)
  have B: "B < max_snat LENGTH('l)" using fit(2) by arith
  note prog = spec_weaken[OF small_call_bound[OF X inv B mem funded(1)]
    costmult_mono_right[OF acost_le_trans_nat[OF node_action_parts(1) cost(1)]]]
  have run: "wrun_short TYPE('l) F (scheduled_vertices X) (length (scheduled_vertices X))
          nd (g,W,s) \<le> SPECT (emb (node_result (p+small_prepare X) (basic_time price X) (shape_result X S))
           (lift_acost (basic_time price X *m C)))"
    if ready: "small_ready X node_cutoff (p+small_prepare X) (nd,s)" for nd s
  proof -
    have now: "node_state (p+small_prepare X) (g,W,s)" using ready init
      by (auto simp: node_memory_def)
    show ?thesis unfolding if_not_P[OF off]
      by (rule basic_shape_bound[where R=run_mem, OF signed X inv A[unfolded if_not_P[OF off]]
        conjunct1[OF ready[unfolded prod.case]] acost_le_trans_nat[OF node_action_parts(2) cost(1)]
        cost(2) now region_data_mono pre[unfolded if_not_P[OF off]] funded(2) fit funded(3)])
  qed
  show ?thesis unfolding wsmall_action_def prod.case
    by (rule reply_later[OF _ region_data_mono funded(4)], rule run_after_pair[OF prog], rule run, assumption)
qed

lemma large_action_bound:
  assumes on: "enabled X" and init: "node_state p (g,W,data)"
  shows "wlarge_action TYPE('l) F parameter_data (scheduled_vertices X) (length (scheduled_vertices X))
          (G.vol X) (g,W,data) \<le>
       SPECT (emb (node_result p (call_work X price) (shape_result X S))
         (lift_acost (call_work X price *m C)))"
proof -
  note funded = large_funded[OF on cap graph]
  have mem: "run_mem p data" using init by (simp add: node_memory_def)
  have B: "B < max_snat LENGTH('l)" using fit(2) by arith
  have M: "0<G.vol X" using on by (rule less_le_trans[rotated], simp)
  note prog = spec_weaken[OF large_call_bound[OF X inv on B mem funded(1)]
    costmult_mono_right[OF acost_le_trans_nat[OF node_action_parts(1) cost(1)]]]
  have run: "wrun_grid TYPE('l) F (scheduled_vertices X) (length (scheduled_vertices X))
          args (g,W,s) \<le> SPECT (emb (node_result (p+large_prepare X) (shape_time price X) (shape_result X S))
           (lift_acost (shape_time price X *m C)))"
    if ready: "large_ready X node_cutoff (p+large_prepare X) (args,s)" for args s
  proof -
    have now: "node_state (p+large_prepare X) (g,W,s)" using ready init
      by (auto simp: node_memory_def)
    obtain us nu x i a h where z: "args=(us,nu,x,i,a,h)" by (cases args)
    have us: "us=scheduled_vertices (rest_set X)" "nu=length us"
      and xx: "residual_layout us (rest_set X) (grid_end X Gr.en) (grid_inner X Gr.en) x" "dispatch_index X i"
       "sized_node (scheduled_vertices X) (grid_wide X Gr.en) a"
       "sized_node (scheduled_vertices X) (full_middle X) h"
      using ready[unfolded z complete_shape_def prod.case] by blast+
    show ?thesis unfolding if_P[OF on] z us
      by (rule grid_shape_bound[where R=run_mem, OF signed X inv M A[unfolded if_P[OF on]]
        xx[unfolded us] acost_le_trans_nat[OF node_action_parts(2) cost(1)]
        cost(2) now region_data_mono pre[unfolded if_P[OF on]] funded(2) fit funded(3,4)])
  qed
  show ?thesis unfolding wlarge_action_def prod.case
    by (rule reply_later[OF _ region_data_mono funded(5)], rule run_after_pair[OF prog], rule run, assumption)
qed

theorem split_action_bound:
  assumes exact: "D = d div 32" and room: "sufficient_grid TYPE('l)"
    and init: "node_state p env"
  shows "wsplit_action TYPE('l) F (scheduled_vertices X) (length (scheduled_vertices X)) d env \<le>
       SPECT (emb (node_result p (call_work X price) (shape_result X S))
         (lift_acost (call_time X price *m C)))"
proof -
  obtain g W data where env: "env=(g,W,data)" by (cases env)
  note now = init[unfolded env]
  have mem: "run_mem p data" using now by (simp add: node_memory_def)
  show ?thesis unfolding env wsplit_action_def prod.case
    apply (rule spec_bindK[OF call_config_bound[OF X exact room mem cost(1)]], hypsubst)
    unfolding prod.case
    by (rule mif_K[OF _ _ acost_le_trans_nat[OF grid_gate_parts(4)
         acost_le_trans_nat[OF node_action_parts(3) cost(1)]]])
       (erule large_action_bound[OF _ now], erule small_action_bound[OF _ now])
qed

lemmas split_action_llvm = llvm_costed_refinement[OF
  wsplit_action_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF _ split_action_bound]

ML_val \<open>if null (Thm_Deps.all_oracles @{thms split_action_llvm}) then () else error "Oracle"\<close>
end
end

end
