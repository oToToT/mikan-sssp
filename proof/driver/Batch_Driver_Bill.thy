section \<open>Space, epochs and time for one complete sequence of divisions\<close>
theory Batch_Driver_Bill
  imports Batch_Chain_W
begin

context nested_word_ram
begin

abbreviation "div_bill X price \<equiv> sum_list (map price (grid_pass_list X Gr.en))"
abbreviation "driver_bill X price \<equiv> div_bill X price + (2*seed_rate+491)*(4*G.vol X)
    + 321*Suc (3*Gr.en) + 1"

lemma driver_allowance_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "driver_allowance price (grid_pass_list X Gr.en) \<le> driver_bill X price"
proof -
  have total: "driver_allowance price As = sum_list (map price As) +
    sum_list (map transition_limit As) + length As + 1" for As
    by (induction As) (simp_all add: add_ac)
  show ?thesis unfolding total
    using all_transition_limits[OF X inv] grid_divisions(2)[where e=Gr.en, OF X inv] by (simp only: mult_Suc_right mult.assoc; linarith)
qed

abbreviation "driver_start vs pa qa env work \<equiv> (((vs,True,no_residual,pa,qa),env),work)"

lemma driver_start_ok:
  assumes ps: "sorted_wrt (<) Ps" "set Ps = X" and scratch: "zeroed pa" "zeroed qa"
    and st: "collected n X [] (fst env)" and aux: "auxiliary_ok t (snd env)" and work: "mem w0"
  shows "driver_pre n X [] X t mem (driver_start (length Ps,Ps) pa qa env w0)"
proof -
  have eq: "sorted_list_of_set X = Ps" "length Ps = card X"
    using sorted_set_list[OF ps(1)] ps(2) by auto
  show ?thesis unfolding driver_pre_def prod.case driver_env_def
    unfolding eq using work scratch stored_history.start[of X] st aux by blast
qed

end


context nested_word_ram
begin

abbreviation "driver_result n X t mem \<equiv>
  driver_done n X (grid_cuts X Gr.en) (grid_rest X Gr.en) (grid_end X Gr.en) (grid_inner X Gr.en)
    (t + epochs_for (grid_pass_list X Gr.en)) mem"

lemma driver_room:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "slots_for X (grid_pass_list X Gr.en) \<le> 4*G.vol X"
    "epochs_for (grid_pass_list X Gr.en) \<le> 72*G.vol X"
proof -
  let ?As = "grid_pass_list X Gr.en"
  have sub: "R \<subseteq> X" if "R \<in> set ?As" for R
    by (rule grid_division_trace_bound(4)[OF X inv _ that], rule nested_search_removes, assumption+)
  note total = grid_divisions(3)[where e=Gr.en, OF X inv]
  have "slots_for X ?As \<le> sum_list (map G.vol ?As)"
    by (rule sum_list_mono, rule target_list_size(2)[OF X inv sub], assumption)
  then show "slots_for X ?As \<le> 4*G.vol X" by (rule order_trans[OF _ total])
  show "epochs_for ?As \<le> 72*G.vol X" using total by (simp only: sum_list_const_mult; linarith)
qed

theorem driver_bound:
  fixes mem :: "nat \<Rightarrow> seek_ws \<Rightarrow> bool"
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and on: "enabled X" and fit: "B < max_snat LENGTH('l)" "n < max_snat LENGTH('l)"
    and div: "\<And>R u. R \<in> set (grid_pass_list X Gr.en) \<Longrightarrow> u + price R \<le> B \<Longrightarrow>
       division_step X R dc (wbuild_division TYPE('l)) (mem u) (mem (u+price R)) (price R) K"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and scratch: "zeroed pa" "zeroed qa"
    and st: "collected n X [] (fst env)" and aux: "auxiliary_ok t (snd env)" and work: "mem p w0"
    and budgets: "4*G.vol X \<le> n" "t + 72*G.vol X \<le> B" "p + div_bill X price \<le> B"
  shows "wdriver TYPE('l) dc (batch_cfg X) (driver_start (length Ps,Ps) pa qa env w0) \<le>
    SPECT (emb (driver_result n X t (mem (p+div_bill X price))) (lift_acost (driver_bill X price *m Kdriver K)))"
proof -
  let ?As = "grid_pass_list X Gr.en"
  have chain: "complete_chain (pass_steps X) X ?As"
    by (rule chain_trace, rule grid_divisions(1)[OF X inv])
  have sub: "R \<subseteq> X" if "R \<in> set ?As" for R
    by (rule grid_division_trace_bound(4)[OF X inv _ that], rule nested_search_removes, assumption+)
  have room: "length [] + slots_for X ?As \<le> n" "t + epochs_for ?As \<le> B"
    using budgets(1,2) driver_room[OF X inv] by (simp only: list.size; arith)+
  have pre: "driver_pre n X [] X t (mem p) (driver_start (length Ps,Ps) pa qa env w0)"
    by (rule driver_start_ok[where mem="mem p", OF ps scratch st aux work])
  note loop = driver_chain[where mem=mem and price=price, OF X inv on fit chain sub div pre room budgets(3)]
  show ?thesis using spec_moreK[OF loop driver_allowance_bound[where price=price, OF X inv]]
    unfolding grid_cuts_def grid_inner_def grid_end_def grid_rest_def pass_node_def append_Nil .
qed

lemmas wdriver_llvm =
  llvm_costed_refinement[OF wdriver_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] driver_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms nested_word_ram.wdriver_llvm wfR2_Kdriver})
  then () else error "Unexpected oracle in the residual loop"
\<close>

end
