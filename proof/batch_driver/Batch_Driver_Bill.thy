section \<open>Space, epochs and time for one complete sequence of divisions\<close>
theory Batch_Driver_Bill
  imports Batch_Chain_W
begin

context band_ram
begin

abbreviation "div_bill X price \<equiv> sum_list (map price (pass_list X e_pass))"
abbreviation "driver_bill X price \<equiv> div_bill X price + (2*seed_rate+473)*(4*G.vol X)
    + 322*Suc (3*e_pass) + 1"

lemma driver_allowance_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "driver_allowance price (pass_list X e_pass) \<le> driver_bill X price"
proof -
  have total: "driver_allowance price As = sum_list (map price As) +
    sum_list (map transition_limit As) + length As + 1" for As
    by (induction As) (simp_all add: add_ac)
  show ?thesis unfolding total
    using all_transition_limits[OF X inv] batch_divisions(2)[where e=e_pass, OF X inv] by arith
qed

abbreviation "driver_start vs pa qa env work \<equiv> (((vs,True,(0,0,vacant_node),pa,qa),env),work)"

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


context band_ram
begin

abbreviation "driver_result n X t mem \<equiv>
  driver_done n X (batch_cuts X e_pass) (batch_rest X e_pass) (batch_inner X e_pass)
    (t + epochs_for (pass_list X e_pass)) mem"

theorem driver_bound:
  fixes mem :: "nat \<Rightarrow> seek_ws \<Rightarrow> bool"
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and C: "bconst B" and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
      "2^r < max_snat LENGTH('l)" "n < max_snat LENGTH('l)"
    and div: "\<And>R u. R \<in> set (pass_list X e_pass) \<Longrightarrow> u + price R \<le> B \<Longrightarrow>
       division_step X R dc build_div (mem u) (mem (u+price R)) (price R) K"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and scratch: "zeroed pa" "zeroed qa"
    and st: "collected n X [] (fst env)" and aux: "auxiliary_ok t (snd env)" and work: "mem p w0"
    and budgets: "4*G.vol X \<le> n" "t + 72*G.vol X \<le> B" "p + div_bill X price \<le> B"
  shows "wdriver TYPE('l) build_div dc (batch_cfg X) (driver_start (length Ps,Ps) pa qa env w0) \<le>
    SPECT (emb (driver_result n X t (mem (p+div_bill X price))) (lift_acost (driver_bill X price *m Kdriver K)))"
proof -
  let ?As = "pass_list X e_pass"
  have chain: "complete_chain (pass_steps X) X ?As"
    by (rule chain_trace, rule batch_divisions(1)[OF X inv])
  have sub: "R \<subseteq> X" if "R \<in> set ?As" for R
    by (rule division_trace_bound(4)[OF X inv _ that], rule seed_search_removes, assumption+)
  have room: "length [] + slots_for X ?As \<le> n" "t + epochs_for ?As \<le> B"
    using budgets(1,2) all_stage_limits(2,3)[OF X inv] by (simp only: list.size; arith)+
  have pre: "driver_pre n X [] X t (mem p) (driver_start (length Ps,Ps) pa qa env w0)"
    by (rule driver_start_ok[where mem="mem p", OF ps scratch st aux work])
  note loop = driver_chain[where mem=mem and price=price, OF X inv on b data C fit chain sub div pre room budgets(3)]
  show ?thesis using spec_moreK[OF loop driver_allowance_bound[where price=price, OF X inv]]
    unfolding batch_cuts_def batch_inner_def batch_end_def batch_rest_def pass_node_def append_Nil .
qed

lemmas wdriver_llvm =
  llvm_costed_refinement[OF wdriver_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] driver_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wdriver_llvm wfR2_Kdriver})
  then () else error "Unexpected oracle in the residual loop"
\<close>

end
