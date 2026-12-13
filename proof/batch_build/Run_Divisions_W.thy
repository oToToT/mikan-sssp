section \<open>Running all divisions and the stopping tests\<close>
theory Run_Divisions_W
  imports Build_Division_W
begin

abbreviation "wrun_divisions TY \<equiv> wdriver TY (wbuild_division TY)"

lemmas wrun_divisions_refine = wdriver_impl.refine[OF wbuild_division_impl.refine]

context band_ram
begin

abbreviation "all_builds X \<equiv> build_rate * (4 * G.vol X) + 47 * Suc (3 * e_pass)"
abbreviation "run_price X \<equiv> all_builds X + (2*seed_rate+473)*(4*G.vol X) + 322*Suc (3*e_pass) + 1"

lemma all_builds_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "div_bill X build_price \<le> all_builds X"
proof -
  have sum: "sum_list (map (\<lambda>A. u*G.vol A+v) As) =
     u * sum_list (map G.vol As) + v*length As" for u v As
  proof (induction As)
    case Nil show ?case by simp
  next
    case (Cons a As)
    show ?case unfolding list.map sum_list.Cons length_Cons Cons.IH by (simp only: distrib_left mult_Suc_right add_ac)
  qed
  show ?thesis unfolding sum by (intro add_le_mono mult_le_mono2 batch_divisions(2,3)[OF X inv])
qed

theorem run_divisions:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and C: "bconst B" and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
      "2^r < max_snat LENGTH('l)" "n < max_snat LENGTH('l)"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and scratch: "zeroed pa" "zeroed qa"
    and st: "collected n X [] (fst env)" and aux: "auxiliary_ok t (snd env)" and work: "build_memory X B p w0"
    and budgets: "4*G.vol X \<le> n" "t + 72*G.vol X \<le> B" "p + all_builds X \<le> B"
  shows "wrun_divisions TYPE('l) run_depth (batch_cfg X) (driver_start (length Ps,Ps) pa qa env w0) \<le>
    SPECT (emb (driver_result n X t (build_memory X B (p+div_bill X build_price)))
      (lift_acost (run_price X *m Kdriver Kbuild_division)))"
proof -
  have f: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    by (rule le_less_trans[OF _ fit(1)]) (intro mult_le_mono; arith)
  have div: "division_step X R run_depth (wbuild_division TYPE('l))
       (build_memory X B u) (build_memory X B (u+build_price R)) (build_price R) Kbuild_division"
    if R: "R \<in> set (pass_list X e_pass)" and room: "u + build_price R \<le> B" for R u
  proof -
    have sub: "R \<subseteq> X" by (rule division_trace_bound(4)[OF X inv _ R], rule seed_search_removes, assumption+)
    show ?thesis unfolding division_step_def
      by (intro allI impI, rule build_division[OF X inv sub b data C f fit(2) _ room], assumption)
  qed
  have bill: "p + div_bill X build_price \<le> B" using all_builds_bound[OF X inv] budgets(3) by linarith
  have cost: "driver_bill X build_price \<le> run_price X"
    by (intro add_right_mono all_builds_bound[OF X inv])
  show ?thesis
    apply (rule spec_moreK[OF _ cost])
    apply (rule driver_bound[where mem="build_memory X B" and price=build_price, OF X inv on b data C fit _ ps scratch st aux work budgets(1,2) bill])
    by (rule div, assumption+)
qed

lemmas run_divisions_llvm =
  llvm_costed_refinement[OF wrun_divisions_refine[to_hnr, unfolded APP_def PR_CONST_def] run_divisions]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms build_division_llvm run_divisions_llvm wfR2_Kbuild_division})
  then () else error "Oracle in the complete sequence of divisions"
\<close>

end
end
