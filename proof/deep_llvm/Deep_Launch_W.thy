section \<open>Running all attempts from an empty table\<close>
theory Deep_Launch_W
  imports Deep_Driver_W
begin

definition wlaunch :: "'l::len2 itself \<Rightarrow> wide_sizes \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    bool list \<Rightarrow> seek_ws \<Rightarrow> (drive_out,ecost) nrest" where
  "wlaunch TY sizes Ps np a m = (case m of ((g,M,fuel,D,d,grid_width),W) \<Rightarrow> doN {
     table \<leftarrow> mop_oarray_new fuel;
     wdrive TY (sizes,d,D,fuel,fuel,0,Ps,np,a,table,(g,M,fuel,D,d,grid_width),W) })"

sepref_register "wdrive TYPE('l::len2)" "wlaunch TYPE('l::len2)"
lemmas [sepref_fr_rules] = wdrive_refine

sepref_def wlaunch_impl is "uncurry4 (PR_CONST (wlaunch TYPE('l::len2)))"
  :: "(wide_sizes_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a drive_out_assn TYPE('l)"
  unfolding PR_CONST_def wlaunch_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Klaunch :: "(char list,nat) acost" where
  "Klaunch = cost'_narray_new 1 + Kdrive"

lemma wfR2_Klaunch: "wfR2 Klaunch"
  by (simp add: Klaunch_def wfR2_Kdrive)

context candidate_attempt
begin

abbreviation "launch_ticks \<equiv> drive_ticks (2^(2^e)) []"
abbreviation "launch_result \<equiv> deep_attempts (2^(2^e)) deep_attempt []"

text \<open>Charge the initial array to the first scan of the parent. The
  volume threshold for a deep call is more than sufficient to cover
  the allocation. No scaling or rounding is executed at run time.\<close>

lemma launch_alloc:
  assumes large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "2^(2^e) + 1 \<le> launch_ticks"
proof -
  let ?a = "(2::nat)^(2^e)"
  have n: "?a \<le> G.vol P"
    by (rule order_trans[OF retry_limit[OF large] order_trans[OF _ active]]) (rule power_increasing, simp_all)
  obtain j where j: "?a = Suc j" by (cases ?a) auto
  have "7*G.vol P + 6 \<le>
      attempt_ticks ?a deep_attempt (\<lambda>zs. turn_units zs + retry_units zs) []"
    by (subst j, subst attempt_ticks.simps, simp only: list.size; arith)
  then show ?thesis using n by arith
qed

theorem wlaunch_bound:
  assumes ps: "sorted_wrt (<) Ps" "set Ps = P" and a: "length a = N" "marked a = P"
    and ml: "length mass = N" and C: "bconst B" "Full.probe_const B"
    and large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
    and bt: "Tm < length btab"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and W: "rws_ok W" "wmag B (xws W)" and R: "locate_state (locate_cfg,wm) W"
    and bud: "ep (xws W) + launch_ticks \<le> B"
  shows "wlaunch TYPE('l) locate_sizes Ps (length Ps) a (locate_cfg,wm) \<le>
    SPECT (emb (drive_answer launch_result Ps a B (ep (xws W) + launch_ticks))
       (lift_acost (launch_ticks *m Klaunch)))"
proof -
  have alloc: "cost'_narray_new (2^(2^e)) \<le> launch_ticks *m cost'_narray_new 1"
    by (rule acost_le_trans_nat[OF narray_new_K[OF acost_le_refl]
              costmult_mono_left[OF launch_alloc[OF large active]]])
  have good: "list_all2 saved_ok [] (map wsaved_abs [])" by simp
  have space: "2^(2^e) + length [] = (2::nat)^(2^e)" by simp
  note launch = wdrive_bound[OF ps a ml C large bt fit bud attempt_empty good
    space W R order_refl, unfolded list.size list.map append_Nil2]
  show ?thesis
    unfolding wlaunch_def prod.case Klaunch_def
    apply (subst costmult_add_distrib)
    apply (rule spec_bind[OF spec_weaken[OF oarray_new_spec alloc]], hypsubst)
    by (rule launch)
qed

lemmas wlaunch_llvm =
  llvm_costed_refinement[OF wlaunch_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wlaunch_bound]

definition launch_budget where
  "launch_budget = 2 * ((63 * real (G.vol P) * real (((2::nat)^b)^4) / (real b ^ 2 * real ((2::nat)^e) ^ 4)
    + 49152 * real SH * real (G.vol P) * real (((2::nat)^b)^4) / (real b * real ((2::nat)^e)))
    + real (2*candidate_cost+9) * real (G.vol P) * real (((2::nat)^b)^2)
        / (real b * real ((2::nat)^e)^2))"

theorem launch_rate:
  assumes large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "real launch_ticks \<le> launch_budget"
  unfolding launch_budget_def
  by (subst of_nat_mult, subst real_attempt_ticks, subst of_nat_numeral)
     (rule mult_left_mono[OF turn_rate[OF large active]], simp)

theorem wlaunch_credits:
  assumes large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "real (Sum_any (the_acost (launch_ticks *m Klaunch))) \<le>
    launch_budget * real (Sum_any (the_acost Klaunch))"
  by (subst sum_credits_mult, subst of_nat_mult, rule mult_right_mono[OF launch_rate[OF large active]]) simp

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wlaunch_llvm candidate_attempt.wlaunch_credits
      candidate_attempt.wdrive_llvm wfR2_Klaunch})
  then () else error "Unexpected oracle in the loop over saved centers"
\<close>

end
