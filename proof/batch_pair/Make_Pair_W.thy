section \<open>The two merge nodes and the position of the inner solution\<close>
theory Make_Pair_W
  imports Pair_End_W
begin

definition wmake_pair :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wgrid_data \<Rightarrow> wbatch_config \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wside_memory \<Rightarrow> seek_ws \<Rightarrow> (wpair_result,ecost) nrest" where
  "wmake_pair TY levels M sizes cfg Ps np store0 work = doN {
     z \<leftarrow> wpair_start TY Ps np M store0 work;
     z \<leftarrow> wrun_divisions TY levels cfg z;
     wpair_end TY sizes Ps np z }"

sepref_register wrun_divisions_at: "wrun_divisions TYPE('l::len2)"
sepref_register "wmake_pair TYPE('l::len2)"
lemmas [sepref_fr_rules] = wrun_divisions_refine

sepref_def wmake_pair_impl is "uncurry7 (PR_CONST (wmake_pair TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wgrid_data_assn TYPE('l))\<^sup>k
      *\<^sub>a (wbatch_config_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wside_memory_assn TYPE('l))\<^sup>d *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpair_result_assn TYPE('l)"
  unfolding PR_CONST_def wmake_pair_def by sepref_solver

definition Kmake_pair :: "(char list,nat) acost" where
  "Kmake_pair = Ksurvivors + Kdriver Kbuild_division + Kassemble"

lemma wfR2_Kmake_pair: "wfR2 Kmake_pair"
  by (simp add: Kmake_pair_def wfR2_Kshape0 wfR2_Kflat_row wfR2_Kdriver wfR2_Kbuild_division wfR2_Kassemble)

lemma make_parts: "Ksurvivors \<le> Kmake_pair" "Kdriver Kbuild_division \<le> Kmake_pair" "Kassemble \<le> Kmake_pair"
  unfolding Kmake_pair_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

context band_ram
begin

abbreviation "pair_price X \<equiv> run_price X + 222 * G.vol X + 48"
abbreviation "make_at TY X Ps \<equiv> wmake_pair TY run_depth (G.vol X) grid_data (batch_cfg X) Ps (length Ps)"

lemma pair_result_mono:
  assumes z: "pair_result X Ps t B p z" and t: "t \<le> t'" and p: "p \<le> p'"
  shows "pair_result X Ps t' B p' z"
proof -
  have aux: "auxiliary_ok t' a" if "auxiliary_ok t a" for a
    using that unfolding auxiliary_ok_def case_prod_unfold by (meson order_trans t)
  have side: "side_memory t' a" if "side_memory t a" for a
    using that unfolding side_memory_def case_prod_unfold by (blast intro: aux)
  show ?thesis using z unfolding pair_result_def by (meson side walk_memory_mono p)
qed

theorem make_pair:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and C: "bconst B" and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
      "2^r < max_snat LENGTH('l)"
    and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and side: "side_memory t store0" and work: "build_memory X B p w0"
    and budgets: "t + 72*G.vol X \<le> B" "p + all_builds X \<le> B"
  shows "make_at TYPE('l) X Ps store0 w0 \<le>
    SPECT (emb (pair_result X Ps (t+72*G.vol X) B (p+all_builds X)) (lift_acost (pair_price X *m Kmake_pair)))"
proof -
  let ?M = "G.vol X" and ?n = "4 * G.vol X"
  let ?p = "p + div_bill X build_price"
  let ?t = "t + epochs_for (pass_list X e_pass)"
  let ?out = "pair_result X Ps (t+72*?M) B (p+all_builds X)"
  note f = wide_space[OF C X fit(1)]
  have n: "?n < max_snat LENGTH('l)" using f(1) by arith
  have clock: "?t \<le> t + 72*?M" "?p \<le> p + all_builds X"
    using all_stage_limits(2)[OF X inv] all_builds_bound[OF X inv] by linarith+
  have cost: "13 * ?M + 9 + (run_price X + (209 * ?M + 39)) \<le> pair_price X" by linarith
  note start = spec_weaken[OF pair_start[OF X ps side f] costmult_mono_right[OF make_parts(1)]]
  show ?thesis unfolding wmake_pair_def
    apply (rule spec_moreK[OF _ cost])
    apply (rule spec_bindK[OF start])
  proof -
    fix z :: wdriver assume z: "pair_started X Ps t w0 z"
    obtain pa qa env where st: "z = driver_start (length Ps,Ps) pa qa env w0"
      "zeroed pa" "zeroed qa" "collected ?n X [] (fst env)" "auxiliary_ok t (snd env)"
      using z unfolding pair_started_def by blast
    note loop = spec_weaken[OF run_divisions[OF X inv on b data C fit n ps st(2-5) work order_refl budgets]
       costmult_mono_right[OF make_parts(2)]]
    show "bindT (wrun_divisions TYPE('l) run_depth (batch_cfg X) z) (wpair_end TYPE('l) grid_data Ps (length Ps)) \<le>
       SPECT (emb ?out (lift_acost ((run_price X + (209 * ?M + 39)) *m Kmake_pair)))"
      unfolding st(1)
      apply (rule spec_bindK[OF loop])
      apply (rule spec_postK[OF spec_weaken[OF pair_end[OF X inv on b ps C fit(1)] costmult_mono_right[OF make_parts(3)]]])
       apply assumption
      by (rule pair_result_mono[OF _ clock], assumption)
  qed
qed

lemmas make_pair_llvm = llvm_costed_refinement[OF
    wmake_pair_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] make_pair]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms make_pair_llvm wfR2_Kmake_pair})
  then () else error "Oracle in batched merge node construction"
\<close>

end
end
