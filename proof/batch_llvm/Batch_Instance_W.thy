section \<open>Charging the LLVM decision to the unaugmented graph\<close>
theory Batch_Instance_W
  imports Batch_Loop_W "Mikan_Batch_RAM.Batch_Instance"
begin

context batch_instance
begin

theorem decision_time:
  assumes C: "bconst B" and t: "ep ws \<le> B" and state: "P.pair_ok ws" "wsr RK.K wsm ws"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "P.wloop TYPE('l) wsm \<le> SPECT (emb (\<lambda>x. vote_abs (fst x) = Some P.win \<and>
    P.charge \<le> fst (snd (snd x)) \<and> fst (snd (snd x)) \<le> G.vol U \<and>
    fst (snd (snd x)) \<le> 2*P.charge \<and> wsr RK.K (snd (snd (snd x))) (P.scratch (tval (P.counted_loop ws))))
    (lift_acost ((P.loop_price * (8*search_payment) + 1) *m Kbatch_loop)))"
proof -
  have f: "(2*B+2+8)*(2*B+2+8)*(2*B+2+8) < max_snat LENGTH('l)" using fit(1) by (simp add: add_ac)
  note r = P.loop_bound_llvm[OF state fit_arrays augmented_fits[OF C t] f fit(2)]
  show ?thesis using spec_weaken[OF r costmult_mono_left[OF loop_payment]]
    unfolding budget_inputs(2) .
qed

lemmas wdecision_llvm =
  llvm_costed_refinement[OF wbatch_loop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] decision_time]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_instance.wdecision_llvm})
  then () else error "Unexpected oracle in the decision bound on original mass"
\<close>

end
