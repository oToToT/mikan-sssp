section \<open>Word width and credits for the fallback on compact rows\<close>
theory Deep_Fallback_W
  imports Deep_Setup_W "Mikan_Deep_RAM.Deep_Fallback"
begin

context unbounded_compaction
begin

text \<open>The same width that suffices for the public band solver
  covers the deep parameter calculation and the volume test.
  The size includes both the input length and the magnitudes of
  the input integers.\<close>

lemma wdeep_init_width:
  assumes W: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "band_levels rvol < max_snat LENGTH('l)"
    "rN < max_snat LENGTH('l)" "rvol < max_snat LENGTH('l)"
proof -
  note init = wpub_compact_init_width[OF wpub_wide_linear[OF wpub_wide_from_bits[OF W]]]
  have "band_levels rvol \<le> band_levels (rN + 2 * length C)"
    unfolding band_levels_pow
    by (rule power_increasing[OF mult_le_mono2[OF band_bits_mono[OF vol_le]]]) simp
  then show "band_levels rvol < max_snat LENGTH('l)" by (rule le_less_trans[OF _ init(3)])
  have room: "a + 2 * d \<le> 2 * (d + 2 * a) + 1" for a d :: nat by arith
  have vol: "rvol < max_snat LENGTH('l)"
    by (rule le_less_trans[OF vol_le le_less_trans[OF room init(1)]])
  show "rN < max_snat LENGTH('l)" by (rule le_less_trans[OF n_le_vol vol])
  show "rvol < max_snat LENGTH('l)" by (rule vol)
qed

lemma wdeep_setup_compact:
  assumes W: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "simr (=) Kdeep_choice (tdeep_setup (btab_dp (Suc rvol)) (band_bits rvol))
    (wdeep_setup TYPE('l) (btab_dp (Suc rvol)) (band_bits rvol))"
  by (rule wdeep_setup_simr[OF refl wdeep_init_width(1)[OF W]])

lemmas wdeep_setup_compact_llvm =
  llvm_costed_refinement[OF wdeep_setup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_setup_compact[unfolded simr_def]]

text \<open>When the graph fails the global test, execution can use the
  existing band core. We identify its output with the deep answer
  before applying the bound on its instruction credits.\<close>

lemma wdeep_fallback_spec:
  assumes W: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
    and small: "band_bits rvol < 6"
  shows "wpub_core_run TYPE('l) (wscale_result TYPE('l)) rN (length C) C \<le> SPECT
    (emb (\<lambda>r. wpub_core_rel rN r (the (deep_core_answer C rN edgeweight)))
      (lift_acost (ttime (rcore_answer C rN) *m Kpub_core_run Kscale_result)))"
proof -
  note wide = wpub_wide_from_bits[OF W]
  have eq: "the (deep_core_answer C rN edgeweight) = tval (rcore_answer C rN)"
    by (simp only: deep_fallback_core[OF small, symmetric] option.sel)
  show ?thesis unfolding eq
    by (rule wpub_core_run_compact_simr[OF wide, unfolded simr_def])
       (rule wpub_compact_finish_fit[OF wpub_wide_linear[OF wide]], assumption)
qed

lemmas wdeep_fallback_llvm =
  llvm_costed_refinement[OF wpub_core_run_concrete_refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_fallback_spec]

lemma wdeep_fallback_credits:
  assumes small: "band_bits rvol < 6"
  shows "real (Sum_any (the_acost (ttime (rcore_answer C rN) *m Kpub_core_run Kscale_result))) \<le>
    deep_compact_bound rN (length C) rW rvol * real (Sum_any (the_acost (Kpub_core_run Kscale_result)))"
  unfolding sum_credits_mult of_nat_mult
  by (rule mult_right_mono[OF deep_fallback_time[OF small]]) simp

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.wdeep_init_width
      unbounded_compaction.wdeep_setup_compact_llvm unbounded_compaction.wdeep_fallback_llvm
      unbounded_compaction.wdeep_fallback_credits})
  then () else error "Unexpected oracle in LLVM fallback"
\<close>

end
