section \<open>Public LLVM bound when the input forces the fallback\<close>
theory Deep_Front_W
  imports Deep_Fallback_W "Mikan_Deep_RAM.Deep_Front"
begin

text \<open>For this class of inputs the band machine implements the
  entire computation, including validation, compaction and restoration.
  The hypothesis \<open>fallback_input\<close> is essential here. No execution of
  this entry implements the wide restart loop.\<close>

lemma deep_public_fallback_spec:
  assumes small: "fallback_input n (length A)" and m: "m = length A"
    and W: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "wpub_mikan TYPE('l) n m s A \<le> SPECT
    (emb (\<lambda>x. wpub_entry_rel n x (deep_public n A s))
      (lift_acost (ttime (rpublic n A s) *m Kmikan)))"
  by (rule mikan_public_simr[OF m wpub_wide_from_bits[OF W],
          unfolded simr_def deep_public_fallback[OF small]])

lemmas deep_public_fallback_llvm =
  llvm_costed_refinement[OF mikan_verified_refine[to_hnr, unfolded APP_def PR_CONST_def]
    deep_public_fallback_spec]

lemma deep_public_fallback_credits:
  assumes small: "fallback_input n (length A)" and valid: "valid_unbounded_input n A s"
  shows "real (Sum_any (the_acost (ttime (rpublic n A s) *m Kmikan))) \<le>
    deep_public_bound n (length A) (weight_bound A) * real (Sum_any (the_acost Kmikan))"
  unfolding sum_credits_mult of_nat_mult
  by (rule mult_right_mono[OF deep_public_fallback_ram(2)[OF small valid]]) simp

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms deep_public_fallback_llvm deep_public_fallback_credits})
  then () else error "Unexpected oracle in public LLVM fallback"
\<close>

end
