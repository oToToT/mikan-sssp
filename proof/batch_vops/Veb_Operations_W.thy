section \<open>Costed refinements of the integer set\<close>
theory Veb_Operations_W
  imports Veb_Put_W Veb_Del_W
begin

text \<open>If w is at most two to the k, each update uses at most
  56 times (k+1) copies of one fixed instruction vector. The depth
  parameter occurs only in the proof and the pure specification.
  These rules include the effect of the updates on the set.\<close>

lemma wvput_set:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
    and x: "x < 2^w" and fresh: "x \<notin> S" and depth: "w \<le> 2^k"
  shows "wvput TYPE('l) (z,p,w,x,a) \<le>
    SPECT (emb (\<lambda>b. vresult z p w a (Set.insert x S) b) (lift_acost ((40 * Suc k) *m Kveb)))"
  by (rule spec_postK[OF wvput_spec[OF assms]]) (use vput_correct[OF rep x fresh depth] in simp)

lemma wvdel_set:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
    and ne: "S \<noteq> {}" and depth: "w \<le> 2^k"
  shows "wvdel TYPE('l) (z,p,w,a) \<le>
    SPECT (emb (\<lambda>b. vresult z p w a (vrest S) b) (lift_acost ((56 * Suc k) *m Kveb)))"
  by (rule spec_postK[OF wvdel_spec[OF assms]]) (use vdel_correct[OF rep ne depth] in simp)

lemmas wvput_set_llvm =
  llvm_costed_refinement[OF wvput_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvput_set]
lemmas wvdel_set_llvm =
  llvm_costed_refinement[OF wvdel_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvdel_set]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wveb_first_llvm wvput_llvm wvdel_llvm
      wvput_set_llvm wvdel_set_llvm wfR2_Kveb})
  then () else error "Unexpected oracle in LLVM integer-set operations"
\<close>

end
