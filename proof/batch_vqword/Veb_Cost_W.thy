section \<open>Cost of one queue operation\<close>
theory Veb_Cost_W
  imports Veb_Queue_W
begin

abbreviation "vqfits TY z C \<equiv>
  C < max_snat (len_of TY) \<and> 3*z < max_snat (len_of TY) \<and> 4 < max_snat (len_of TY)"

lemma vq_tree_fit:
  assumes rep: "vqrep z w C (a,h,u,r) M n" and fit: "vqfits TYPE('l::len2) z C"
  shows "vfits TYPE('l) z a"
  using vqrep_data(1)[OF rep] vrep_data(2)[OF vqrep_data(6)[OF rep]] fit
  unfolding vspace_def by linarith

lemma wvqlive_spec:
  assumes rep: "vqrep z w C q M n" and fit: "vqfits TYPE('l::len2) z C"
  shows "wvqlive TYPE('l) z w q \<le> vcost (M \<noteq> {#}) 8"
proof -
  obtain a h u r where q: "q = (a,h,u,r)" by (cases q)
  note tree = vqrep_data(6)[OF rep[unfolded q]]
  note len = conjunct1[OF vq_tree_fit[OF rep[unfolded q] fit]]
  have eq: "vfirst z 0 w a < z \<longleftrightarrow> M \<noteq> {#}"
    using vrep_min(3)[OF tree] vrep_empty_iff[OF tree] by (cases "M = {#}") auto
  show ?thesis unfolding q wvqlive_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_first_spec[OF tree len]], hypsubst)
     apply (rule spec_postK[OF specc2_K[OF Kveb_ops(10)]], simp only: eq)
    by simp
qed

lemma wvqpush_exact:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and x: "x < 2^w" and room: "u < C" and depth: "w \<le> 2^k"
  shows "wvqpush TYPE('l) z w (x,v) q \<le> vcost (vqpush k z w (x,v) q) (40 * Suc k + 6)"
proof -
  obtain a h n r where q: "q = (a,h,n,r)" by (cases q)
  note data = vqrep_data[OF rep[unfolded q]]
  note fits = vq_tree_fit[OF rep[unfolded q] fit]
  have ix: "x < length h" using data(2) x by simp
  have space: "n < length r" using room data(3,4) by simp
  have limit: "n+1 < max_snat LENGTH('l)" using room data(3) fit by arith
  have insert: "MIf (h!x=0) (wvput TYPE('l) (z,0,w,x,a)) (RETURN a)
    \<le> vcost (if h!x=0 then vput k z 0 w x a else a) (40 * Suc k + 1)"
    by (rule vif, rule spec_postK[OF wvput_spec[OF data(6) fits x _ depth]])
       (rule iffD1[OF vbuckets_head[OF data(7) ix]], assumption, simp, rule spec_retK, simp)
  show ?thesis unfolding q wvqpush_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vnth[OF ix]], hypsubst)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule spec_bindK[OF insert], hypsubst)
     apply (rule spec_assertK[OF limit])
     apply (rule spec_bindK[OF vadd], hypsubst)
     apply (rule spec_bindK[OF vstore[OF space]], hypsubst)
     apply (rule spec_bindK[OF vstore[OF ix]], hypsubst)
     apply (rule spec_retK[where n=0], simp add: vqpush_def)
    by simp
qed

lemma wvqpop_exact:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and ne: "M \<noteq> {#}" and depth: "w \<le> 2^k"
  shows "wvqpop TYPE('l) z w q \<le> vcost (vqpop k z w q) (56 * Suc k + 13)"
proof -
  obtain a h n r where q: "q = (a,h,n,r)" by (cases q)
  note tree = vqrep_data(6)[OF rep[unfolded q]]
  note fits = vq_tree_fit[OF rep[unfolded q] fit]
  note ix = vqpop_indices[OF rep[unfolded q] ne]
  let ?x = "vfirst z 0 w a"
  have live: "vkeys M \<noteq> {}" using ne by simp
  obtain v j where read: "r ! (h ! ?x - 1) = (v,j)" by (cases "r ! (h ! ?x - 1)")
  have del: "MIf (j=0) (wvdel TYPE('l) (z,0,w,a)) (RETURN a)
    \<le> vcost (if j=0 then vdel k z 0 w a else a) (56 * Suc k + 1)"
    by (rule vif, rule spec_postK[OF wvdel_spec[OF tree fits live depth]], simp, rule spec_retK, simp)
  show ?thesis unfolding q wvqpop_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_first_spec[OF tree conjunct1[OF fits]]], hypsubst)
     apply (rule spec_bindK[OF vnth[OF ix(1)]], hypsubst)
     apply (rule spec_assertK, use ix(2) in arith)
     apply (rule spec_bindK[OF vsub], hypsubst)
     apply (rule spec_bindK[OF vnth[OF ix(4)]], hypsubst, simp only: read prod.case)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule spec_bindK[OF del], hypsubst)
     apply (rule spec_bindK[OF vstore[OF ix(1)]], hypsubst)
     apply (rule spec_retK[where n=0], simp only: vqpop_def Let_def read prod.case)
    by simp
qed

definition vqcost :: "nat \<Rightarrow> nat" where
  "vqcost k = 56 * Suc k + 23"

lemma wvqpush_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and x: "x < 2^w" and room: "u < C" and depth: "w \<le> 2^k"
  shows "wvqpush TYPE('l) z w (x,v) q \<le>
    SPECT (emb (\<lambda>q'. vqrep z w C q' (M+{#(x,v)#}) (Suc u)) (lift_acost (vqcost k *m Kveb)))"
  by (rule spec_moreK[OF spec_postK[OF wvqpush_exact[OF assms]]])
     (use vqpush_spec[OF rep x room depth, where v=v] in simp, unfold vqcost_def, arith)

lemma wvqpop_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and ne: "M \<noteq> {#}" and depth: "w \<le> 2^k"
  shows "wvqpop TYPE('l) z w q \<le> SPECT
    (emb (\<lambda>((a,v),q'). \<exists>L. M=L+{#(a,v)#} \<and> (\<forall>p\<in>#M. a \<le> fst p) \<and> vqrep z w C q' L u)
      (lift_acost (vqcost k *m Kveb)))"
proof -
  obtain x v q' L where pop: "vqpop k z w q = ((x,v),q')" "M=L+{#(x,v)#}"
    "\<forall>p\<in>#M. x \<le> fst p" "vqrep z w C q' L u" by (rule vqpop_spec[OF rep ne depth])
  show ?thesis
    apply (rule spec_moreK[OF spec_postK[OF wvqpop_exact[OF assms]]])
     apply (simp only: pop(1), hypsubst, simp only: prod.case)
     apply (rule exI[of _ L], rule conjI[OF pop(2) conjI[OF pop(3,4)]])
    by (simp add: vqcost_def)
qed

lemmas wvqlive_llvm =
  llvm_costed_refinement[OF wvqlive_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqlive_spec]
lemmas wvqpush_llvm =
  llvm_costed_refinement[OF wvqpush_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqpush_spec]
lemmas wvqpop_llvm =
  llvm_costed_refinement[OF wvqpop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqpop_spec]

end
