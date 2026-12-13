section \<open>Draining an interrupted search\<close>
theory Veb_Drain_W
  imports Veb_Cost_W
begin

definition wvqdrop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqdrop TY z w q = doN { (p,q) \<leftarrow> wvqpop TY z w q; RETURN q }"

sepref_register "wvqdrop TYPE('l::len2)"
sepref_def wvqdrop_impl is "uncurry2 (PR_CONST (wvqdrop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqdrop_def
  by sepref_solver

definition wvqdrain :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqdrain TY z w = monadic_WHILEIT (\<lambda>_. True) (wvqlive TY z w) (wvqdrop TY z w)"

sepref_register "wvqdrain TYPE('l::len2)"
sepref_def wvqdrain_impl is "uncurry2 (PR_CONST (wvqdrain TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqdrain_def
  by sepref_solver

definition wvqclear :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqclear TY z w q = doN {
     (a,h,n,r) \<leftarrow> wvqdrain TY z w q;
     RETURN (a,h,0,r) }"

sepref_register "wvqclear TYPE('l::len2)"
sepref_def wvqclear_impl is "uncurry2 (PR_CONST (wvqclear TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqclear_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver


lemma wvqdrop_exact:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and ne: "M \<noteq> {#}" and depth: "w \<le> 2^k"
  shows "wvqdrop TYPE('l) z w q \<le> vcost (snd (vqpop k z w q)) (56 * Suc k + 13)"
  unfolding wvqdrop_def
  apply (rule spec_bindK[OF wvqpop_exact[OF assms], where b=0, unfolded add_0_right], hypsubst)
  by (simp only: case_prod_unfold, rule spec_retK, rule refl)

lemma wvqloop:
  assumes live: "wvqlive TYPE('l::len2) z w q \<le> vcost go 8"
    and step: "go \<Longrightarrow> bindT (wvqdrop TYPE('l) z w q) (wvqdrain TYPE('l) z w)
        \<le> SPECT (emb P (lift_acost (n *m Kveb)))"
    and exit: "\<not>go \<Longrightarrow> P q"
  shows "wvqdrain TYPE('l) z w q \<le> SPECT (emb P (lift_acost ((1+(8+(n+1))) *m Kveb)))"
proof -
  have call: "SPECT [() \<mapsto> cost ''call'' 1] \<le> vcost () 1"
    by (rule spec_oneK[OF _ Kveb_ops(11)]) (simp add: lift_acost_cost one_enat_def SPECT_single_emb')
  show ?thesis unfolding wvqdrain_def
    apply (subst monadic_WHILEIT_unfold)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_assertK, simp)
    apply (rule spec_bindK[OF live], hypsubst)
    apply (rule vif)
     apply (rule step[unfolded wvqdrain_def], assumption)
    by (rule spec_retK, rule exit, assumption)
qed

lemma wvqdrain_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C" and depth: "w \<le> 2^k"
  shows "wvqdrain TYPE('l) z w q \<le>
    SPECT (emb (\<lambda>q'. vqrep z w C q' {#} u) (lift_acost (((size M+1)*vqcost k) *m Kveb)))"
  using rep
proof (induction "size M" arbitrary: M q rule: less_induct)
  case less
  note live = wvqlive_spec[OF less.prems fit]
  show ?case
    apply (rule spec_moreK, rule wvqloop[OF live, where n="(56 * Suc k + 13) + size M * vqcost k"])
    subgoal premises ne
    proof -
      obtain x v q' L where pop: "vqpop k z w q = ((x,v),q')" and eq: "M=L+{#(x,v)#}"
        and post: "vqrep z w C q' L u"
        by (rule vqpop_spec[OF less.prems ne depth]) blast
      have size: "size M = size L + 1" using eq by simp
      note drop = wvqdrop_exact[OF less.prems fit ne depth, unfolded pop snd_conv]
      show ?thesis
        apply (rule spec_bindK[OF drop], hypsubst)
        apply (subst size)
        by (rule less.hyps[OF _ post]) (simp add: size)
    qed
     apply (use less.prems in simp)
    by (simp add: vqcost_def distrib_right)
qed

lemma wvqclear_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C" and depth: "w \<le> 2^k"
  shows "wvqclear TYPE('l) z w q \<le>
    SPECT (emb (\<lambda>q'. vqrep z w C q' {#} 0) (lift_acost (((size M+1)*vqcost k) *m Kveb)))"
  unfolding wvqclear_def
  apply (rule spec_bindK[OF wvqdrain_spec[OF assms], where b=0, unfolded add_0_right])
  subgoal for q'
    by (cases q', simp only: prod.case, rule spec_retK)
       (use vqreset_spec[where z=z and w=w and C=C and q=q' and n=u] in \<open>simp add: vqreset_def\<close>)
  done

lemmas wvqclear_llvm =
  llvm_costed_refinement[OF wvqclear_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqclear_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wvqlive_llvm wvqpush_llvm wvqpop_llvm wvqclear_llvm})
  then () else error "Unexpected oracle in queue operations"
\<close>

end
