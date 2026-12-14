section \<open>Linear reset after a budget interruption\<close>
theory Aligned_Drain_W
  imports Aligned_Pop_W
begin

subsection \<open>Draining an interrupted search\<close>

definition waqdrop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aqueue \<Rightarrow> (aqueue,ecost) nrest" where
  "waqdrop TY z w q = doN { (p,q) \<leftarrow> waqpop TY z w q; RETURN q }"

sepref_register "waqdrop TYPE('l::len2)"
sepref_def waqdrop_impl is "uncurry2 (PR_CONST (waqdrop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (aq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a aq_assn TYPE('l)"
  unfolding PR_CONST_def waqdrop_def
  by sepref_solver

definition waqdrain :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aqueue \<Rightarrow> (aqueue,ecost) nrest" where
  "waqdrain TY z w = monadic_WHILEIT (\<lambda>_. True) (waqlive TY z w) (waqdrop TY z w)"

sepref_register "waqdrain TYPE('l::len2)"
sepref_def waqdrain_impl is "uncurry2 (PR_CONST (waqdrain TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (aq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a aq_assn TYPE('l)"
  unfolding PR_CONST_def waqdrain_def
  by sepref_solver

definition waqclear :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aqueue \<Rightarrow> (aqueue,ecost) nrest" where
  "waqclear TY z w q = doN {
     (g,t,m,h,n,r) \<leftarrow> waqdrain TY z w q;
     RETURN (g,0,0,h,0,r) }"

sepref_register "waqclear TYPE('l::len2)"
sepref_def waqclear_impl is "uncurry2 (PR_CONST (waqclear TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (aq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a aq_assn TYPE('l)"
  unfolding PR_CONST_def waqclear_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma waqdrop_spec:
  assumes rep: "aqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C" and ne: "M \<noteq> {#}"
  shows "waqdrop TYPE('l) z w q \<le> SPECT
      (emb (\<lambda>q'. \<exists>L. size M = size L + 1 \<and> aqrep z w C q' L u) (lift_acost (42 *m Kveb)))"
proof -
  show ?thesis unfolding waqdrop_def
    apply (rule spec_bindK[OF waqpop_cost[OF assms], where b=0, unfolded add_0_right])
    subgoal for v
    proof -
      obtain x y q' where v: "v = ((x,y),q')" by (cases "fst v"; cases v; auto)
      assume "(\<lambda>((x,y),q'). \<exists>L. M = L + {#(x,y)#} \<and> (\<forall>p\<in>#M. x \<le> fst p) \<and> aqrep z w C q' L u \<and> fst (snd q') = x) v"
      then obtain L where l: "M=L+{#(x,y)#}" "aqrep z w C q' L u" unfolding v prod.case by blast
      show ?thesis unfolding v prod.case by (rule spec_retK, rule exI[of _ L]) (simp add: l)
    qed
    done
qed

lemma waqloop:
  assumes live: "waqlive TYPE('l::len2) z w q \<le> vcost go 4"
    and step: "go \<Longrightarrow> bindT (waqdrop TYPE('l) z w q) (waqdrain TYPE('l) z w)
        \<le> SPECT (emb P (lift_acost (n *m Kveb)))"
    and exit: "\<not>go \<Longrightarrow> P q"
  shows "waqdrain TYPE('l) z w q \<le> SPECT (emb P (lift_acost ((1+(4+(n+1))) *m Kveb)))"
proof -
  have call: "SPECT [() \<mapsto> cost ''call'' 1] \<le> vcost () 1"
    by (rule spec_oneK[OF _ Kveb_ops(11)]) (simp add: lift_acost_cost one_enat_def SPECT_single_emb')
  show ?thesis unfolding waqdrain_def
    apply (subst monadic_WHILEIT_unfold)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_assertK, simp)
    apply (rule spec_bindK[OF live], hypsubst)
    apply (rule vif)
     apply (rule step[unfolded waqdrain_def], assumption)
    by (rule spec_retK, rule exit, assumption)
qed

lemma waqdrain_spec:
  assumes rep: "aqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
  shows "waqdrain TYPE('l) z w q \<le>
    SPECT (emb (\<lambda>q'. aqrep z w C q' {#} u) (lift_acost (((size M+1)*aqtime) *m Kveb)))"
  using rep
proof (induction "size M" arbitrary: M q rule: less_induct)
  case less
  note live = waqlive_spec[OF less.prems, where 'l='l]
  show ?case
    apply (rule spec_moreK, rule waqloop[OF live, where n="42 + size M * aqtime"])
    subgoal premises ne
    proof -
      show ?thesis
        apply (rule spec_bindK[OF waqdrop_spec[OF less.prems fit ne]])
        subgoal premises R for q'
        proof -
          obtain L where size: "size M = size L + 1" and post: "aqrep z w C q' L u" using R by blast
          show ?thesis by (subst size, rule less.hyps[OF _ post]) (simp add: size)
        qed
        done
    qed
     apply (use less.prems in simp)
    by (simp add: distrib_right)
qed

lemma waqclear_spec:
  assumes rep: "aqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
  shows "waqclear TYPE('l) z w q \<le>
    SPECT (emb (\<lambda>q'. aqrep z w C q' {#} 0) (lift_acost (((size M+1)*aqtime) *m Kveb)))"
  unfolding waqclear_def
  apply (rule spec_bindK[OF waqdrain_spec[OF assms], where b=0, unfolded add_0_right])
  subgoal for q'
    by (cases q', simp only: prod.case, rule spec_retK, rule aqreset_spec, assumption)
  done

lemmas waqlive_llvm =
  llvm_costed_refinement[OF waqlive_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] waqlive_spec]
lemmas waqpush_llvm =
  llvm_costed_refinement[OF waqpush_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] waqpush_spec]
lemmas waqpop_llvm =
  llvm_costed_refinement[OF waqpop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] waqpop_cost]
lemmas waqclear_llvm =
  llvm_costed_refinement[OF waqclear_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] waqclear_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms waqlive_llvm waqpush_llvm waqpop_llvm waqclear_llvm})
  then () else error "Unexpected oracle in aligned queue operations"
\<close>

end
