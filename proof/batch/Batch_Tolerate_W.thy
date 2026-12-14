section \<open>The stopping rule on machine words\<close>
theory Batch_Tolerate_W
  imports Target_Release_W Batch_Intersect_W
begin

text \<open>The exact mass is a sum over the targets of this particular
  division, before any wide cuts. Two quotients avoid both products
  in the abstract stopping rule. Equality accepts in both tests.\<close>

definition wtolerate :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "wtolerate TY tau M A C = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> tau \<noteq> 0);
     half \<leftarrow> SPECc2 ''udiv'' (div) A 2;
     small \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) C half;
     MIf small (RETURN True) (doN {
        cap \<leftarrow> SPECc2 ''udiv'' (div) M tau;
        SPECc2 ''icmp_sle'' (\<le>) C cap }) }"

sepref_register "wtolerate TYPE('l::len2)"

sepref_def wtolerate_impl is "uncurry3 (PR_CONST (wtolerate TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wtolerate_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma tolerate_quotients:
  assumes t: "tau \<noteq> 0"
  shows "tolerate M tau A C \<longleftrightarrow> C \<le> A div 2 \<or> C \<le> M div tau"
  unfolding tolerate_def using t by (simp add: less_eq_div_iff_mult_less_eq mult.commute)

lemma tolerate_bound:
  assumes f: "2 < max_snat LENGTH('l::len2)" "tau \<noteq> 0"
  shows "wtolerate TYPE('l) tau M A C \<le>
    SPECT (emb (\<lambda>x. x = tolerate M tau A C) (lift_acost (5 *m Kbatch_setup)))"
proof -
  have eq: "(5::nat) = 1+(1+((1+1)+1))" by simp
  show ?thesis unfolding wtolerate_def tolerate_quotients[OF f(2)]
    apply (subst eq, rule spec_assertK[OF conjI[OF f]])
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(7)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(3)]], hypsubst)
    apply (rule mif_K[OF _ _ setup_parts(6)])
    apply (rule spec_retK, simp)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(7)]], hypsubst)
    by (rule spec_postK[OF specc2_K[OF setup_parts(3)]], simp)
qed

lemmas wtolerate_llvm =
  llvm_costed_refinement[OF wtolerate_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] tolerate_bound]

end
