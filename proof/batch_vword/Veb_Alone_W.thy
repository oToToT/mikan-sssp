section \<open>Testing whether a cluster has only one key\<close>
theory Veb_Alone_W
  imports Veb_Address_W
begin

definition wveb_alone :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (bool,ecost) nrest" where
  "wveb_alone TY z p w x a = doN {
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     MIf one (doN {
        ASSERT (x \<le> 1 \<and> p+(1-x) < max_snat LENGTH('l));
        y \<leftarrow> SPECc2 ''sub'' (-) 1 x;
        q \<leftarrow> SPECc2 ''add'' (+) p y;
        b \<leftarrow> mop_array_nth a q;
        SPECc2 ''icmp_eq'' (=) b z }) (doN {
        (lo,hi) \<leftarrow> wveb_bits TY w;
        ASSERT (p+1 < max_snat LENGTH('l));
        q \<leftarrow> SPECc2 ''add'' (+) p 1;
        b \<leftarrow> wveb_first TY z q hi a;
        SPECc2 ''icmp_eq'' (=) b z }) }"

sepref_register "wveb_alone TYPE('l::len2)"
sepref_def wveb_alone_impl is "uncurry4 (PR_CONST (wveb_alone TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wveb_alone_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma vrep_succ:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and w: "1 < w"
  shows "p+1 < max_snat LENGTH('l)"
  using vrep_addr(1)[OF vrep_big(2)[OF rep w]] fit by arith

lemma wveb_alone_spec:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and x: "x < 2^w"
  shows "wveb_alone TYPE('l) z p w x a \<le> vcost (valone z p w x a) 13"
proof -
  have succ: "p+1 = Suc p" by simp
  have four: "4 < max_snat LENGTH('l)" using fit by blast
  have idx: "p+(1-x) < length a" if "w=1" using vrep_addr(2)[OF rep that] by arith
  have le: "x \<le> 1" if "w=1" using x that by (simp; arith)
  have big: "1 < w" if "w\<noteq>1" using vrep_data(1)[OF rep] that by arith
  show ?thesis unfolding wveb_alone_def valone_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule vif[where n=11])
      apply (rule spec_moreK)
       apply (rule spec_assertK, use fit le idx in fastforce)
       apply (rule spec_bindK[OF vsub], hypsubst)
       apply (rule spec_bindK[OF vadd], hypsubst)
       apply (rule spec_bindK[OF vnth[OF idx]], assumption, hypsubst)
       apply (rule spec_postK[OF vcmp], simp)
      apply simp
     apply (rule spec_moreK)
      apply (rule spec_bindK[OF wveb_bits_spec[OF four]], hypsubst, simp only: prod.case)
      apply (rule spec_assertK, rule vrep_succ[OF rep fit big], assumption)
      apply (rule spec_bindK[OF vadd], hypsubst, simp only: succ)
      apply (rule spec_bindK[OF wveb_first_spec[OF vrep_big(2)[OF rep big] conjunct1[OF fit]]], assumption, hypsubst)
      apply (rule spec_postK[OF vcmp], simp)
     apply simp
    by simp
qed

end
