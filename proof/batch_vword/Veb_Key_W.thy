section \<open>Splitting keys on words\<close>
theory Veb_Key_W
  imports Veb_Address_W
begin

definition wveb_order :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wveb_order TY x y = doN {
     less \<leftarrow> SPECc2 ''icmp_slt'' (<) x y;
     MIf less (RETURN (x,y)) (RETURN (y,x)) }"

sepref_register "wveb_order TYPE('l::len2)"
sepref_def wveb_order_impl is "uncurry (PR_CONST (wveb_order TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_order_def
  by sepref_solver

lemma wveb_order_spec:
  "wveb_order TYPE('l::len2) x y \<le> vcost (min x y,max x y) 2"
  unfolding wveb_order_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF specc2_K[OF Kveb_ops(10)]], hypsubst)
   apply (rule vif[where n=0])
    apply (rule spec_retK, simp add: min_def max_def)
   apply (rule spec_retK, simp add: min_def max_def)
  by simp

definition wveb_parts :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wveb_parts TY lo y = doN {
     d \<leftarrow> wpub_pow2 TY lo;
     ASSERT (d \<noteq> 0);
     i \<leftarrow> SPECc2 ''udiv'' (div) y d;
     ASSERT (i*d < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''mul'' (*) i d;
     ASSERT (t \<le> y);
     j \<leftarrow> SPECc2 ''sub'' (-) y t;
     RETURN (i,j) }"

sepref_register "wveb_parts TYPE('l::len2)"
sepref_def wveb_parts_impl is "uncurry (PR_CONST (wveb_parts TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_parts_def
  by sepref_solver

lemma wveb_parts_spec:
  assumes d: "2^lo < max_snat LENGTH('l::len2)" and y: "y < max_snat LENGTH('l)"
  shows "wveb_parts TYPE('l) lo y \<le> vcost (y div 2^lo,y mod 2^lo) 4"
proof -
  have e: "y div 2^lo * 2^lo + y mod 2^lo = y" by (rule div_mult_mod_eq)
  show ?thesis unfolding wveb_parts_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_pow_spec[OF d]], hypsubst)
     apply (rule spec_assertK, simp)
     apply (rule spec_bindK[OF vdiv], hypsubst)
     apply (rule spec_assertK, use e y in linarith)
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_assertK, use e in linarith)
     apply (rule spec_bindK[OF vsub], hypsubst)
     apply (rule spec_retK[where n=0], use e in \<open>simp only: prod.inject; arith\<close>)
    by simp
qed

end
