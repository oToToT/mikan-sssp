section \<open>Computing subuniverse sizes and addresses\<close>
theory Veb_Address_W
  imports Veb_Read_W
begin

abbreviation "vfits TY z a \<equiv>
  length a < max_snat (len_of TY) \<and> 3 * z < max_snat (len_of TY) \<and> 4 < max_snat (len_of TY)"

definition wveb_bits :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wveb_bits TY w = doN {
     ASSERT (2 < max_snat LENGTH('l));
     lo \<leftarrow> SPECc2 ''udiv'' (div) w 2;
     ASSERT (lo \<le> w);
     hi \<leftarrow> SPECc2 ''sub'' (-) w lo;
     RETURN (lo,hi) }"

sepref_register "wveb_bits TYPE('l::len2)"
sepref_def wveb_bits_impl is "(PR_CONST (wveb_bits TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_bits_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_bits_spec:
  assumes fit: "4 < max_snat LENGTH('l::len2)"
  shows "wveb_bits TYPE('l) w \<le> vcost (vlo w,vhi w) 2"
  unfolding wveb_bits_def
  apply (rule spec_moreK)
   apply (rule spec_assertK, use fit in arith)
   apply (rule spec_bindK[OF vdiv], hypsubst)
   apply (rule spec_assertK, simp)
   apply (rule spec_bindK[OF vsub], hypsubst)
   apply (rule spec_retK[where n=0], rule refl)
  by simp

lemma wveb_pow_spec:
  assumes fit: "2^w < max_snat LENGTH('l::len2)"
  shows "wpub_pow2 TYPE('l) w \<le> vcost (2^w) 1"
proof -
  have s: "w < LENGTH('l)" using fit unfolding max_snat_def by simp
  show ?thesis unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF s fit])
    using specc2_K[OF Kveb_ops(8), of "(<<)" "1::nat" w] by (simp only: wpub_shift_one)
qed

definition wveb_space :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wveb_space TY w = doN {
     r \<leftarrow> wpub_pow2 TY w;
     ASSERT (3 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 3*r < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''mul'' (*) 3 r;
     ASSERT (4 \<le> n);
     SPECc2 ''sub'' (-) n 4 }"

sepref_register "wveb_space TYPE('l::len2)"
sepref_def wveb_space_impl is "(PR_CONST (wveb_space TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_space_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_space_spec:
  assumes w: "0 < w" and z: "2^w \<le> z" and fit: "vfits TYPE('l::len2) z a"
  shows "wveb_space TYPE('l) w \<le> vcost (vspace w) 3"
proof -
  have pow: "2^w < max_snat LENGTH('l)" using z fit by linarith
  show ?thesis unfolding wveb_space_def vspace_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_pow_spec[OF pow]], hypsubst)
     apply (rule spec_assertK, use fit z in linarith)
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_assertK, use vspace_eq[OF w] in linarith)
     apply (rule vsub)
    by simp
qed

definition wveb_child :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wveb_child TY p hi lo i = doN {
     s \<leftarrow> wveb_space TY hi;
     t \<leftarrow> wveb_space TY lo;
     ASSERT (p+s < max_snat LENGTH('l) \<and> p+s+1 < max_snat LENGTH('l) \<and>
       i*t < max_snat LENGTH('l) \<and> p+s+1+i*t < max_snat LENGTH('l));
     u \<leftarrow> SPECc2 ''add'' (+) p s;
     v \<leftarrow> SPECc2 ''add'' (+) u 1;
     r \<leftarrow> SPECc2 ''mul'' (*) i t;
     SPECc2 ''add'' (+) v r }"

sepref_register "wveb_child TYPE('l::len2)"
sepref_def wveb_child_impl is "uncurry3 (PR_CONST (wveb_child TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_child_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_child_spec:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and w: "1 < w" and i: "i < vcount w"
  shows "wveb_child TYPE('l) p (vhi w) (vlo w) i \<le> vcost (vchild p w i) 10"
proof -
  note big = vrep_big[OF rep w]
  note hi = wveb_space_spec[OF vbits(2)[OF w] vrep_data(2)[OF big(2)] fit]
  note lo = wveb_space_spec[OF vbits(1)[OF w] vrep_data(2)[OF big(3)[OF i]] fit]
  have bound: "p + vspace (vhi w) + 1 + i * vspace (vlo w) < max_snat LENGTH('l)"
    using vchild_inside[OF w i, where p=p] vrep_data(3)[OF rep] fit unfolding vchild_def by arith
  show ?thesis unfolding wveb_child_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF hi], hypsubst)
     apply (rule spec_bindK[OF lo], hypsubst)
     apply (rule spec_assertK, use bound in arith)
     apply (rule spec_bindK[OF vadd], hypsubst)+
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_postK[OF vadd], simp add: vchild_def)
    by simp
qed

end
