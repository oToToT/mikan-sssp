section \<open>Ball search with the array-backed queue\<close>
theory Veb_Ball_W
  imports "Mikan_Batch_Vqword.Veb_Drain_W" "Mikan_Batch_Vsearch.Veb_Search"
begin

abbreviation "wvx_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a wgs_nat T \<times>\<^sub>a vq_assn T"
abbreviation "wvs_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a wgs_nat T \<times>\<^sub>a vq_assn T
     \<times>\<^sub>a bkt_assn T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' T"
abbreviation "wvr_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a wgs_nat T \<times>\<^sub>a vq_assn T
     \<times>\<^sub>a bkt_assn T \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' T"

definition wvsrelax where
  "wvsrelax T z w = vsrelax T (wvqpush T z w)"

sepref_register "wvsrelax TYPE('l::len2)"
sepref_def wvsrelax_impl is "uncurry10 (PR_CONST (wvsrelax TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wvx_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wvx_assn TYPE('l)"
  unfolding PR_CONST_def wvsrelax_def vsrelax_def
  by sepref_solver

definition wvsstep where
  "wvsstep T z w = vsstep T (wvqpush T z w) (wvqpop T z w)"

sepref_register "wvsstep TYPE('l::len2)"
sepref_def wvsstep_impl is "uncurry10 (PR_CONST (wvsstep TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wvs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wvs_assn TYPE('l)"
  unfolding PR_CONST_def wvsstep_def vsstep_def vsprocess_def vssettle_def wfor_def
  apply (fold wvsrelax_def)
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wvslive where
  "wvslive T z w = vslive (wvqlive T z w)"

sepref_register "wvslive TYPE('l::len2)"
sepref_def wvslive_impl is "uncurry2 (PR_CONST (wvslive TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wvs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wvslive_def vslive_def
  by sepref_solver

definition wvsball where
  "wvsball T z w = vsball T (wvqpush T z w) (wvqpop T z w) (wvqlive T z w) (wvqclear T z w)"

sepref_register "wvsball TYPE('l::len2)"
sepref_def wvsball_impl is "uncurry14 (PR_CONST (wvsball TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (array_assn (sint_assn' TYPE('l)))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wvr_assn TYPE('l)"
  unfolding PR_CONST_def wvsball_def vsball_def
  apply (fold wvslive_def wvsstep_def)
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

end
