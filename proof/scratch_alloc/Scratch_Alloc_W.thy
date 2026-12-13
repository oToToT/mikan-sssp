section \<open>Allocation and disposal of scratch storage for one correction\<close>
theory Scratch_Alloc_W
  imports "Mikan_Region_Solver.Region_Solver" "Mikan_Aligned_Init.Aligned_Init_W"
begin
hide_const (open) Correctness.cost

definition wnew_layer :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (wlayer_ws,ecost) nrest" where
  "wnew_layer TY n = doN {
     mb \<leftarrow> mop_array_new bool1_assn False n;
     ix \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     mm \<leftarrow> wonew TY n;
     sq \<leftarrow> wmsetup_labels TY n;
     RETURN (mb,ix,mm,sq) }"

definition wnew_local :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wrws,ecost) nrest" where
  "wnew_local TY n z C = doN {
     ua \<leftarrow> mop_array_new bool1_assn False n;
     va \<leftarrow> mop_array_new bool1_assn False n;
     pa \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     qa \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     bk \<leftarrow> wonew TY n;
     ws \<leftarrow> waqinit TY z C n;
     RETURN (ua,va,pa,qa,bk,ws) }"

definition wnew_batch :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wseed_rows \<Rightarrow> (wwide_ws,ecost) nrest" where
  "wnew_batch TY n n2 z C rows = doN {
     ua \<leftarrow> mop_array_new bool1_assn False n2;
     pa \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     qa \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     bf \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     bk \<leftarrow> wonew TY n;
     ws \<leftarrow> waqinit TY z C n2;
     RETURN (ua,pa,qa,(bf,rows,ws),bk) }"

definition wdrop_layer :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wlayer_ws \<Rightarrow> (unit,ecost) nrest" where
  "wdrop_layer TY n W = (case W of (mb,ix,mm,sq) \<Rightarrow> doN {
      mop_free mb; mop_free ix; mop_free sq; wrelease TY vforget 0 n mm })"

definition wdrop_local :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wrws \<Rightarrow> (unit,ecost) nrest" where
  "wdrop_local TY n W = (case W of (ua,va,pa,qa,bk,ws) \<Rightarrow> doN {
     mop_free ua; mop_free va; mop_free pa; mop_free qa;
     waqfree TY ws; wrelease TY vforget 0 n bk })"

definition wdrop_batch :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wwide_ws \<Rightarrow> (unit,ecost) nrest" where
  "wdrop_batch TY n W = (case W of (ua,pa,qa,(bf,(s,t,u,v,ms),ws),bk) \<Rightarrow> doN {
     mop_free ua; mop_free pa; mop_free qa; mop_free bf;
     mop_free s; mop_free t; mop_free u; mop_free v; mop_free ms;
     waqfree TY ws; wrelease TY vforget 0 n bk })"

sepref_register "wonew TYPE('l::len2)" "wrelease TYPE('l::len2) vforget"
  "wnew_layer TYPE('l::len2)" "wnew_local TYPE('l::len2)" "wnew_batch TYPE('l::len2)"
  "wdrop_layer TYPE('l::len2)" "wdrop_local TYPE('l::len2)" "wdrop_batch TYPE('l::len2)"

sepref_def wonew_impl is "PR_CONST (wonew TYPE('l::len2))"
  :: "(wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wonew_def wonb_def wfor_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wdrop_buckets_impl is "uncurry2 (PR_CONST (wrelease TYPE('l::len2) vforget))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wrelease_def wrelease_body_def wfor_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wnew_layer_impl is "PR_CONST (wnew_layer TYPE('l::len2))"
  :: "(wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wlayer_ws_assn TYPE('l)"
  unfolding PR_CONST_def wnew_layer_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wnew_local_impl is "uncurry2 (PR_CONST (wnew_local TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wnew_local_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wnew_batch_impl is "uncurry4 (PR_CONST (wnew_batch TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wide_ws_assn TYPE('l)"
  unfolding PR_CONST_def wnew_batch_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wdrop_layer_impl is "uncurry (PR_CONST (wdrop_layer TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wlayer_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wdrop_layer_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wdrop_local_impl is "uncurry (PR_CONST (wdrop_local TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wdrop_local_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wdrop_batch_impl is "uncurry (PR_CONST (wdrop_batch TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wide_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wdrop_batch_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

definition Kscratch :: "(char list,nat) acost" where
  "Kscratch = Kgr + (Kaqinit + Kouter_drop)"
lemma scratch_parts: "Kgr \<le> Kscratch" "Kaqinit \<le> Kscratch" "Kouter_drop \<le> Kscratch" "cost'_narray_new 1 \<le> Kscratch"
  unfolding Kscratch_def by (fast intro: Kgr_parts(4) acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kscratch: "wfR2 Kscratch"
  by (simp add: Kscratch_def wfR2_Kgr wfR2_Kaqinit wfR2_Kouter_drop)

end
