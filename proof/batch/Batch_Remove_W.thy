section \<open>Loop over a batch of compact targets\<close>
theory Batch_Remove_W
  imports Batch_Process_W
begin

text \<open>The table stores an array and its length per target. Each
  active iteration borrows one target by extracting its entry and
  restoring it after the call. After a heavy result no more entries
  are read and both traces survive to the end of the loop.\<close>

type_synonym wremoval_loop = "wexact_table \<times> wremoval"
abbreviation "wremoval_loop_assn TY \<equiv> wexact_table_assn TY \<times>\<^sub>a wremoval_assn TY"

definition wremove_body :: "'l::len2 itself \<Rightarrow> wseed_cfg \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wremoval_loop \<Rightarrow> (wremoval_loop,ecost) nrest" where
  "wremove_body TY cfg N mass i acc =
    (case acc of (table,(y,stop,ps,qs),aux) \<Rightarrow>
     MIf stop (RETURN (table,(y,stop,ps,qs),aux)) (doN {
       wforget ps;
       wforget qs;
       ((vs,z),table) \<leftarrow> mop_oarray_extract table i;
       result \<leftarrow> wprocess TY cfg N mass vs z y aux;
       table \<leftarrow> mop_oarray_upd table i (vs,z);
       RETURN (table,result) }))"

definition wremove :: "'l::len2 itself \<Rightarrow> wseed_cfg \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wremoval_loop \<Rightarrow> (wremoval_loop,ecost) nrest" where
  "wremove TY cfg N mass num acc =
    wfor TY 0 num (wremove_body TY cfg N mass) acc"

sepref_register "wremove_body TYPE('l::len2)" "wremove TYPE('l::len2)"

sepref_def wremove_body_impl is "uncurry4 (PR_CONST (wremove_body TYPE('l::len2)))"
  :: "(wseed_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wremoval_loop_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wremoval_loop_assn TYPE('l)"
  unfolding PR_CONST_def wremove_body_def by sepref_solver

sepref_def wremove_impl is "uncurry4 (PR_CONST (wremove TYPE('l::len2)))"
  :: "(wseed_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wremoval_loop_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wremoval_loop_assn TYPE('l)"
  unfolding PR_CONST_def wremove_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end
