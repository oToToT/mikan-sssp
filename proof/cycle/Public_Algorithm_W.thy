section \<open>The full edge-list program with separate buffers for all live arrays\<close>
theory Public_Algorithm_W
  imports Public_Precheck_W
begin
hide_const (open) Correctness.cost

definition wpub_certificate :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> (nat \<times> int list,ecost) nrest" where
  "wpub_certificate TY n m st to raw = doN {
     es \<leftarrow> wpub_arcs TY n m st to raw;
     k \<leftarrow> wpub_bits TY n;
     ASSERT (k+1 < max_snat LENGTH('l));
     h \<leftarrow> SPECc2 ''add'' (+) k 1;
     (sv,seen,Tl) \<leftarrow> wpub_cert TY n h m es;
     mop_free es;
     mop_free seen;
     RETURN (sv,Tl) }"

definition wpub_consume :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> int list \<Rightarrow> int list
    \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_consume TY n m W sv src raw Tl = doN {
     r \<leftarrow> wcompact_solver TY n m W sv src raw Tl;
     mop_free raw;
     mop_free Tl;
     (case src of (N,M,V,(ms,(sf,df,fi),sb,db,bi),wl,ef,et) \<Rightarrow> doN {
       mop_free ms; mop_free sf; mop_free df; mop_free fi;
       mop_free sb; mop_free db; mop_free bi;
       mop_free wl; mop_free ef; mop_free et;
       RETURN r }) }"

definition wpub_core :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_core TY n m C = doN {
     (ef,et,wl,(sf,df,fi),(sb,db,bi),raw) \<leftarrow> wpub_rows_ready TY n m C;
     W \<leftarrow> wpub_weight TY m wl;
     (ms,v) \<leftarrow> wpub_vol TY n sf sb;
     (sv,Tl) \<leftarrow> wpub_certificate TY n m sf df raw;
     wpub_consume TY n m W sv (n,m,v,(ms,(sf,df,fi),sb,db,bi),wl,ef,et) raw Tl }"

sepref_register "wpub_certificate TYPE('l::len2)" "wpub_consume TYPE('l::len2)" "wpub_core TYPE('l::len2)"

sepref_def wpub_certificate_impl is "uncurry4 (PR_CONST (wpub_certificate TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
       (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wpub_certificate_def apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wpub_consume_impl is "uncurry6 (PR_CONST (wpub_consume TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
       (scale_source_assn TYPE('l))\<^sup>d *\<^sub>a (mlab_assn TYPE('l))\<^sup>d *\<^sub>a (mlab_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_consume_def by sepref_solver

sepref_def wpub_core_impl is "uncurry2 (PR_CONST (wpub_core TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_core_def by sepref_solver

definition wpub_rejected :: "'l::len2 itself \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_rejected TY = doN {
     mk \<leftarrow> mop_array_new bool1_assn False 0;
     ds \<leftarrow> wmsetup_labels TY 0;
     RETURN (0,mk,ds) }"

definition wpub_entry_valid :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_entry_valid TY n m s A = doN {
     (ns,mk,adj) \<leftarrow> wpub_prepare TY n m s A;
     (adj,N,cid,M,C) \<leftarrow> wpub_condense TY n ns adj;
     vforget ns;
     wdown_free TY n adj;
     z \<leftarrow> wpub_core TY N M C;
     mop_free C;
     wpub_restore TY n mk cid z }"

text \<open>The pre-check runs first. When its queue empties within its budget, its labels are
  the answer (tag 3); otherwise its arrays are freed and the full search runs.\<close>

definition wpub_entry_checked :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_entry_checked TY n m s A = doN {
     (hit,mk,lab) \<leftarrow> wpub_precheck TY n m s A;
     ASSERT (3 < max_snat LENGTH('l));
     MIf hit (RETURN (3,mk,lab)) (doN {
       mop_free mk;
       mop_free lab;
       wpub_entry_valid TY n m s A }) }"

definition wpub_entry :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_entry TY n m s A = doN {
     ok \<leftarrow> wpub_input TY n m s A;
     MIf ok (wpub_entry_checked TY n m s A) (wpub_rejected TY) }"

sepref_register "wpub_entry_valid TYPE('l::len2)" "wpub_entry_checked TYPE('l::len2)"
  "wpub_entry TYPE('l::len2)"

sepref_def wpub_entry_valid_impl is "uncurry3 (PR_CONST (wpub_entry_valid TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  supply dyn_free[OF is_init_medge, sepref_frame_free_rules]
  unfolding PR_CONST_def wpub_entry_valid_def
  by sepref

sepref_def wpub_entry_checked_impl is "uncurry3 (PR_CONST (wpub_entry_checked TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_entry_checked_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_entry_impl is "uncurry3 (PR_CONST (wpub_entry TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_entry_def wpub_rejected_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wpub_entry_impl.refine public_word_checks}) then ()
  else error "Oracle in public entry, array handling, or input validation"
\<close>

end
