section \<open>Reclaiming the shared source table\<close>
theory Close_Levels_W
  imports Two_Layers_W
begin

type_synonym wlevels_reply = "bool \<times> int list \<times> wlayer_ws"
abbreviation "wlevels_reply_assn TY \<equiv> bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a wlayer_ws_assn TY"
definition levels_reply where
  "levels_reply N res z \<longleftrightarrow> (case z of (ok,l,W) \<Rightarrow> mround_result (ok,l)=res \<and> layer_clear N W)"

definition wclose_levels :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wlayer_done \<Rightarrow> (wlevels_reply,ecost) nrest" where
  "wclose_levels TY m z = (case z of (cs,y) \<Rightarrow> doN {
     wb_free_children TY m cs;
     RETURN y })"

sepref_register "wclose_levels TYPE('l::len2)"
sepref_def wclose_levels_impl is "uncurry (PR_CONST (wclose_levels TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wlayer_done_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wlevels_reply_assn TYPE('l)"
  unfolding PR_CONST_def wclose_levels_def by sepref_solver

lemma close_levels_bound:
  assumes ready: "layer_done N srcs res z" and fit: "length srcs < max_snat LENGTH('l::len2)"
  shows "wclose_levels TYPE('l) (length srcs) z \<le> SPECT
     (emb (levels_reply N res) (lift_acost ((2*length srcs+1) *m Kbcfree)))"
proof -
  obtain cs y where z: "z=(cs,y)" by (cases z)
  have out: "cs=cp_children_of srcs" "levels_reply N res y"
    using ready unfolding z layer_done_def levels_reply_def by (auto split: prod.splits)
  note free = wb_free_children_full[OF refl fit]
  show ?thesis unfolding wclose_levels_def z prod.case out(1)
    apply (rule spec_bindK[OF free, where b=0, unfolded add_0_right])
    by (rule spec_retK) (use out(2) in simp)
qed

lemmas wclose_levels_llvm =
  llvm_costed_refinement[OF wclose_levels_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] close_levels_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms signed_rows.wone_level_llvm signed_rows.wtwo_levels_llvm wclose_levels_llvm})
  then () else error "Oracle in layered merge sequence"
\<close>

end
