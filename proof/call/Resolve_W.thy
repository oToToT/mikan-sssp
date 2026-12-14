section \<open>Consuming the child result, including early failure\<close>
theory Resolve_W
  imports Open_Schedule_W
begin

hide_const (open) Correctness.cost

definition wcancel_plan :: "'l::len2 itself \<Rightarrow> cp_children \<Rightarrow> wmerge_plan \<Rightarrow> wlayer_ws
    \<Rightarrow> (wlevels_reply,ecost) nrest" where
  "wcancel_plan TY cs plan W = (case plan of (_,_,(k,os,_),_,h,xs,_) \<Rightarrow> doN {
     mop_oarray_free cs;
     wbi_free_outer TY k os;
     wbi_free_outer TY h xs;
     lab \<leftarrow> wmsetup_labels TY 0;
     RETURN (False,lab,W) })"

definition wresolve :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    wmerge_plan \<Rightarrow> bool \<times> cp_children \<times> wlayer_ws \<Rightarrow> (wlevels_reply,ecost) nrest" where
  "wresolve TY gr vs n plan z = (case z of (ok,cs,W) \<Rightarrow>
      MIf ok (wschedule TY gr vs n cs plan W) (wcancel_plan TY cs plan W))"

sepref_register "wcancel_plan TYPE('l::len2)" "wresolve TYPE('l::len2)"

sepref_def wcancel_plan_impl is "uncurry2 (PR_CONST (wcancel_plan TYPE('l::len2)))"
  :: "(cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (wmerge_plan_assn TYPE('l))\<^sup>d *\<^sub>a (wlayer_ws_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wlevels_reply_assn TYPE('l)"
  unfolding PR_CONST_def wcancel_plan_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wresolve_impl is "uncurry4 (PR_CONST (wresolve TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wmerge_plan_assn TYPE('l))\<^sup>d *\<^sub>a (wbsolve_out_assn TYPE('l) (wlayer_ws_assn TYPE('l)))\<^sup>d
    \<rightarrow>\<^sub>a wlevels_reply_assn TYPE('l)"
  unfolding PR_CONST_def wresolve_def by sepref_solver

definition Kresolve :: "(char list,nat) acost" where
  "Kresolve = Kschedule + cost'_narray_new 0"
lemma resolve_parts:
  "Kschedule \<le> Kresolve" "Kbcfree \<le> Kresolve" "cost'_narray_new 0 \<le> Kresolve" "cost ''if'' 1 \<le> Kresolve"
  unfolding Kresolve_def by (fast intro: schedule_parts acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kresolve: "wfR2 Kresolve" by (simp add: Kresolve_def wfR2_Kschedule)

lemma extra_rows:
  "\<exists>deep bm. extra_code extra = (deep,encode_level (secondary_rows extra) bm)"
  by (cases extra) (auto split: prod.splits)

context node_schedule
begin

lemma cancel_bound:
  assumes fit: "units < max_snat LENGTH('l::len2)" and mem: "layer_clear N W"
  shows "wcancel_plan TYPE('l) [] (plan_code nd extra) W \<le>
    SPECT (emb (levels_reply N NegCycle) (lift_acost ((2052*units) *m Kresolve)))"
proof -
  obtain deep bm where e: "extra_code extra = (deep,encode_level (secondary_rows extra) bm)"
    using extra_rows by blast
  have O: "length (sorted_rows (node_outer nd)) < max_snat LENGTH('l)" using fit sizes(3) by simp
  have X: "length (sorted_rows (secondary_rows extra)) < max_snat LENGTH('l)" using fit sizes(4) by simp
  note drop = costmult_mono_right[OF resolve_parts(2)]
  note free = spec_oneK[OF wmsetup_labels_spec[where 'l='l and n=0] resolve_parts(3)]
  show ?thesis unfolding wcancel_plan_def e prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF oarray_free_K], simp)
     apply (rule spec_bindK[OF spec_weaken[OF wbi_free_outer_spec[OF refl O] drop]])
     apply (rule spec_bindK[OF spec_weaken[OF wbi_free_outer_spec[OF refl X] drop]])
     apply (rule spec_bindK[OF free])
     apply (rule spec_retK[where n=0], simp add: levels_reply_def mround_result_def mem)
    using sizes(1,3,4) by (simp only: length_map; linarith)
qed

theorem resolve_bound:
  assumes kids: "if ok then passed \<and> cs = cp_children_of table else \<not>passed \<and> cs=[]"
    and mem: "layer_clear N W" and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "wresolve TYPE('l) join_graph primary_vertices (length primary_vertices)
    (plan_code nd extra) (ok,cs,W) \<le>
    SPECT (emb (levels_reply N answer) (lift_acost ((2053*units) *m Kresolve)))"
proof -
  have le: "2052*units+1 \<le> 2053*units" using sizes(1) by linarith
  show ?thesis unfolding wresolve_def prod.case
  proof (rule spec_moreK[OF _ le], rule mif_K[OF _ _ resolve_parts(4)])
    assume ok
    then have p: passed and eq: "cs=cp_children_of table" using kids by simp_all
    show "wschedule TYPE('l) join_graph primary_vertices (length primary_vertices) cs (plan_code nd extra) W
          \<le> SPECT (emb (levels_reply N answer) (lift_acost ((2052*units) *m Kresolve)))"
      unfolding eq by (rule spec_weaken[OF schedule_bound[OF p mem fit room] costmult_mono_right[OF resolve_parts(1)]])
  next
    assume "\<not>ok"
    then have p: "\<not>passed" and eq: "cs=[]" using kids by simp_all
    have r: "answer=NegCycle" by (rule execution[unfolded if_not_P[OF p]])
    show "wcancel_plan TYPE('l) cs (plan_code nd extra) W \<le>
          SPECT (emb (levels_reply N answer) (lift_acost ((2052*units) *m Kresolve)))"
      unfolding eq r by (rule cancel_bound[OF fit_units[OF room fit(2)] mem])
  qed
qed

lemmas wresolve_llvm =
  llvm_costed_refinement[OF wresolve_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] resolve_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms node_schedule.wresolve_llvm node_schedule.wschedule_llvm
    node_schedule.wopen_schedule_llvm node_schedule.wmake_extra_llvm})
  then () else error "Oracle in a schedule of merges"
\<close>

end
