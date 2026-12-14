section \<open>Turning one or two sized layouts into a single callback table\<close>
theory Open_Schedule_W
  imports Run_Schedule_W
begin

hide_const (open) Correctness.cost

definition wno_extra :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (wextra,ecost) nrest" where
  "wno_extra TY dummy = doN {
     xs \<leftarrow> mop_oarray_new 0;
     RETURN (False,0,xs,0) }"

definition wmake_extra :: "'l::len2 itself \<Rightarrow> wsized_node \<Rightarrow> (wextra,ecost) nrest" where
  "wmake_extra TY y = (case y of (m,k,ks,t,bi,os,w,bo) \<Rightarrow> doN {
     wrelease TY (\<lambda>(vs,e). vforget vs) 0 m ks;
     (k,xs) \<leftarrow> wflat_outer TY k os;
     RETURN (True,k,xs,bo) })"

definition wopen_schedule :: "'l::len2 itself \<Rightarrow> wsized_node \<Rightarrow> wextra \<Rightarrow>
  (wbsolve_kid_rows \<times> wmerge_plan,ecost) nrest" where
  "wopen_schedule TY x y = (case x of (m,k,ks,t,bi,os,w,bo) \<Rightarrow> doN {
     (m,kids) \<leftarrow> wflat_children TY m ks;
     (k,xs) \<leftarrow> wflat_outer TY k os;
     RETURN (kids,m,bi,(k,xs,bo),y) })"

sepref_register "wno_extra TYPE('l::len2)" "wmake_extra TYPE('l::len2)" "wopen_schedule TYPE('l::len2)"

sepref_def wno_extra_impl is "PR_CONST (wno_extra TYPE('l::len2))"
  :: "(wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wextra_assn TYPE('l)"
  unfolding PR_CONST_def wno_extra_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wmake_extra_impl is "PR_CONST (wmake_extra TYPE('l::len2))"
  :: "(wsized_node_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wextra_assn TYPE('l)"
  unfolding PR_CONST_def wmake_extra_def wrelease_def wrelease_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wopen_schedule_impl is "uncurry (PR_CONST (wopen_schedule TYPE('l::len2)))"
  :: "(wsized_node_assn TYPE('l))\<^sup>d *\<^sub>a (wextra_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbsolve_rows_assn TYPE('l) \<times>\<^sub>a wmerge_plan_assn TYPE('l)"
  unfolding PR_CONST_def wopen_schedule_def by sepref_solver

definition Kopen_schedule :: "(char list,nat) acost" where
  "Kopen_schedule = Kflat_all + Kouter_drop + cost'_narray_new 1"

lemma open_parts:
  "Kflat_all \<le> Kopen_schedule" "Kouter_drop \<le> Kopen_schedule" "cost'_narray_new 1 \<le> Kopen_schedule"
  unfolding Kopen_schedule_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kopen_schedule: "wfR2 Kopen_schedule"
  by (simp add: Kopen_schedule_def wfR2_Kflat_all wfR2_Kouter_drop)

lemma empty_schedule:
  "wno_extra TYPE('l::len2) dummy \<le> SPECT
    (emb (\<lambda>y. y=extra_code None) (lift_acost (1 *m Kopen_schedule)))"
  unfolding wno_extra_def
  apply (rule spec_bindK[OF spec_weaken[OF oarray_new_spec[where n=0] narray_new_K[OF open_parts(3)]],
      where b=0, unfolded add_0_right add_0], hypsubst)
  by (rule spec_retK, simp)

context node_schedule
begin

lemma flatten_level:
  assumes items: "target_items (sorted_rows os) \<le> units"
    and len: "length os \<le> units" and fit: "units < max_snat LENGTH('l::len2)"
  shows "wflat_outer TYPE('l) (length os) (wb_outer_raw (sorted_rows os)) \<le> SPECT
    (emb (\<lambda>r. r=(length os,wbout_rows (sorted_rows os))) (lift_acost ((3*units) *m Kopen_schedule)))"
proof -
  have n: "length (sorted_rows os) < max_snat LENGTH('l)" using len fit by simp
  have lf: "length (snd x) < max_snat LENGTH('l)" if "x \<in> set (sorted_rows os)" for x
    by (rule row_fits[OF items fit that])
  note A = wflat_outer_spec[OF n lf, unfolded length_map]
  show ?thesis by (rule spec_moreK[OF spec_weaken[OF A costmult_mono_right[OF open_parts(1)]]], assumption)
    (insert len items sizes(1), linarith)
qed

lemma make_extra_bound:
  assumes e: "extra=Some (xs,h,bm)"
    and y: "sized_node Ps (Band_Node P (node_kids nd) t bi xs h bm) y"
    and fit: "units < max_snat LENGTH('l::len2)"
  shows "wmake_extra TYPE('l) y \<le> SPECT
    (emb (\<lambda>r. r=extra_code extra) (lift_acost ((5*units) *m Kopen_schedule)))"
proof -
  let ?ks = "ordered_kids (node_kids nd)"
  have f: "(\<lambda>(vs,e). vforget vs) x = RETURNT ()" for x :: "nat list \<times> nat"
    by (cases x, simp add: vforget_ret_flat)
  have l: "length (node_kids nd) = 0 + length ?ks" by simp
  note drop = wrelease_spec[OF f l le_less_trans[OF sizes(2) fit],
    unfolded length_map replicate_0 append_Nil]
  have eq: "secondary_rows extra=xs" by (simp only: e secondary_rows.simps)
  have c: "extra_code extra=(True,encode_level xs bm)" by (simp only: e extra_code.simps)
  note rows = flatten_level[OF rows_length(2) sizes(4) fit, unfolded eq]
  show ?thesis unfolding wmake_extra_def code_of_node[OF y] prod.case c
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF spec_weaken[OF drop costmult_mono_right[OF open_parts(2)]]])
     apply (rule spec_bindK[OF rows], hypsubst, simp only: prod.case length_map)
     apply (rule spec_retK[where n=0], rule refl)
    using sizes(1,2) by linarith
qed

lemma open_schedule_bound:
  assumes x: "sized_node Ps nd x" and fit: "units < max_snat LENGTH('l::len2)"
  shows "wopen_schedule TYPE('l) x (extra_code extra) \<le> SPECT
    (emb (\<lambda>r. r=(wbsolve_rows (ordered_kids (node_kids nd)),plan_code nd extra))
       (lift_acost ((6*units) *m Kopen_schedule)))"
proof -
  let ?ks = "ordered_kids (node_kids nd)"
  have n: "length ?ks < max_snat LENGTH('l)" using fit sizes(2) by simp
  have lf: "length (fst x) < max_snat LENGTH('l)" if "x \<in> set ?ks" for x
    by (rule row_fits[OF kids_length fit that])
  note K = wflat_children_spec[OF n lf, unfolded length_map]
  have a: "map (Some \<circ> wflat_kid_of) ?ks = wbsolve_rows ?ks" by (simp add: wflat_kid_of_def comp_def)
  note kids = spec_weaken[OF K[unfolded a] costmult_mono_right[OF open_parts(1)]]
  note rows = flatten_level[OF rows_length(1) sizes(3) fit]
  show ?thesis unfolding wopen_schedule_def supplied_node[OF x] prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF kids], assumption, hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF rows], hypsubst, simp only: prod.case length_map)
     apply (rule spec_retK[where n=0], rule refl)
    using sizes(1,2) kids_length by linarith
qed

lemmas wmake_extra_llvm =
  llvm_costed_refinement[OF wmake_extra_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] make_extra_bound]
lemmas wopen_schedule_llvm =
  llvm_costed_refinement[OF wopen_schedule_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] open_schedule_bound]

end
end
