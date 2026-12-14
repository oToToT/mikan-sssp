section \<open>Choosing and executing the required merges\<close>
theory Run_Schedule_W
  imports Schedule_Sizes
begin

hide_const (open) Correctness.cost

type_synonym wextra = "bool \<times> wlevel"
type_synonym wmerge_plan = "nat \<times> nat \<times> wlevel \<times> wextra"
abbreviation "wextra_assn TY \<equiv> bool1_assn \<times>\<^sub>a wlevel_assn TY"
abbreviation "wmerge_plan_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wlevel_assn TY \<times>\<^sub>a wextra_assn TY"

fun extra_code :: "merge_layer option \<Rightarrow> wextra" where
  "extra_code None = (False,given_level [] 0)"
| "extra_code (Some (xs,h,bm)) = (True,encode_level xs bm)"

abbreviation "plan_code nd extra \<equiv> (length (node_kids nd),inner_limit nd,
   encode_level (node_outer nd) (outer_limit nd),extra_code extra)"

definition wschedule :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    cp_children \<Rightarrow> wmerge_plan \<Rightarrow> wlayer_ws \<Rightarrow> (wlevels_reply,ecost) nrest" where
  "wschedule TY gr vs n cs plan W = (case plan of (m,bi,outer,deep,k,xs,bm) \<Rightarrow> doN {
     z \<leftarrow> MIf deep (wtwo_levels TY gr vs n m bi cs outer (k,xs,bm) W)
       (doN { mop_oarray_free xs; wone_level TY gr vs n m bi cs outer W });
     wclose_levels TY m z })"

sepref_register "wschedule TYPE('l::len2)"

sepref_def wschedule_impl is "uncurry5 (PR_CONST (wschedule TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (wmerge_plan_assn TYPE('l))\<^sup>d
    *\<^sub>a (wlayer_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wlevels_reply_assn TYPE('l)"
  unfolding PR_CONST_def wschedule_def by sepref_solver

definition Kschedule :: "(char list,nat) acost" where
   "Kschedule = Ktwo_levels + Kbcfree + cost ''if'' 1"

lemma schedule_parts:
  "Kone_level \<le> Kschedule" "Ktwo_levels \<le> Kschedule" "Kbcfree \<le> Kschedule"
  "cost ''if'' 1 \<le> Kschedule"
  unfolding Kschedule_def by (fast intro: two_levels_parts acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kschedule: "wfR2 Kschedule"
  by (simp add: Kschedule_def wfR2_Ktwo_levels wfR2_Kbcfree)

context node_schedule
begin

abbreviation "primary_vertices \<equiv> sorted_list_of_set (node_domain nd)"
abbreviation "out_level \<equiv> encode_level (node_outer nd) (outer_limit nd)"
abbreviation "answer \<equiv> schedule_answer S nd extra"

theorem schedule_bound:
  assumes success: passed and mem: "layer_clear N W"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "wschedule TYPE('l) join_graph primary_vertices (length primary_vertices) (cp_children_of table)
      (plan_code nd extra) W \<le> SPECT
      (emb (levels_reply N answer) (lift_acost ((2052 * units) *m Kschedule)))"
proof -
  interpret M: layer_measure N st to eid cst E c X d "node_domain nd" "node_kids nd"
     "pad_width nd" "inner_limit nd" table vol by (rule prepared[OF success])
  let ?k = "length (node_kids nd)"
  let ?cs = "cp_children_of table"
  let ?P = "layer_done N table answer"
  let ?A = "wone_level TYPE('l) join_graph primary_vertices (length primary_vertices) ?k (inner_limit nd) ?cs out_level W"
  let ?B = "\<lambda>x. wtwo_levels TYPE('l) join_graph primary_vertices (length primary_vertices) ?k (inner_limit nd) ?cs out_level x W"
  have eq: "answer = M.run_layer (node_domain nd) (scheduled_rows nd extra)"
    by (rule execution[unfolded if_P[OF success]])
  have lim: "length table < max_snat LENGTH('l)"
    unfolding dimensions by (rule le_less_trans[OF sizes(2) fit_units[OF room fit(2)]])
  have release: "wclose_levels TYPE('l) ?k y \<le> SPECT
    (emb (levels_reply N answer) (lift_acost ((2*?k+1) *m Kschedule)))" if "?P y" for y
    by (rule spec_weaken[OF close_levels_bound[OF that lim, unfolded dimensions]
        costmult_mono_right[OF schedule_parts(3)]])
  have branch: "(case extra_code extra of (deep,k,xs,bm) \<Rightarrow> MIf deep (?B (k,xs,bm))
       (doN { mop_oarray_free xs; ?A })) \<le> SPECT
    (emb ?P (lift_acost ((2048*units+1) *m Kschedule)))"
  proof (cases extra)
    case None
    note ok = fields(4)[unfolded None scheduled_layers.simps]
    note le = short_price_bound[OF success None]
    note run = M.short_bound[OF ok mem fit word_limit_le[OF le room], unfolded dimensions]
    have on: "?A \<le> SPECT (emb ?P (lift_acost ((2048 * units) *m Kschedule)))"
      unfolding eq unfolding None scheduled_layers.simps
      by (rule spec_moreK[OF spec_weaken[OF run costmult_mono_right[OF schedule_parts(1)]] le[unfolded dimensions None]])
    show ?thesis unfolding None extra_code.simps prod.case
      apply (rule mif_K[OF _ _ schedule_parts(4)], simp)
      apply (rule spec_bindK[OF oarray_free_K, unfolded add_0], simp)
      by (rule on[unfolded None])
  next
    case (Some l)
    obtain xs h bm where e: "extra=Some (xs,h,bm)" using Some by (cases l) auto
    note ok = fields(4)[unfolded e scheduled_layers.simps]
    note full = fields(5)[unfolded e secondary_rows.simps]
    note le = long_price_bound[OF success e]
    note run = M.long_bound[OF ok full refl mem fit word_limit_le[OF le room], unfolded dimensions]
    show ?thesis unfolding eq unfolding e extra_code.simps prod.case scheduled_layers.simps
      apply (rule mif_K[OF _ _ schedule_parts(4)])
       apply (rule spec_moreK[OF spec_weaken[OF run costmult_mono_right[OF schedule_parts(2)]] le[unfolded dimensions e]])
      by simp
  qed
  have cost: "(2048*units+1)+(2*?k+1) \<le> 2052*units" using sizes(1,2) by linarith
  have code: "\<exists>deep k xs bm. extra_code extra = (deep,k,xs,bm)" by (cases "extra_code extra") auto
  then obtain deep k xs bm where s: "extra_code extra=(deep,k,xs,bm)" by blast
  show ?thesis unfolding wschedule_def s prod.case
    by (rule spec_moreK[OF spec_bindK[OF branch[unfolded s prod.case] release] cost])
qed

lemmas wschedule_llvm =
  llvm_costed_refinement[OF wschedule_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] schedule_bound]

end
end
