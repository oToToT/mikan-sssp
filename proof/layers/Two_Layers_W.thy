section \<open>All three wide merges\<close>
theory Two_Layers_W
  imports One_Layer_W
begin

definition wtwo_levels :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    cp_children \<Rightarrow> wlevel \<Rightarrow> wlevel \<Rightarrow> wlayer_ws \<Rightarrow> (wlayer_done,ecost) nrest" where
  "wtwo_levels TY gr vs n m bi cs outer inner W = (case outer of (k,os,bo) \<Rightarrow>
    case inner of (h,xs,bm) \<Rightarrow> case W of (mb,ix,mm,sq) \<Rightarrow> doN {
     (os,xs,(nu,Us),mb) \<leftarrow> wdescend TY vs n k h os xs mb;
     y \<leftarrow> wone_level TY gr Us nu m bi cs (h,xs,bm) (mb,ix,mm,sq);
     wascend TY gr vs n m k bo os (nu,Us) y })"

sepref_register "wtwo_levels TYPE('l::len2)"

sepref_def wtwo_levels_impl is "uncurry8 (PR_CONST (wtwo_levels TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d
     *\<^sub>a (wlevel_assn TYPE('l))\<^sup>d *\<^sub>a (wlevel_assn TYPE('l))\<^sup>d *\<^sub>a (wlayer_ws_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wlayer_done_assn TYPE('l)"
  unfolding PR_CONST_def wtwo_levels_def by sepref_solver

definition Ktwo_levels :: "(char list,nat) acost" where "Ktwo_levels = Kdescend + Kone_level"
lemma two_levels_parts: "Kdescend \<le> Ktwo_levels" "Kone_level \<le> Ktwo_levels" "Kascend \<le> Ktwo_levels"
  unfolding Ktwo_levels_def by (fast intro: one_level_parts acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Ktwo_levels: "wfR2 Ktwo_levels" by (simp add: Ktwo_levels_def wfR2_Kdescend wfR2_Kone_level)

context signed_rows
begin

abbreviation "pair_result vs srcs bi os bo xs bm \<equiv>
  ascend_result vs srcs os bo (active_band vs os)
    (level_result (active_band vs os) srcs bi (active_rows os xs) bm)"
abbreviation "pair_price vs srcs bi os bo xs bm \<equiv>
  descend_price vs os xs + (one_price (active_band vs os) srcs bi (active_rows os xs) bm +
     ascend_price vs srcs os bo (active_band vs os))"

lemma pair_sizes:
  assumes "word_limit B (descend_price vs os xs)" "2*B+1 < max_snat LENGTH('l::len2)"
  shows "N < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)" "length xs < max_snat LENGTH('l)"
  by (insert assms; unfold distrib_left; linarith)+

theorem two_levels_bound:
  assumes ready: "ready_level vs srcs os" "ready_level (active_band vs os) srcs (active_rows os xs)"
    and full: "\<forall>z\<in>set xs. distinct (snd z) \<and> set (snd z) \<subseteq> set vs"
    and src: "\<forall>z\<in>set srcs. source_ok z"
    and first: "base_ready (active_band vs os) srcs bi (active_rows os xs)"
    and second: "good_reply (active_band vs os) (level_result (active_band vs os) srcs bi (active_rows os xs) bm)"
    and mem: "layer_clear N W"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (pair_price vs srcs bi os bo xs bm)"
  shows "wtwo_levels TYPE('l) join_graph vs (length vs) (length srcs) bi (cp_children_of srcs)
      (given_level os bo) (given_level xs bm) W \<le> SPECT
       (emb (layer_done N srcs (pair_result vs srcs bi os bo xs bm))
          (lift_acost (pair_price vs srcs bi os bo xs bm *m Ktwo_levels)))"
proof -
  obtain sq where W: "W = layer_data N sq" using mem unfolding layer_clear_def by blast
  note R = ready_facts[OF ready(1)]
  note cap = word_limit_le[OF le_add2 room]
  note sizes = pair_sizes[OF word_limit_le[OF le_add1 room] fit(2)]
  note down = descend_bound[OF R(1-3) full sizes]
  have k: "length (active_rows os xs)=length xs" by simp
  note middle = one_level_bound[OF ready(2) src first mem fit word_limit_le[OF le_add1 cap], unfolded k W]
  note up = ascend_bound[OF R(1,2) src R(4) second R(5) _ fit ascend_room[OF word_limit_le[OF le_add2 cap]]]
  show ?thesis unfolding wtwo_levels_def W prod.case k
    apply (rule spec_bindK[OF spec_weaken[OF down costmult_mono_right[OF two_levels_parts(1)]]], hypsubst,
      simp only: prod.case)
    apply (rule spec_bindK[OF spec_weaken[OF middle costmult_mono_right[OF two_levels_parts(2)]]])
    by (rule spec_weaken[OF up costmult_mono_right[OF two_levels_parts(3)]], assumption)
qed

lemmas wtwo_levels_llvm =
  llvm_costed_refinement[OF wtwo_levels_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] two_levels_bound]

end
end
