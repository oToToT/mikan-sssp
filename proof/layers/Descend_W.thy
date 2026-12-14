section \<open>Finding the common domain of the middle rows\<close>
theory Descend_W
  imports Clip_Layer_W
begin

type_synonym wdescent = "wbout_table \<times> wbout_table \<times> wtgi_row \<times> bool list"
abbreviation "wdescent_assn TY \<equiv> wbout_assn TY \<times>\<^sub>a wbout_assn TY \<times>\<^sub>a
    wtarget_row_assn TY \<times>\<^sub>a array_assn bool1_assn"

definition wdescend :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   wbout_table \<Rightarrow> wbout_table \<Rightarrow> bool list \<Rightarrow> (wdescent,ecost) nrest" where
  "wdescend TY vs n k h os xs mb = doN {
     (os,mb) \<leftarrow> wbmark_none TY True k os mb;
     u \<leftarrow> wtgi_filter TY vs mb n;
     xs \<leftarrow> wfilter_layer TY mb h xs;
     (os,mb) \<leftarrow> wbmark_none TY False k os mb;
     RETURN (os,xs,u,mb) }"

sepref_register "wdescend TYPE('l::len2)"

sepref_def wdescend_impl is "uncurry6 (PR_CONST (wdescend TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wbout_assn TYPE('l))\<^sup>d *\<^sub>a (wbout_assn TYPE('l))\<^sup>d
     *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wdescent_assn TYPE('l)"
  unfolding PR_CONST_def wdescend_def by sepref_solver

definition Kdescend :: "(char list,nat) acost" where "Kdescend = Kbmark + Ktgi0"
lemma descend_parts: "Kbmark \<le> Kdescend" "Ktgi0 \<le> Kdescend"
  unfolding Kdescend_def by (rule acost_le_add_nat, rule acost_le_add_left)
lemma wfR2_Kdescend: "wfR2 Kdescend" by (simp add: Kdescend_def wfR2_Kbmark wfR2_Ktgi0)

abbreviation "flat_domain vs \<equiv> (length vs,vs)"
abbreviation "active_rows os xs \<equiv> map (\<lambda>z. (fst z,active_band (snd z) os)) xs"
abbreviation "marker_bill os \<equiv> 2*target_items os + 6*length os+1"
abbreviation "descend_price vs os xs \<equiv> marker_bill os + (12*length vs+3 +
    (layer_clip_charge xs + (marker_bill os+0)))"

lemma descend_bound:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and os: "\<forall>z\<in>set os. distinct (snd z) \<and> set (snd z) \<subseteq> set vs"
    and xs: "\<forall>z\<in>set xs. distinct (snd z) \<and> set (snd z) \<subseteq> set vs"
    and fit: "N < max_snat LENGTH('l::len2)" "length os < max_snat LENGTH('l)" "length xs < max_snat LENGTH('l)"
  shows "wdescend TYPE('l) vs (length vs) (length os) (length xs) (wbout_rows os) (wbout_rows xs) (empty_bits N) \<le>
    SPECT (emb (\<lambda>r. r=(wbout_rows os,wbout_rows (active_rows os xs),flat_domain (active_band vs os),empty_bits N))
      (lift_acost (descend_price vs os xs *m Kdescend)))"
proof -
  let ?mb = "mark_none True os (empty_bits N)"
  have out: "\<forall>z\<in>set os. set (snd z) \<subseteq> {..<N}" using os vs(2) by blast
  have off: "\<forall>v<N. \<not> empty_bits N ! v" by simp
  note mark = mark_none_true[OF length_replicate off out]
  have vn: "length vs < max_snat LENGTH('l)" by (rule le_less_trans[OF len_le_N[OF vs] fit(1)])
  have small: "length (snd z) < max_snat LENGTH('l)" if "z \<in> set os \<union> set xs" for z
    by (rule le_less_trans[OF len_le_N fit(1)]) (use os xs vs(2) that in blast)+
  have vis: "\<forall>v\<in>set (snd z). v < length ?mb" if "z \<in> set os \<union> set xs" for z
    using os xs vs(2) that mark(1) by (auto; blast)
  have ov: "\<forall>v\<in>set vs. v < length ?mb" using vs(2) mark(1) by auto
  have eq: "filter ((!) ?mb) ys = active_band ys os" if "set ys \<subseteq> set vs" for ys
    by (rule filter_cong[OF refl]) (use that ov mark in auto)
  have rows: "map (reduced_row ?mb) xs = active_rows os xs"
    by (rule map_cong[OF refl]) (use xs in \<open>auto simp: eq\<close>)
  have set_bits: "wbmark_none TYPE('l) True (length os) (wbout_rows os) (empty_bits N) \<le>
      SPECT (emb (\<lambda>r. r = (wbout_rows os,?mb)) (lift_acost (marker_bill os *m Kdescend)))"
    by (rule spec_weaken[OF wbmark_none_spec[OF refl fit(2)] costmult_mono_right[OF descend_parts(1)]])
       (use small out in auto)
  have unset: "wbmark_none TYPE('l) False (length os) (wbout_rows os) ?mb \<le>
      SPECT (emb (\<lambda>r. r = (wbout_rows os,empty_bits N)) (lift_acost (marker_bill os *m Kdescend)))"
    by (rule spec_weaken[OF wbmark_none_spec[OF refl fit(2), where x=False and mb="?mb",
        unfolded wbmark_none_restore[OF out]] costmult_mono_right[OF descend_parts(1)]]) (use small vis in blast)+
  note us = spec_weaken[OF wtgi_filter_spec[OF refl vn ov, unfolded eq[OF subset_refl]] costmult_mono_right[OF descend_parts(2)]]
  note active = spec_weaken[OF filter_layer_bound[OF fit(3), where mb="?mb", unfolded rows]
      costmult_mono_right[OF descend_parts(2)]]
  show ?thesis unfolding wdescend_def
    apply (rule spec_bindK[OF set_bits], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF us], hypsubst)
    apply (rule spec_bindK[OF active], (rule small, blast), (rule vis, blast), hypsubst)
    apply (rule spec_bindK[OF unset], hypsubst, simp only: prod.case)
    by (rule spec_retK) simp
qed

lemmas wdescend_llvm =
  llvm_costed_refinement[OF wdescend_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] descend_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdescend_llvm signed_rows.wascend_llvm signed_rows.wbase_llvm})
  then () else error "Oracle in layered merge"
\<close>

end
