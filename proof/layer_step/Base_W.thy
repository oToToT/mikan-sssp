section \<open>The innermost merge of a band decomposition\<close>
theory Base_W
  imports Ascend_W
begin

type_synonym wbase_result = "wbout_table \<times> wtgi_row \<times> wlayer_done"
abbreviation "wbase_result_assn TY \<equiv> wbout_assn TY \<times>\<^sub>a wtarget_row_assn TY \<times>\<^sub>a wlayer_done_assn TY"

definition wbase :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    cp_children \<Rightarrow> wbout_table \<Rightarrow> wlayer_ws \<Rightarrow> (wbase_result,ecost) nrest" where
  "wbase TY gr vs n m k b cs os W = (case W of (mb,ix,mm,sq) \<Rightarrow> doN {
     (cs,os,mb,(nu,Us),ids,tg) \<leftarrow> wbinprep TY vs n m k cs os mb;
     z \<leftarrow> wkeep_join TY gr Us nu m m b (cs,ids,tg) (mb,ix,mm,sq);
     RETURN (os,(nu,Us),z) })"

sepref_register "wbase TYPE('l::len2)"
sepref_def wbase_impl is "uncurry8 (PR_CONST (wbase TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (wbout_assn TYPE('l))\<^sup>d *\<^sub>a (wlayer_ws_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wbase_result_assn TYPE('l)"
  unfolding PR_CONST_def wbase_def by sepref_solver

definition Kbase :: "(char list,nat) acost" where "Kbase = Kbinprep + Kkeep_join"
lemma base_parts: "Kbinprep \<le> Kbase" "Kkeep_join \<le> Kbase"
  unfolding Kbase_def by (rule acost_le_add_nat, rule acost_le_add_left)
lemma wfR2_Kbase: "wfR2 Kbase" by (simp add: Kbase_def wfR2_Kbinprep wfR2_Kkeep_join)

abbreviation "active_band vs os \<equiv> filter (\<lambda>v. v \<in> none_union os) vs"
abbreviation "inner_targets srcs os \<equiv> map (\<lambda>j. (j,active_band (fst (srcs ! j)) os)) [0..<length srcs]"
abbreviation "prepare_charge vs srcs os \<equiv>
  2*target_items os + 2*length os + length vs + 2*source_items srcs + 4*length srcs+4"

lemma prepare_charge_eq:
  "ttime (tinner_prepare vs srcs os mb) = prepare_charge vs srcs os"
proof -
  have e: "map (\<lambda>j. length (fst (srcs!j))) [0..<length srcs] = map (length \<circ> fst) srcs"
    by (rule nth_equalityI) simp_all
  show ?thesis unfolding tinner_prepare_parts tmark_none_eq tfilt_eq ttgi_eq tick_simps e
    by (simp only: diff_zero; arith)
qed

lemma active_band_set:
  assumes os: "\<forall>z\<in>set os. set (snd z) \<subseteq> set vs"
  shows "set (active_band vs os) = none_union os"
  using os unfolding none_union_def by auto

lemma inner_targets_good:
  assumes src: "\<forall>z\<in>set srcs. distinct (fst z)"
    and os: "\<forall>z\<in>set os. set (snd z) \<subseteq> set vs"
  shows "\<forall>t\<in>set (inner_targets srcs os). target_ok srcs (active_band vs os) t"
proof
  fix t assume "t \<in> set (inner_targets srcs os)"
  then obtain i where i: "i < length srcs" "t = (i,active_band (fst (srcs!i)) os)" by auto
  have d: "distinct (fst (srcs!i))" using src i(1) by simp
  show "target_ok srcs (active_band vs os) t" unfolding target_ok_def i(2) active_band_set[OF os]
    using i(1) d by auto
qed

lemma inner_restrictions:
  "restrictions srcs (inner_targets srcs os) =
     map (\<lambda>z. restrict_to z (active_band (fst z) os)) srcs"
  by (rule nth_equalityI) simp_all

context signed_rows
begin

abbreviation "base_answer vs srcs os b \<equiv>
   combine (active_band vs os) (map (\<lambda>z. restrict_to z (active_band (fst z) os)) srcs) b"
abbreviation "base_price vs srcs os b \<equiv>
   prepare_charge vs srcs os + (layer_price (active_band vs os) srcs (inner_targets srcs os) b + 0)"

definition base_done where
  "base_done vs srcs os b x \<longleftrightarrow> (case x of (outs,u,y) \<Rightarrow>
    outs = wbout_rows os \<and> u=(length (active_band vs os),active_band vs os) \<and>
    layer_done N srcs (base_answer vs srcs os b) y)"

theorem base_bound:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and src: "\<forall>z\<in>set srcs. source_ok z"
    and os: "\<forall>z\<in>set os. distinct (snd z) \<and> set (snd z) \<subseteq> set vs"
    and W: "layer_clear N W"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (base_price vs srcs os b)"
  shows "wbase TYPE('l) join_graph vs (length vs) (length srcs) (length os) b
       (cp_children_of srcs) (wbout_rows os) W \<le>
    SPECT (emb (base_done vs srcs os b) (lift_acost (base_price vs srcs os b *m Kbase)))"
proof -
  let ?us = "active_band vs os" and ?ts = "inner_targets srcs os"
  obtain sq where sq: "length sq=N" "W=layer_data N sq" using W unfolding layer_clear_def by blast
  have s: "\<forall>z\<in>set srcs. src_ok N z" using src unfolding source_ok_def by blast
  have out: "\<forall>z\<in>set os. distinct (snd z) \<and> set (snd z) \<subseteq> {..<N}" using os vs(2) by blast
  have good: "\<forall>t\<in>set ?ts. target_ok srcs ?us t"
    by (rule inner_targets_good) (use s os in \<open>auto simp: src_ok_def\<close>)
  have u: "distinct ?us" "set ?us \<subseteq> {..<N}" using vs by auto
  have n: "N < max_snat LENGTH('l)" "length srcs < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)"
    by (insert fit(2) room; unfold distrib_left; linarith)+
  have budget: "word_limit B (layer_price ?us srcs ?ts b)"
    by (rule order_trans[OF _ room], intro add_mono mult_le_mono order_refl, simp)
  have len: "length ?ts = length srcs" by simp
  note prep = spec_weaken[OF wbinprep_blank_spec[OF refl refl refl n vs s out, unfolded prepare_charge_eq
     binprep_encode_def prod.case] costmult_mono_right[OF base_parts(1)]]
  note step = spec_weaken[OF keep_join_bound[OF u src good W fit budget, unfolded inner_restrictions sq(2) len]
      costmult_mono_right[OF base_parts(2)]]
  show ?thesis unfolding wbase_def sq(2) prod.case len
    apply (rule spec_bindK[OF prep], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF step])
    by (rule spec_retK) (simp only: base_done_def prod.case simp_thms)
qed

lemmas wbase_llvm = llvm_costed_refinement[OF wbase_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] base_bound]

end
end
