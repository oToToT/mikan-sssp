section \<open>Machine words and growable arrays of vertex records\<close>
theory Word_Operations
  imports "Mikan_Counted.Heavy_RAM" Dyn
begin

hide_const (open) Correctness.cost

lemma wsints: "\<bar>x\<bar> < int (max_snat LENGTH('l::len2)) \<Longrightarrow> x \<in> sints LENGTH('l)"
  by (simp add: min_sint_def max_sint_def max_snat_def abs_less_iff)

lemma acost_le_scale: "1 \<le> k \<Longrightarrow> (X :: ('x, nat) acost) \<le> k *m X"
  by (cases X) (auto simp: costmult_def less_eq_acost_def)

text \<open>A natural below \<open>2^(l-1)\<close> has the same bits as an integer; the conversion is free.\<close>

definition wint :: "nat \<Rightarrow> (int, ecost) nrest" where "wint x = RETURN (int x)"

lemma wint_hnr[sepref_fr_rules]: "(\<lambda>x. return x, wint) \<in> (snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wint_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

sepref_register wint

type_synonym 'l wpair = "'l word \<times> 'l word"
type_synonym 'l wbkt = "'l wpair ptr \<times> 'l word \<times> 'l word"

abbreviation wpair_assn :: "'l::len2 itself \<Rightarrow> nat \<times> nat \<Rightarrow> 'l wpair \<Rightarrow> assn" where
  "wpair_assn T \<equiv> snat_assn \<times>\<^sub>a snat_assn"
abbreviation bkt_assn :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> 'l wbkt \<Rightarrow> assn" where
  "bkt_assn T \<equiv> dyn_assn (wpair_assn T)"

lemma acost_le_add_left_trans: "(a :: ('x, nat) acost) \<le> x \<Longrightarrow> a \<le> y + x"
  using acost_le_trans_nat[OF _ acost_le_add_left] .

lemma acost_le_add_right_trans: "(a :: ('x, nat) acost) \<le> x \<Longrightarrow> a \<le> x + y"
  using acost_le_trans_nat[OF _ acost_le_add_nat] .

subsection \<open>Epochs, distance limits and arithmetic bounds\<close>

definition wcd :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int, ecost) nrest" where
  "wcd TY D = doN { ASSERT (2 < max_snat LENGTH('l) \<and> 2 * D < max_snat LENGTH('l)); d2 \<leftarrow> SPECc2 ''mul'' (*) 2 D; wint d2 }"

definition wsuc :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wsuc TY t = doN { ASSERT (t + 1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) t 1 }"

sepref_register "wcd TYPE('l::len2)" "wsuc TYPE('l::len2)"

sepref_def wcd_impl is "PR_CONST (wcd TYPE('l::len2))" :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wcd_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsuc_impl is "PR_CONST (wsuc TYPE('l::len2))" :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wsuc_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wsuc_simr:
  assumes "t + 1 < max_snat LENGTH('l::len2)" "cost ''add'' 1 \<le> K"
  shows "simr (=) K (step 1 (Suc t)) (wsuc TYPE('l) t)"
proof (rule simr_step[where R = "(=)"])
  show "wsuc TYPE('l) t \<le> SPECT (emb (\<lambda>r. r = Suc t) (lift_acost (cost ''add'' 1)))"
    unfolding wsuc_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using assms(1) by (auto simp: lift_acost_cost one_enat_def intro!: emb_leI)
  show "cost ''add'' 1 \<le> 1 *m K" using assms(2) by simp
qed

lemma wcd_simr:
  assumes "2 < max_snat LENGTH('l::len2)" "2 * D < max_snat LENGTH('l)" "cost ''mul'' 1 \<le> K"
  shows "simr (=) K (step 1 (int (2 * D))) (wcd TYPE('l) D)"
proof (rule simr_step[where R = "(=)"])
  show "wcd TYPE('l) D \<le> SPECT (emb (\<lambda>r. r = int (2 * D)) (lift_acost (cost ''mul'' 1)))"
    unfolding wcd_def wint_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using assms(1,2) by (auto simp: lift_acost_cost one_enat_def intro!: emb_leI)
  show "cost ''mul'' 1 \<le> 1 *m K" using assms(3) by simp
qed

lemma cube_fit:
  assumes fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
  shows "B + 8 < max_snat LENGTH('l)" "\<And>x y. x \<le> B \<Longrightarrow> y \<le> B \<Longrightarrow> x * y < max_snat LENGTH('l)"
    "2 * B + 4 < max_snat LENGTH('l)"
proof -
  have b1: "1 \<le> B + 8" by simp
  have "(B + 8) * 1 * 1 \<le> (B + 8) * (B + 8) * (B + 8)" by (intro mult_le_mono b1 order_refl)
  then have "B + 8 \<le> (B + 8) * (B + 8) * (B + 8)" by simp
  then show B8: "B + 8 < max_snat LENGTH('l)" using fit by (rule le_less_trans)
  show "x * y < max_snat LENGTH('l)" if "x \<le> B" "y \<le> B" for x y
  proof -
    have "x * y \<le> (B + 8) * (B + 8)" using that by (intro mult_le_mono) simp_all
    also have "(B + 8) * (B + 8) * 1 \<le> (B + 8) * (B + 8) * (B + 8)" by (intro mult_le_mono order_refl b1)
    then have "(B + 8) * (B + 8) \<le> (B + 8) * (B + 8) * (B + 8)" by simp
    finally show ?thesis using fit by (rule le_less_trans)
  qed
  have "8 * 8 \<le> (B + 8) * (B + 8)" by (intro mult_le_mono) simp_all
  then have "(B + 8) * 2 \<le> (B + 8) * ((B + 8) * (B + 8))" by (intro mult_le_mono2) simp
  then show "2 * B + 4 < max_snat LENGTH('l)" using fit by (simp add: mult.assoc)
qed

lemma shape_cube_fit:
  assumes f: "(B + 8) * (B + 8) * (B + 8) < M"
  shows "6 * B + 5 < (M :: nat)" "512 < M"
proof -
  have e: "6 * B + 5 \<le> (B + 8) * 8 * 8" by simp
  also have "\<dots> \<le> (B + 8) * (B + 8) * (B + 8)"
    by (intro mult_le_mono) simp_all
  finally show "6 * B + 5 < M" using f by linarith
  have "8 * 8 * (8::nat) \<le> (B + 8) * (B + 8) * (B + 8)"
    by (intro mult_le_mono) simp_all
  then show "512 < M" using f by linarith
qed

end
