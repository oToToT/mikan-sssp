section \<open>Releasing records and bounding the costs of array operations\<close>
theory Array_Costs
  imports Search_W Reader_W
begin

text \<open>The previous answer's record array is dropped at the start of an attempt; \<open>wforget\<close>
  takes it as a consumed argument, so Sepref frees it.\<close>

definition wforget :: "(nat \<times> nat) list \<Rightarrow> (unit, ecost) nrest" where
  "wforget x = SPECT (emb (\<lambda>r. r = ()) 0)"

lemma wforget_hfref: "(dfree_impl, wforget) \<in> (bkt_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
proof -
  have F: "llvm_htriple (bkt_assn TYPE('l) xs si) (dfree_impl si) (\<lambda>_. \<box>)" for xs si
    by (rule MK_FREED[OF dyn_free[OF is_init_snat2]])
  have T: "llvm_htriple ($0 ** hn_ctxt (bkt_assn TYPE('l)) xs si) (dfree_impl si)
      (\<lambda>r. (EXS x. \<up>(x = ()) ** unit_assn x r) ** hn_invalid (bkt_assn TYPE('l)) xs si)" for xs si
  proof (rule htriple_pure_preI)
    assume "pure_part ($0 ** hn_ctxt (bkt_assn TYPE('l)) xs si)"
    then have pb: "pure_part (bkt_assn TYPE('l) xs si)" unfolding hn_ctxt_def using pure_part_split_conj by blast
    show ?thesis
      apply (rule htriple_ent_pre[OF _ htriple_ent_post[OF _ F[of xs si]]])
      subgoal unfolding hn_ctxt_def dollar_zero by (simp add: sep_algebra_simps)
      subgoal for r using pb unfolding invalid_assn_def hn_ctxt_def
        by (auto simp: entails_def sep_algebra_simps pure_def)
      done
  qed
  show ?thesis
    apply (rule hfrefI)
    apply (simp only: keep_drop_sels wforget_def)
    by (rule hnr_of_htriple[OF T, unfolded hn_ctxt_def])
qed

lemmas [sepref_fr_rules] = wforget_hfref
sepref_register wforget

lemma wforget_ret: "wforget x = RETURNT ()"
  unfolding wforget_def RETURNT_def by (auto simp: emb'_def fun_eq_iff)

type_synonym 'l wvs = "'l word ptr \<times> 'l word \<times> 'l word"

abbreviation vs_assn :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> 'l wvs \<Rightarrow> assn" where
  "vs_assn T \<equiv> dyn_assn (snat_assn' T)"

lemma consume_emb: "consume (SPECT (emb P c)) t = SPECT (emb P (t + c))"
  unfolding consume_def by (auto simp: emb'_def fun_eq_iff)

lemma mop_dlen_bind: "bindT (mop_dlen xs) g = g (length xs)"
  unfolding mop_dlen_def lift_acost_zero
  by (simp add: emb'_def RETURNT_def[symmetric] flip: SPECT_single_emb')

method kh_le = ((rule acost_le_refl | rule acost_le_add_right_trans[OF acost_le_refl] | rule acost_le_add_left_trans)+)

subsection \<open>Loops priced per index\<close>

lemma costmult_one: "1 *m (K :: ('x, nat) acost) = K" by (cases K) (simp add: costmult_def)

lemma lift_acost_ge0: "0 \<le> lift_acost (C :: ('x, nat) acost)"
  by (cases C) (simp add: lift_acost_def less_eq_acost_def zero_acost_def)

lemma sum_list_costmult: "sum_list (map (\<lambda>i. n i *m (K :: ('x, nat) acost)) xs) = sum_list (map n xs) *m K"
  by (induction xs) (simp_all add: costmult_add_left)

lemma sum_list_acost_mono:
  "(\<And>i. i \<in> set xs \<Longrightarrow> (f i :: ('x, nat) acost) \<le> g i) \<Longrightarrow> sum_list (map f xs) \<le> sum_list (map g xs)"
  by (induction xs) (auto intro: acost_add_mono_nat acost_le_refl)

lemma wfor_nrule:
  fixes C :: "nat \<Rightarrow> (char list, nat) acost"
  assumes ab: "a \<le> b" "b < max_snat LENGTH('l::len2)" and I0: "I a s\<^sub>0" and wfC: "\<And>i. wfR2 (C i)"
    and step: "\<And>i s. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> I i s \<Longrightarrow> body i s \<le> SPECT (emb (I (Suc i)) (lift_acost (C i)))"
    and C: "\<And>i. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> C i + for_it_cost \<le> n i *m K" and E: "for_exit_cost \<le> K"
  shows "wfor TYPE('l) a b body s\<^sub>0 \<le> SPECT (emb (I b) (lift_acost ((sum_list (map n [a..<b]) + 1) *m K)))"
proof -
  have "sum_list (map (\<lambda>i. C i + for_it_cost) [a..<b]) + for_exit_cost \<le> sum_list (map (\<lambda>i. n i *m K) [a..<b]) + K"
    by (intro acost_add_mono_nat sum_list_acost_mono E) (use C in auto)
  also have "\<dots> = (sum_list (map n [a..<b]) + 1) *m K" by (simp only: sum_list_costmult costmult_add_left costmult_one)
  finally have c: "sum_list (map (\<lambda>i. C i + for_it_cost) [a..<b]) + for_exit_cost \<le> (sum_list (map n [a..<b]) + 1) *m K" .
  show ?thesis by (rule spec_weaken[OF wfor_rule[OF ab I0 wfC step] c])
qed

subsection \<open>Costs in units of one vector\<close>

text \<open>Each machine block below is bounded by a number of copies of one cost vector \<open>K\<close>;
  binds add the numbers.\<close>

lemma spec_bindK:
  fixes K :: "(char list, nat) acost"
  assumes "m \<le> SPECT (emb P (lift_acost (a *m K)))" "\<And>x. P x \<Longrightarrow> f x \<le> SPECT (emb Q (lift_acost (b *m K)))"
  shows "bindT m f \<le> SPECT (emb Q (lift_acost ((a + b) *m K)))"
  using spec_bind[OF assms] by (simp add: costmult_add_left)

lemma spec_retK: "P x \<Longrightarrow> RETURNT x \<le> SPECT (emb P (lift_acost (n *m (K :: (char list, nat) acost))))"
  by (auto simp: RETURNT_def le_fun_def emb'_def lift_acost_ge0)

lemma spec_assertK: "\<phi> \<Longrightarrow> m \<le> S \<Longrightarrow> bindT (ASSERT \<phi>) (\<lambda>_. m) \<le> S"
  by simp

lemma spec_moreK:
  "m \<le> SPECT (emb P (lift_acost (a *m (K :: (char list, nat) acost)))) \<Longrightarrow> a \<le> b \<Longrightarrow> m \<le> SPECT (emb P (lift_acost (b *m K)))"
  by (rule spec_weaken[OF _ costmult_mono_left])

lemma spec_postK: "m \<le> SPECT (emb P T) \<Longrightarrow> (\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> m \<le> SPECT (emb Q T)"
  by (erule order_trans) (auto simp: le_fun_def emb'_def)

lemma spec_oneK:
  "m \<le> SPECT (emb P (lift_acost C)) \<Longrightarrow> C \<le> (K :: (char list, nat) acost) \<Longrightarrow> m \<le> SPECT (emb P (lift_acost (1 *m K)))"
  by (rule spec_weaken) simp_all

lemma specc2_spec: "SPECc2 n f a b \<le> SPECT (emb (\<lambda>r. r = f a b) (lift_acost (cost n 1)))"
  unfolding SPECc2_def by (auto simp: le_fun_def emb'_def lift_acost_cost one_enat_def)

lemma specc2_K: "cost n 1 \<le> K \<Longrightarrow> SPECc2 n f a b \<le> SPECT (emb (\<lambda>r. r = f a b) (lift_acost (1 *m K)))"
  apply (rule spec_weaken[OF specc2_spec])
  by (simp add: costmult_one)

lemma wforget_K: "wforget x \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding wforget_def by (simp add: lift_acost_zero)

lemma narray_new_K:
  assumes "cost'_narray_new 1 \<le> (K :: (char list, nat) acost)"
  shows "cost'_narray_new n \<le> (n + 1) *m K"
proof -
  obtain f where K: "K = acostC f" by (cases K)
  have "cost'_narray_new n \<le> (n + 1) *m cost'_narray_new 1"
    by (auto simp: less_eq_acost_def cost_def costmult_def plus_acost_alt zero_acost_def)
  also have "\<dots> \<le> (n + 1) *m K" by (rule costmult_mono_right[OF assms])
  finally show ?thesis .
qed

lemma nth_K: "i < length xs \<Longrightarrow> mop_array_nth_cost \<le> K \<Longrightarrow>
    mop_array_nth xs i \<le> SPECT (emb (\<lambda>r. r = xs ! i) (lift_acost (1 *m K)))"
  unfolding mop_array_nth_def mop_list_get_def
  by (rule spec_oneK[where C = mop_array_nth_cost])
    (rule gwp_specifies_I, refine_vcg \<open>-\<close>, (rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?,
      sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)+)

lemma upd_K: "i < length xs \<Longrightarrow> xs ! i = None \<Longrightarrow> mop_array_upd_cost \<le> K \<Longrightarrow>
    mop_oarray_upd xs i x \<le> SPECT (emb (\<lambda>r. r = xs[i := Some x]) (lift_acost (1 *m K)))"
  unfolding mop_oarray_upd_def mop_eo_set_def
  by (rule spec_oneK[where C = mop_array_upd_cost])
    (rule gwp_specifies_I, refine_vcg \<open>-\<close>, ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?,
      sc_solve, (simp add: sym_cost_simps lift_acost_zero)?) | (simp; fail))+)

lemma mif_K:
  assumes "sd \<Longrightarrow> a \<le> SPECT (emb Q (lift_acost (n *m K)))" "\<not> sd \<Longrightarrow> b \<le> SPECT (emb Q (lift_acost (n *m K)))"
    and "cost ''if'' 1 \<le> K"
  shows "MIf sd a b \<le> SPECT (emb Q (lift_acost ((n + 1) *m K)))"
proof -
  have S: "(if sd then a else b) \<le> SPECT (emb Q (lift_acost (n *m K)))" using assms(1,2) by (cases sd) simp_all
  have M: "MIf sd a b \<le> SPECT (emb Q (lift_acost (cost ''if'' 1 + n *m K)))"
    unfolding MIf_def lift_acost_propagate lift_acost_cost consume_emb[symmetric] one_enat_def
    by (rule consume_mono_ecost[OF order_refl S])
  have "cost ''if'' 1 + n *m K \<le> 1 *m K + n *m K"
    by (rule acost_add_mono_nat) (simp only: costmult_one, rule assms(3), rule acost_le_refl)
  also have "\<dots> = (1 + n) *m K" by (rule costmult_add_left[symmetric])
  also have "\<dots> = (n + 1) *m K" by (simp only: add.commute)
  finally show ?thesis by (rule spec_weaken[OF M])
qed

definition Kflat_copy :: "(char list, nat) acost" where
  "Kflat_copy = (mop_array_nth_cost + mop_array_upd_cost + for_it_cost) + (cost'_narray_new 1 + for_exit_cost)"

lemma wfR2_Kflat_copy: "wfR2 Kflat_copy"
  unfolding Kflat_copy_def for_it_cost_def for_exit_cost_def by simp

lemma Kflat_copy_loop:
  "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy"
  unfolding costmult_one Kflat_copy_def by (rule acost_le_add_right_trans[OF acost_le_refl])

lemma Kflat_copy_alloc:
  "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m Kflat_copy"
proof -
  have D: "for_exit_cost \<le> (n + 1) *m for_exit_cost"
    using costmult_mono_left[of 1 "n+1" for_exit_cost] by (simp add: costmult_one)
  have "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m cost'_narray_new 1 + (n + 1) *m for_exit_cost"
    by (rule acost_add_mono_nat[OF narray_new_K[OF acost_le_refl] D])
  also have "\<dots> = (n + 1) *m (cost'_narray_new 1 + for_exit_cost)"
    by (rule costmult_add_distrib[symmetric])
  also have "\<dots> \<le> (n + 1) *m Kflat_copy"
    unfolding Kflat_copy_def by (rule costmult_mono_right[OF acost_le_add_left])
  finally show ?thesis .
qed

end
