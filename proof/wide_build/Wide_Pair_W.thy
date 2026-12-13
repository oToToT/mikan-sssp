section \<open>Two sorted layers from one sequence of removals\<close>
theory Wide_Pair_W
  imports Batch_Dispatch
begin

type_synonym wpaired_layout = "wide_slots \<times> wide_slots \<times> nat list option list"
abbreviation "wpaired_layout_assn TY \<equiv> wide_slots_assn TY \<times>\<^sub>a wide_slots_assn TY \<times>\<^sub>a bk_assn TY"

definition wpaired_arrays :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow>
    wcut_buffer \<Rightarrow> wcut_buffer \<Rightarrow> nat list option list \<Rightarrow> (wpaired_layout,ecost) nrest" where
  "wpaired_arrays TY d n Ps np ua left right bk = doN {
    (ls,li) \<leftarrow> wsplit_buffer TY n left;
    (rs,ri) \<leftarrow> wsplit_buffer TY n right;
    (a,bk) \<leftarrow> wmake_arrays TY d Ps np ua ls rs bk;
    (b,bk) \<leftarrow> wmake_arrays TY d Ps np ua li ri bk;
    RETURN (a,b,bk) }"

sepref_register "wpaired_arrays TYPE('l::len2)"

sepref_def wpaired_arrays_impl is "uncurry7 (PR_CONST (wpaired_arrays TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wcut_buffer_assn TYPE('l))\<^sup>d *\<^sub>a (wcut_buffer_assn TYPE('l))\<^sup>d
    *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpaired_layout_assn TYPE('l)"
  unfolding PR_CONST_def wpaired_arrays_def by sepref_solver

context nested_word_ram
begin

abbreviation "wide_capacity X \<equiv> 4*G.vol X"

lemma paired_price:
  assumes X: "X \<subseteq> V" and hist: "stored_history X cs ts U" and size: "length ts \<le> wide_capacity X"
  shows "split_charge (wide_capacity X) (cuts_in True ts) + (split_charge (wide_capacity X) (cuts_in False ts) +
     (wide_list_limit X (wide_capacity X) + (wide_list_limit X (wide_capacity X) + 0))) \<le> 468*G.vol X+66"
  using stored_points[OF hist X] cuts_count[of ts] cuts_points[of ts] size by linarith

lemma paired_bound:
  assumes X: "X \<subseteq> V" and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and hist: "stored_history X cs ts U" and size: "length ts \<le> wide_capacity X"
    and mask: "wide_mask U ua" and init: "emptied N bk"
  shows "wpaired_arrays TYPE('l) d (wide_capacity X) Ps (length Ps) ua
      (cut_buffer (wide_capacity X) (cuts_in True ts)) (cut_buffer (wide_capacity X) (cuts_in False ts))
      (map Some bk) \<le> SPECT (emb (\<lambda>r. r = (packed_batch False ts U,packed_batch True ts U,map Some bk))
       (lift_acost ((468*G.vol X+66) *m Kbuild_division)))"
proof -
  have fits: "point_count t + point_count t + 1 < max_snat LENGTH('l)" if "t \<in> set (cuts_in sd ts)" for sd t
  proof -
    have mem: "point_count t \<in> set (map (\<lambda>z. point_count z) ts)" using that by auto
    have lt: "point_count t \<le> point_sum ts" by (rule member_le_sum_list[OF mem]) simp
    show ?thesis using lt stored_points[OF hist X] wide_space(3)[OF X] by arith
  qed
  have enough: "length (cuts_in sd ts) \<le> wide_capacity X" for sd by (rule order_trans[OF length_filter_le size])
  note one = split_buffer_bound[OF enough[of True] wide_space(4)[OF X], OF fits]
  note two = split_buffer_bound[OF enough[of False] wide_space(4)[OF X], OF fits]
  note tables = make_arrays_bound[OF X ps hist size mask init wide_space(1,2)[OF X]]
  show ?thesis unfolding wpaired_arrays_def
    apply (rule spec_moreK[OF _ paired_price[OF X hist size]])
    apply (rule spec_bindK[OF one], assumption)
    apply (hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF two], assumption, hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF spec_weaken[OF tables[where mid=False] costmult_mono_right[OF build_parts(1)]]],
        hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF spec_weaken[OF tables[where mid=True] costmult_mono_right[OF build_parts(1)]]],
        hypsubst, simp only: prod.case)
    by (rule spec_retK) simp
qed

end
end
