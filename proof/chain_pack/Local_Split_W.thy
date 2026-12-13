section \<open>Moving mixed local cuts to their final positions\<close>
theory Local_Split_W
  imports "Mikan_Local_Arrays.Deep_Scatter_W"
begin
hide_const (open) Correctness.cost

definition wadd_record :: "'l::len2 itself \<Rightarrow> wcut \<Rightarrow> wone_buffer \<Rightarrow> (wone_buffer,ecost) nrest" where
  "wadd_record TY z buf = (case buf of (k,a) \<Rightarrow> doN {
     ASSERT (k + 1 < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''add'' (+) k 1;
     a \<leftarrow> mop_oarray_upd a k z;
     RETURN (n,a) })"

sepref_register "wadd_record TYPE('l::len2)"

sepref_def wadd_record_impl is "uncurry (PR_CONST (wadd_record TYPE('l::len2)))"
  :: "(wcut_assn TYPE('l))\<^sup>d *\<^sub>a (wone_buffer_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wone_buffer_assn TYPE('l)"
  unfolding PR_CONST_def wadd_record_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wadd_record_spec:
  assumes free: "length zs < n" and fit: "n < max_snat LENGTH('l::len2)"
  shows "wadd_record TYPE('l) z (cut_buffer n zs) \<le> SPECT
    (emb (\<lambda>buf. buf = cut_buffer n (zs@[z])) (lift_acost ((1+(1+0)) *m Kshape0)))"
proof -
  let ?buf = "map Some zs @ replicate (n-length zs) None"
  have dst: "length zs < length ?buf" "?buf ! length zs = None" using free by (simp_all add: nth_append)
  have space: "length zs+1 < max_snat LENGTH('l)" using fit free by arith
  have eq: "?buf[length zs := Some z] = map Some (zs@[z]) @ replicate (n-length (zs@[z])) None"
  proof -
    have d: "n - length zs = Suc (n - Suc (length zs))" using free by simp
    show ?thesis unfolding d replicate_Suc
      using list_update_length[of "map Some zs" None "replicate (n-Suc (length zs)) None" "Some z"]
      by simp
  qed
  show ?thesis unfolding wadd_record_def prod.case
    apply (rule spec_assertK[OF space])
    apply (rule spec_bindK[OF specc2_K[OF Kshape0_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF dst Kshape0_parts(7)]], hypsubst)
    by (rule spec_retK) (simp only: eq; simp)
qed

type_synonym record_split = "wcut option list \<times> wone_buffer \<times> wone_buffer"
abbreviation "record_split_assn TY \<equiv> eoarray_assn (wcut_assn TY) \<times>\<^sub>a
  wone_buffer_assn TY \<times>\<^sub>a wone_buffer_assn TY"

definition wside_one :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> record_split \<Rightarrow> (record_split,ecost) nrest" where
  "wside_one TY i st = (case st of (cs,ls,rs) \<Rightarrow> doN {
    ((b,ps,v),cs) \<leftarrow> mop_oarray_extract cs i;
    MIf b (doN { ls \<leftarrow> wadd_record TY (b,ps,v) ls; RETURN (cs,ls,rs) })
          (doN { rs \<leftarrow> wadd_record TY (b,ps,v) rs; RETURN (cs,ls,rs) }) })"

definition wsplit_local :: "'l::len2 itself \<Rightarrow> wone_buffer \<Rightarrow>
    (wone_buffer \<times> wone_buffer,ecost) nrest" where
  "wsplit_local TY buf = (case buf of (k,cs) \<Rightarrow> doN {
    xs \<leftarrow> mop_oarray_new k;
    ys \<leftarrow> mop_oarray_new k;
    (cs,ls,rs) \<leftarrow> wfor TY 0 k (wside_one TY) (cs,(0,xs),(0,ys));
    mop_oarray_free cs;
    RETURN (ls,rs) })"

sepref_register "wside_one TYPE('l::len2)" "wsplit_local TYPE('l::len2)"

sepref_def wside_one_impl is "uncurry (PR_CONST (wside_one TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (record_split_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a record_split_assn TYPE('l)"
  unfolding PR_CONST_def wside_one_def by sepref_solver

sepref_def wsplit_local_impl is "PR_CONST (wsplit_local TYPE('l::len2))"
  :: "(wone_buffer_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wone_buffer_assn TYPE('l) \<times>\<^sub>a wone_buffer_assn TYPE('l)"
  unfolding PR_CONST_def wsplit_local_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition shape_tail where
  "shape_tail i xs = replicate i None @ drop i (map Some xs)"

lemma read_shape:
  assumes i: "i < length xs"
  shows "mop_oarray_extract (shape_tail i xs @ tail) i \<le> SPECT
    (emb (\<lambda>r. r = (xs!i,shape_tail (Suc i) xs @ tail)) (lift_acost (1 *m Kshape0)))"
proof -
  have j: "i < length (map Some xs)" using i by simp
  have at: "i < length (shape_tail i xs)" "shape_tail i xs ! i \<noteq> None" "the (shape_tail i xs ! i) = xs!i"
    using rnone_step[OF j] j i unfolding shape_tail_def by simp_all
  have fields: "i < length (shape_tail i xs @ tail)" "(shape_tail i xs @ tail) ! i \<noteq> None"
      "the ((shape_tail i xs @ tail) ! i) = xs!i" using at by (simp_all add: nth_append)
  have eq: "(shape_tail i xs @ tail)[i:=None] = shape_tail (Suc i) xs @ tail"
    by (simp only: list_update_append at(1) if_True, unfold shape_tail_def, simp only: rnone_step(3)[OF j])
  have read: "mop_array_nth_cost \<le> Kshape0" by (rule Kshape0_parts(5))
  show ?thesis by (rule extract_K[OF fields(1,2) read, unfolded fields(3) eq])
qed

abbreviation "side_filter b ts \<equiv> filter (\<lambda>t. fst t=b) ts"

abbreviation "local_prefix tail ts i \<equiv> (shape_tail i ts @ tail,
    cut_buffer (length ts) (side_filter True (take i ts)),
    cut_buffer (length ts) (side_filter False (take i ts)))"

lemma side_one_bound:
  assumes i: "i < length ts" and cap: "length ts < max_snat LENGTH('l::len2)"
  shows "wside_one TYPE('l) i (local_prefix tail ts i)
     \<le> SPECT (emb (\<lambda>r. r = local_prefix tail ts (Suc i)) (lift_acost (4 *m Kshape0)))"
proof -
  obtain b ps v where at: "ts!i = (b,ps,v)" by (cases "ts!i")
  have len: "length (side_filter dir (take i ts)) < length ts" for dir
    using length_filter_le[of "\<lambda>t. fst t=dir" "take i ts"] i by simp
  note put = wadd_record_spec[OF len cap]
  show ?thesis unfolding wside_one_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF read_shape[OF i, unfolded at]], hypsubst, simp only: prod.case)
     apply (rule mif_K[OF _ _ Kshape0_parts(13)])
      apply (rule spec_bindK[OF put], hypsubst)
      apply (rule spec_retK[where n=0])
      apply (simp add: take_Suc_conv_app_nth[OF i] at)
     apply (rule spec_bindK[OF put], hypsubst)
     apply (rule spec_retK)
     apply (simp add: take_Suc_conv_app_nth[OF i] at)
    by simp
qed

lemma shape_it: "for_it_cost \<le> Kshape0"
  by (rule acost_le_trans_nat[OF _ Kshape0_parts(16)]) kh_le

lemma shape_loop: "(n *m Kshape0) + for_it_cost \<le> (n+1) *m Kshape0"
  by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl], subst costmult_one)
     (rule shape_it)

lemma split_local_bound:
  assumes cap: "length ts < max_snat LENGTH('l::len2)"
  shows "wsplit_local TYPE('l) (cut_buffer n ts)
    \<le> SPECT (emb (\<lambda>r. r = (cut_buffer (length ts) (side_filter True ts),
       cut_buffer (length ts) (side_filter False ts))) (lift_acost ((7*length ts+3) *m Kshape0)))"
proof -
  let ?k = "length ts" and ?tail = "replicate (n-length ts) None"
  let ?I = "\<lambda>i s. s = local_prefix ?tail ts i"
  have loop: "wfor TYPE('l) 0 ?k (wside_one TYPE('l))
      (map Some ts @ ?tail,(0,replicate ?k None),(0,replicate ?k None))
      \<le> SPECT (emb (?I ?k) (lift_acost ((sum_list (map (\<lambda>_. 4+1) [0..<?k]) + 1) *m Kshape0)))"
    apply (rule wfor_nrule[OF zero_le cap, where I="?I" and C="\<lambda>_. 4 *m Kshape0"])
        apply (simp add: shape_tail_def)
       apply (rule wfR2_costmult[OF wfR2_Kshape0])
      apply (hypsubst, rule side_one_bound[OF _ cap], assumption)
     apply (rule shape_loop)
    by (rule Kshape0_parts(2))
  have alloc: "mop_oarray_new ?k \<le> SPECT
     (emb (\<lambda>ys. ys = replicate ?k (None::wcut option)) (lift_acost ((?k+1) *m Kshape0)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kshape0_parts(10)]])
  have free: "set (shape_tail ?k ts @ ?tail) \<subseteq> {None}"
    by (simp add: shape_tail_def set_replicate_conv_if)
  show ?thesis unfolding wsplit_local_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF alloc], hypsubst)+
     apply (rule spec_bindK[OF loop], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0])
     apply simp
    by (simp add: sum_list_triv; arith)
qed

lemmas wsplit_local_llvm = wsplit_local_impl.refine

end
