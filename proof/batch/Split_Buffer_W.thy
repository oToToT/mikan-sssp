section \<open>Splitting a buffer without sharing mutable storage\<close>
theory Split_Buffer_W
  imports Batch_Arrays_W
begin

type_synonym wsplit_state = "wstored option list \<times> wcut option list \<times> wcut option list"
abbreviation "wsplit_state_assn TY \<equiv> eoarray_assn (wstored_assn TY) \<times>\<^sub>a
  eoarray_assn (wcut_assn TY) \<times>\<^sub>a eoarray_assn (wcut_assn TY)"

definition wsplit_one :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wsplit_state \<Rightarrow> (wsplit_state,ecost) nrest" where
  "wsplit_one TY i st = (case st of (zs,xs,ys) \<Rightarrow> doN {
    ((out,pts,v,u),zs) \<leftarrow> mop_oarray_extract zs i;
    copy \<leftarrow> wcopy_points TY pts;
    xs \<leftarrow> mop_oarray_upd xs i (out,pts,v);
    ys \<leftarrow> mop_oarray_upd ys i (out,copy,u);
    RETURN (zs,xs,ys) })"

definition wsplit_buffer :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut_buffer \<Rightarrow>
   (wone_buffer \<times> wone_buffer,ecost) nrest" where
  "wsplit_buffer TY n buf = (case buf of (k,zs) \<Rightarrow> doN {
    xs \<leftarrow> mop_oarray_new n;
    ys \<leftarrow> mop_oarray_new n;
    (zs,xs,ys) \<leftarrow> wfor TY 0 k (wsplit_one TY) (zs,xs,ys);
    mop_oarray_free zs;
    RETURN ((k,xs),(k,ys)) })"

sepref_register "wsplit_one TYPE('l::len2)" "wsplit_buffer TYPE('l::len2)"

sepref_def wsplit_one_impl is "uncurry (PR_CONST (wsplit_one TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wsplit_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsplit_state_assn TYPE('l)"
  unfolding PR_CONST_def wsplit_one_def by sepref_solver

sepref_def wsplit_buffer_impl is "uncurry (PR_CONST (wsplit_buffer TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wcut_buffer_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a
    wone_buffer_assn TYPE('l) \<times>\<^sub>a wone_buffer_assn TYPE('l)"
  unfolding PR_CONST_def wsplit_buffer_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "split_prefix n ts i \<equiv>
   (unread i ts @ replicate (n-length ts) None, written n (map (peel_of False) (take i ts)),
       written n (map (peel_of True) (take i ts)))"

abbreviation "point_count (t::wstored) \<equiv> length (fst (snd t))"

lemmas trim_build = acost_le_trans_nat[OF finish_walk_ops(1) build_parts(3)]
lemmas emit_build = acost_le_trans_nat[OF trim_parts(3) trim_build]

lemma split_one_bound:
  assumes i: "i < length ts" and space: "length ts \<le> n"
    and fit: "point_count (ts!i) + point_count (ts!i) + 1 < max_snat LENGTH('l::len2)"
  shows "wsplit_one TYPE('l) i (split_prefix n ts i) \<le> SPECT
    (emb (\<lambda>r. r = split_prefix n ts (Suc i)) (lift_acost ((point_count (ts!i)+5) *m Kbuild_division)))"
proof -
  obtain out pts v u where at: "ts!i = (out,pts,v,u)" by (cases "ts!i")
  have len: "length (map (peel_of mid) (take i ts)) = i" for mid using i by simp
  have room: "length (map (peel_of mid) (take i ts)) < n" for mid unfolding len using i space by simp
  note put = spec_weaken[OF write_one[OF room, unfolded len] costmult_mono_right[OF emit_build]]
  note read = spec_weaken[OF read_padded[OF i, unfolded at] costmult_mono_right[OF trim_build]]
  note copy = spec_weaken[OF copy_points_bound[OF fit[unfolded at fst_conv snd_conv]] costmult_mono_right[OF build_parts(1)]]
  show ?thesis unfolding wsplit_one_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF read], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF copy], hypsubst)
     apply (rule spec_bindK[OF put], hypsubst)
     apply (rule spec_bindK[OF put], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp add: take_Suc_conv_app_nth[OF i] at peel_of_def)
    by (simp add: at)
qed

abbreviation "point_sum ts \<equiv> sum_list (map (\<lambda>z. point_count z) ts)"
abbreviation "split_charge n ts \<equiv> 2*n+6*length ts+point_sum ts+3"

lemma split_buffer_bound:
  assumes size: "length ts \<le> n" and room: "n < max_snat LENGTH('l::len2)"
    and fit: "\<And>t. t \<in> set ts \<Longrightarrow> point_count t + point_count t + 1 < max_snat LENGTH('l)"
  shows "wsplit_buffer TYPE('l) n (cut_buffer n ts) \<le> SPECT
     (emb (\<lambda>y. y = (cut_buffer n (map (peel_of False) ts),cut_buffer n (map (peel_of True) ts)))
       (lift_acost (split_charge n ts *m Kbuild_division)))"
proof -
  let ?k = "length ts"
  let ?I = "\<lambda>i s. s = split_prefix n ts i"
  let ?rate = "\<lambda>i. point_count (ts!i) + 5"
  have cap: "?k < max_snat LENGTH('l)" using room size by simp
  have loop: "wfor TYPE('l) 0 ?k (wsplit_one TYPE('l))
      (map Some ts @ replicate (n-?k) None,replicate n None,replicate n None)
      \<le> SPECT (emb (?I ?k) (lift_acost ((sum_list (map (\<lambda>i. ?rate i+1) [0..<?k]) + 1) *m Kbuild_division)))"
  proof (rule wfor_nrule[OF zero_le cap, where I="?I" and C="\<lambda>i. ?rate i *m Kbuild_division"])
    show "?I 0 (map Some ts @ replicate (n-?k) None,replicate n None,replicate n None)"
      by (simp add: written_def unread_def)
    show "wfR2 (?rate i *m Kbuild_division)" for i by (rule wfR2_costmult[OF wfR2_Kbuild_division])
    show "?rate i *m Kbuild_division + for_it_cost \<le> (?rate i+1) *m Kbuild_division" for i
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl], subst costmult_one)
         (rule acost_le_trans_nat[OF walk_parts(13) build_parts(2)])
    show "for_exit_cost \<le> Kbuild_division" by (rule acost_le_trans_nat[OF walk_parts(14) build_parts(2)])
  next
    fix i s assume "0 \<le> i" and i: "i < ?k" and s: "?I i s"
    show "wsplit_one TYPE('l) i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (?rate i *m Kbuild_division)))"
      unfolding s by (rule split_one_bound[OF i size fit[OF nth_mem[OF i]]])
  qed
  have alloc: "mop_oarray_new n \<le> SPECT
     (emb (\<lambda>ys. ys = replicate n (None::wcut option)) (lift_acost ((n+1) *m Kbuild_division)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF acost_le_trans_nat[OF trim_parts(2) trim_build]]])
  have free: "set (unread ?k ts @ replicate (n-?k) None) \<subseteq> {None}"
    by (simp add: unread_def set_replicate_conv_if)
  have sum: "sum_list (map (\<lambda>i. ?rate i+1) [0..<?k]) = point_sum ts + 6*?k"
  proof -
    have eq: "map (\<lambda>i. ?rate i+1) [0..<?k] = map (\<lambda>t. point_count t+5+1) ts"
      by (subst map_map[symmetric, where g="(!) ts" and f="\<lambda>t. point_count t+5+1", unfolded comp_def]) (simp only: map_nth)
    show ?thesis unfolding eq by (induction ts) (simp_all add: add_ac)
  qed
  show ?thesis unfolding wsplit_buffer_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF alloc], hypsubst)+
     apply (rule spec_bindK[OF loop], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0])
     apply (simp add: written_def)
    by (simp only: sum; linarith)
qed

lemmas wsplit_buffer_llvm =
  llvm_costed_refinement[OF wsplit_buffer_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] split_buffer_bound]

end
