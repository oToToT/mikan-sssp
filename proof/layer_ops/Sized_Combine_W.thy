section \<open>Keeping the exact size of the compacted table\<close>
theory Sized_Combine_W
  imports "Mikan_Transfer_LLVM.Transfer_Cost"
begin

hide_const (open) Correctness.cost

subsection \<open>Combining with the retained child-table length\<close>

text \<open>The owned child table is returned for later reclamation. The
  empty-region path preserves the original table and its size. Otherwise,
  the retained count computed by the compaction pass accompanies the
  compacted table. No size is recovered from the pointer representation.\<close>

type_synonym wb_sized_combined = "nat \<times> wex_combined"
abbreviation "wb_sized_combined_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wex_combined_assn TY"

abbreviation "wb_kept_children vs ks \<equiv> if vs = ([]::nat list) then ks else tval (tkids ks)"

definition wb_combine_sized :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> (wb_sized_combined, ecost) nrest" where
  "wb_combine_sized TY gr vs n nchildren b cs mb ix = doN {
     emp \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
     MIf emp
       (doN { l \<leftarrow> wmsetup_labels TY 0; RETURN (nchildren,cs,mb,ix,True,l) })
       (doN {
          ix \<leftarrow> wix_region TY vs n ix;
          (nc,K,cs) \<leftarrow> wkids TY nchildren cs;
          (cs,mb,ok,l) \<leftarrow> wmmerge TY gr vs ix n nc K b cs mb;
          ix \<leftarrow> wix_reset TY vs n ix;
          RETURN (nc,cs,mb,ix,ok,l) }) }"

sepref_register "wb_combine_sized TYPE('l::len2)"

sepref_def wb_combine_sized_impl is "uncurry7 (PR_CONST (wb_combine_sized TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wb_sized_combined_assn TYPE('l)"
  unfolding PR_CONST_def wb_combine_sized_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

context signed_rows
begin

theorem wb_combine_sized_simr:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and kids: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
    and blank: "length mb = N" "\<forall>u<N. \<not> mb ! u" "length ix = N"
    and width: "N < max_snat LENGTH('l::len2)" "length to \<le> B" "2 * B + 1 < max_snat LENGTH('l)"
    and sized: "vs \<noteq> [] \<Longrightarrow> mag cst + 5 * N + 16 * ttime (rcombine vs ks b mb ix) + 4 \<le> B"
  shows "simr (\<lambda>r s. wex_combined_result (snd r) = s \<and>
      fst r = length (wb_kept_children vs ks) \<and> fst (snd r) = cp_children_of (wb_kept_children vs ks)) (3 *m Kex_combine)
    (rcombine vs ks b mb ix)
    (wb_combine_sized TYPE('l) (st,to,eid,cst) vs (length vs) (length ks) b (cp_children_of ks) mb ix)"
proof (rule simrI)
  let ?n = "length vs"
  let ?nc = "length ks"
  let ?empty = "vs = []"
  let ?r = "rcombine vs ks b mb ix"
  let ?C = Kex_combine
  let ?P = "\<lambda>x. wex_combined_result (snd x) = tval ?r \<and>
          fst x = length (wb_kept_children vs ks) \<and> fst (snd x) = cp_children_of (wb_kept_children vs ks)"
  let ?e = "doN { l \<leftarrow> wmsetup_labels TYPE('l) 0; RETURN (?nc,cp_children_of ks,mb,ix,True,l) }"
  let ?u = "doN {
          a \<leftarrow> wix_region TYPE('l) vs ?n ix;
          (nc,K,cs) \<leftarrow> wkids TYPE('l) ?nc (cp_children_of ks);
          (cs,mb1,ok,l) \<leftarrow> wmmerge TYPE('l) (st,to,eid,cst) vs a ?n nc K b cs mb;
          a \<leftarrow> wix_reset TYPE('l) vs ?n a;
          RETURN (nc,cs,mb1,a,ok,l) }"
  let ?cnt = "if ?empty then 1 else ttime ?r - 1"
  have E: "?e \<le> SPECT (emb ?P (lift_acost (?cnt *m ?C)))" if emp: ?empty
  proof -
    have A: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>x. x = []) (lift_acost (1 *m ?C)))"
      using spec_oneK[OF wmsetup_labels_spec[where n=0] Kex_combine_parts(6)] by simp
    have H: "?e \<le> SPECT (emb ?P (lift_acost ((1 + 0) *m ?C)))"
      apply (rule spec_bindK[OF A], hypsubst, rule spec_retK[where n=0])
      using emp by (simp add: wex_combined_result_def rcombine_flat mround_result_def)
    show ?thesis using H emp by simp
  qed
  have U: "?u \<le> SPECT (emb ?P (lift_acost (?cnt *m ?C)))" if ne: "\<not> ?empty"
  proof -
    let ?ks = "wkeepkids ks"
    let ?i1 = "potential_ops.region vs ix"
    let ?i2 = "fold (\<lambda>v a. a[v := 0]) vs ?i1"
    interpret M: merge_graph N st to eid cst vs ?i1 ?ks b E c
      by (rule rcombine_merge_graph[OF vs blank(3) kids])
    let ?mr = "M.rmerge mb"
    let ?t = "ttime (tix_region vs ix) + (ttime (tkids ks) + (ttime ?mr + (ttime (tix_reset vs ?i1) + 0)))"
    have wt: "M.mconst B" by (rule rcombine_merge_width[OF vs blank(3) kids ne sized[OF ne]])
    have N: "M.n = ?n" by (rule M.n_def)
    have M: "M.m = length ?ks" by (rule M.m_def)
    have K: "M.K = wkidcopies ?ks" by (rule M.K_sum)
    have f0: "?n < max_snat LENGTH('l)"
      by (rule le_less_trans[OF len_le_N[OF vs] width(1)])
    have f1: "?nc < max_snat LENGTH('l)"
    proof -
      have "?nc \<le> ttime ?r" using ne unfolding rcombine_def by simp
      then show ?thesis using sized[OF ne] width(3) by linarith
    qed
    have f2: "wkidcopies ks < max_snat LENGTH('l)"
      using wt width(3) unfolding M.mconst_def K wkidcopies_compact by linarith
    have i: "length ?i1 = N" using potential_ops.region_props[OF vs, of ix] blank(3) by auto
    have V: "\<forall>x\<in>set vs. x < length ix" "\<forall>x\<in>set vs. x < length ?i1"
      using vs(2) blank(3) i by auto
    have IX: "wix_region TYPE('l) vs ?n ix \<le>
      SPECT (emb (\<lambda>x. x = ?i1) (lift_acost (ttime (tix_region vs ix) *m ?C)))"
      using simr_mono[OF wix_region_sim[OF refl f0 V(1)] Kex_combine_parts(2)]
      unfolding simr_def by (simp only: tix_region_eq tick_simps)
    have FS: "wkids TYPE('l) ?nc (cp_children_of ks) \<le>
      SPECT (emb (\<lambda>x. x = (M.m,M.K,cp_children_of ?ks)) (lift_acost (ttime (tkids ks) *m ?C)))"
      using simr_mono[OF wkids_simr[OF refl f1 f2] Kex_combine_parts(3)]
      unfolding simr_def M K by (simp only: tkids_eq tick_simps)
    have MK: "wmmerge TYPE('l) (st,to,eid,cst) vs ?i1 ?n M.m M.K b (cp_children_of ?ks) mb \<le>
      SPECT (emb (\<lambda>x. fst x = cp_children_of ?ks \<and> fst (snd x) = snd (tval ?mr) \<and> wmo_result x = fst (tval ?mr))
        (lift_acost (ttime ?mr *m ?C)))"
      using simr_mono[OF M.wmmerge_simr[OF blank(1,2) width(1,2) wt width(3)] Kex_combine_parts(1)]
      unfolding simr_def N .
    have IX2: "wix_reset TYPE('l) vs ?n ?i1 \<le>
      SPECT (emb (\<lambda>x. x = ?i2) (lift_acost (ttime (tix_reset vs ?i1) *m ?C)))"
      using simr_mono[OF wix_reset_sim[OF refl f0 V(2)] Kex_combine_parts(2)]
      unfolding simr_def by (simp only: tix_reset_eq tick_simps)
    have O: "tval ?r = (fst (tval ?mr), snd (tval ?mr), ?i2)"
      using ne by (simp add: rcombine_def)
    have L: "?cnt = ?t"
      using ne by (simp add: rcombine_def tix_reset_eq tix_region_eq tkids_eq add_ac)
    have cont: "(case x of (cs,mb1,ok,l) \<Rightarrow> doN {
          a \<leftarrow> wix_reset TYPE('l) vs ?n ?i1;
          RETURN (M.m,cs,mb1,a,ok,l) }) \<le>
       SPECT (emb ?P (lift_acost ((ttime (tix_reset vs ?i1) + 0) *m ?C)))"
      if R: "fst x = cp_children_of ?ks \<and> fst (snd x) = snd (tval ?mr) \<and> wmo_result x = fst (tval ?mr)" for x
    proof -
      obtain cs a ok lab where X: "x = (cs,a,ok,lab)" by (cases x) auto
      show ?thesis unfolding X prod.case
        apply (rule spec_bindK[OF IX2], hypsubst)
        apply (rule spec_retK[where n=0])
        using ne R unfolding X O wex_combined_result_def wmo_result_def M
        by (simp add: tkids_eq)
    qed
    have "?u \<le> SPECT (emb ?P (lift_acost (?t *m ?C)))"
      apply (rule spec_bindK[OF IX], hypsubst)
      apply (rule spec_bindK[OF FS], hypsubst, simp only: prod.case)
      by (rule spec_bindK[OF MK cont])
    then show ?thesis unfolding L .
  qed
  have I: "MIf ?empty ?e ?u \<le> SPECT (emb ?P (lift_acost ((?cnt + 1) *m ?C)))"
    by (rule mif_K[OF E U Kex_combine_parts(5)])
  show "wb_combine_sized TYPE('l) (st,to,eid,cst) vs ?n ?nc b (cp_children_of ks) mb ix \<le>
      SPECT (emb ?P (lift_acost ((1 + (?cnt + 1)) *m ?C)))"
    unfolding wb_combine_sized_def
    apply (rule spec_bindK[OF specc2_K[OF Kex_combine_parts(4)]], hypsubst)
    using I by simp
  show "(1 + (?cnt + 1)) *m ?C \<le> ttime ?r *m (3 *m ?C)"
    unfolding costmult_assoc
  proof (rule costmult_mono_left)
    show "1 + (?cnt + 1) \<le> ttime ?r * 3"
    proof (cases ?empty)
      case True
      then show ?thesis by (simp add: rcombine_flat)
    next
      case False
      have T: "1 \<le> ttime ?r" using False by (simp add: rcombine_flat)
      have "1 + (ttime ?r - 1 + 1) \<le> ttime ?r * 3" using T by presburger
      then show ?thesis using False by simp
    qed
  qed
qed

lemmas wb_combine_sized_llvm =
  llvm_costed_refinement[OF wb_combine_sized_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF wb_combine_sized_simr[unfolded simr_def]]

end

lemma wb_kept_children_le:
  "length (wb_kept_children vs ks) \<le> length ks"
  using length_filter_le[of "\<lambda>z. fst z \<noteq> []" ks] by (simp add: tkids_eq tick_simps)

definition wb_free_child :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<times> nat
    \<Rightarrow> (cp_children \<times> nat, ecost) nrest" where
  "wb_free_child TY i s = (case s of (cs,dummy) \<Rightarrow> doN {
     (ent,cs) \<leftarrow> mop_oarray_extract cs i;
     (case ent of (_,vs,ls) \<Rightarrow> doN {
       mop_free vs;
       mop_free ls;
       RETURN (cs,dummy) }) })"

definition wb_free_children :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> (unit, ecost) nrest" where
  "wb_free_children TY n cs = doN {
      (cs,_) \<leftarrow> wfor TY 0 n (wb_free_child TY) (cs,0);
      mop_oarray_free cs }"

sepref_register "wb_free_child TYPE('l::len2)" "wb_free_children TYPE('l::len2)"

sepref_def wb_free_child_impl is "uncurry (PR_CONST (wb_free_child TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wb_free_child_def by sepref

sepref_def wb_free_children_impl is "uncurry (PR_CONST (wb_free_children TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wb_free_children_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbcfree :: "(char list, nat) acost" where
  "Kbcfree = mop_array_nth_cost + (for_it_cost + for_exit_cost)"

lemma Kbcfree_parts:
  "mop_array_nth_cost \<le> Kbcfree" "for_it_cost \<le> Kbcfree" "for_exit_cost \<le> Kbcfree"
  unfolding Kbcfree_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbcfree: "wfR2 Kbcfree"
  unfolding Kbcfree_def for_it_cost_def for_exit_cost_def by simp

lemma wb_free_child_spec:
  assumes i: "i < length cs" "cs ! i \<noteq> None"
  shows "wb_free_child TYPE('l::len2) i (cs,dummy) \<le> SPECT
    (emb (\<lambda>r. r = (cs[i := None],dummy)) (lift_acost (1 *m Kbcfree)))"
proof -
  obtain n vs ls where Z: "the (cs ! i) = (n,vs,ls)" by (cases "the (cs ! i)") auto
  have X: "mop_oarray_extract cs i \<le> SPECT (emb (\<lambda>r. r = ((n,vs,ls),cs[i := None])) (lift_acost (1 *m Kbcfree)))"
    using extract_K[OF i Kbcfree_parts(1)] unfolding Z .
  show ?thesis unfolding wb_free_child_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case mop_free_def nres_bind_left_identity)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wb_free_children_spec:
  assumes n: "n = length cs" "n < max_snat LENGTH('l::len2)"
    and present: "\<And>i. i < n \<Longrightarrow> cs ! i \<noteq> None"
  shows "wb_free_children TYPE('l) n cs \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
proof -
  let ?I = "\<lambda>i r. r = (replicate i None @ drop i cs, 0::nat)"
  have W: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (cs,0) \<le> SPECT
       (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 2) [0..<n]) + 1) *m Kbcfree)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>_. 1 *m Kbcfree"])
    show "?I 0 (cs,0)" by simp
    show "wfR2 (1 *m Kbcfree)" by (rule wfR2_costmult[OF wfR2_Kbcfree])
    have P: "(1 *m Kbcfree) + for_it_cost \<le> (1 *m Kbcfree) + (1 *m Kbcfree)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kbcfree_parts(2))
    have D: "(1 + 1::nat) = 2" by simp
    have E: "1 *m Kbcfree + 1 *m Kbcfree = 2 *m Kbcfree"
      using costmult_add_left[of 1 1 Kbcfree] unfolding D by (rule sym)
    show "1 *m Kbcfree + for_it_cost \<le> 2 *m Kbcfree" using P unfolding E .
    show "for_exit_cost \<le> Kbcfree" by (rule Kbcfree_parts(3))
  next
    fix i r assume i: "0 \<le> i" "i < n" and R: "?I i r"
    have j: "i < length cs" using i(2) n(1) by simp
    note O = rnone_step[OF j]
    have I: "i < length (replicate i None @ drop i cs)" "(replicate i None @ drop i cs) ! i \<noteq> None"
      using O(1,2) j present[OF i(2)] by simp_all
    show "wb_free_child TYPE('l) i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (1 *m Kbcfree)))"
      using wb_free_child_spec[OF I, of 0] unfolding R O(3) .
  qed
  have A: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (cs,0) \<le> SPECT
       (emb (\<lambda>r. r = (replicate n None, 0::nat)) (lift_acost ((2 * n + 1) *m Kbcfree)))"
    using W n(1) by (simp add: sum_list_triv mult.commute)
  have F: "mop_oarray_free (replicate n (None :: cp_child option)) \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m Kbcfree)))"
    by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  show ?thesis unfolding wb_free_children_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (simp only: prod.case)
     apply (rule F)
    by simp
qed

lemma wb_free_children_full:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
  shows "wb_free_children TYPE('l) n (cp_children_of ks) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
  by (rule wb_free_children_spec) (use n in simp_all)

lemma wfR2_Kex_combine: "wfR2 Kex_combine"
  unfolding Kex_combine_def
  by (simp add: wfR2_Kmerge_word wfR2_Kix wfR2_Kkids_total)

end
