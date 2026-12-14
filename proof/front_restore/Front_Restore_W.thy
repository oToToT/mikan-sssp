section \<open>Returning distance labels to their original indices\<close>
theory Front_Restore_W
  imports "Mikan_Front_Prepare.Front_Prepare_W" "Mikan_Final_Decode.Public_Output"
begin
hide_const (open) Correctness.cost

definition wpub_restore_at :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> wpub_dists
  \<Rightarrow> nat \<Rightarrow> wpub_dists \<Rightarrow> (wpub_dists,ecost) nrest" where
  "wpub_restore_at TY mk cid src i out = (case (src,out) of ((has,labels),(om,ol)) \<Rightarrow> doN {
    reach \<leftarrow> mop_array_nth mk i;
    MIf reach (doN {
      j \<leftarrow> mop_array_nth cid i;
      finite \<leftarrow> mop_array_nth has j;
      MIf finite (doN {
        x \<leftarrow> mop_array_nth labels j;
        om \<leftarrow> mop_array_upd om i True;
        ol \<leftarrow> mop_array_upd ol i x;
        RETURN (om,ol) }) (RETURN (om,ol)) }) (RETURN (om,ol)) })"

definition wpub_restore_dist :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> wpub_dists
  \<Rightarrow> (wpub_dists,ecost) nrest" where
  "wpub_restore_dist TY n mk cid src = doN {
    om \<leftarrow> mop_array_new bool1_assn False n;
    ol \<leftarrow> wmsetup_labels TY n;
    wfor TY 0 n (wpub_restore_at TY mk cid src) (om,ol) }"

definition wpub_drop_dists :: "'l::len2 itself \<Rightarrow> wpub_dists \<Rightarrow> (unit,ecost) nrest" where
  "wpub_drop_dists TY src = (case src of (has,labels) \<Rightarrow> doN {
     mop_free has; mop_free labels; RETURN () })"

sepref_register "wpub_drop_dists TYPE('l::len2)"

sepref_def wpub_drop_dists_impl is "PR_CONST (wpub_drop_dists TYPE('l::len2))"
  :: "(wpub_dists_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wpub_drop_dists_def by sepref

definition wpub_restore :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> wpub_result
    \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_restore TY n mk cid z = (case z of (tag,src) \<Rightarrow> doN {
      ASSERT (3 < max_snat LENGTH('l));
      copy \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 3;
      r \<leftarrow> MIf copy
        (doN {
          ds \<leftarrow> wpub_restore_dist TY n mk cid src;
          wpub_drop_dists TY src;
          mop_free mk;
          mop_free cid;
          RETURN (tag,ds) })
        (doN { mop_free mk; mop_free cid; RETURN (tag,src) });
      RETURN r })"

sepref_register "wpub_restore_at TYPE('l::len2)" "wpub_restore_dist TYPE('l::len2)" "wpub_restore TYPE('l::len2)"

sepref_def wpub_restore_at_impl is "uncurry4 (PR_CONST (wpub_restore_at TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wpub_dists_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_dists_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_dists_assn TYPE('l)"
  unfolding PR_CONST_def wpub_restore_at_def by sepref

sepref_def wpub_restore_dist_impl is "uncurry3 (PR_CONST (wpub_restore_dist TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (wpub_dists_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_dists_assn TYPE('l)"
  unfolding PR_CONST_def wpub_restore_dist_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_restore_impl is "uncurry3 (PR_CONST (wpub_restore TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d
      *\<^sub>a (wpub_result_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_restore_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_rest :: "(char list,nat) acost" where
  "Kpub_rest = mop_array_nth_cost + (mop_array_upd_cost + (for_it_cost + (for_exit_cost +
    (cost'_narray_new 1 + (cost ''icmp_eq'' 1 + cost ''if'' 1)))))"

lemma Kpub_rest_parts:
  "mop_array_nth_cost \<le> Kpub_rest" "mop_array_upd_cost \<le> Kpub_rest"
  "for_it_cost \<le> Kpub_rest" "for_exit_cost \<le> Kpub_rest" "cost'_narray_new 1 \<le> Kpub_rest"
  "cost ''icmp_eq'' 1 \<le> Kpub_rest" "cost ''if'' 1 \<le> Kpub_rest"
  unfolding Kpub_rest_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_rest: "wfR2 Kpub_rest"
  unfolding Kpub_rest_def for_it_cost_def for_exit_cost_def by simp

definition wpub_restore_next where
  "wpub_restore_next mk cid src i out =
    (if mk ! i \<and> fst src ! (cid ! i)
     then ((fst out)[i := True],(snd out)[i := snd src ! (cid ! i)])
     else out)"

lemma wpub_restore_at_spec:
  assumes I: "i < length mk" "i < length cid" "i < length (fst out)" "i < length (snd out)"
    and J: "mk ! i \<Longrightarrow> cid ! i < length (fst src)" "mk ! i \<Longrightarrow> cid ! i < length (snd src)"
  shows "wpub_restore_at TYPE('l::len2) mk cid src i out \<le> SPECT
    (emb (\<lambda>r. r = wpub_restore_next mk cid src i out) (lift_acost (8 *m Kpub_rest)))"
proof -
  obtain has labels om ol where D: "src = (has,labels)" "out = (om,ol)" by (cases src; cases out) auto
  let ?C = Kpub_rest
  let ?P = "\<lambda>r. r = wpub_restore_next mk cid src i out"
  let ?j = "cid ! i"
  let ?copy = "doN {
     x \<leftarrow> mop_array_nth labels ?j;
     om' \<leftarrow> mop_array_upd om i True;
     ol' \<leftarrow> mop_array_upd ol i x;
     RETURN (om',ol') }"
  have reach: "mop_array_nth mk i \<le> SPECT (emb (\<lambda>x. x = mk ! i) (lift_acost (1 *m ?C)))"
    by (rule nth_K[OF I(1) Kpub_rest_parts(1)])
  have id: "mop_array_nth cid i \<le> SPECT (emb (\<lambda>x. x = ?j) (lift_acost (1 *m ?C)))"
    by (rule nth_K[OF I(2) Kpub_rest_parts(1)])
  have B: "MIf (has ! ?j) ?copy (RETURNT out) \<le> SPECT (emb ?P (lift_acost ((3+1) *m ?C)))"
    if T: "mk ! i"
  proof (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    assume F: "has ! ?j"
    have lab: "?j < length labels" using J(2)[OF T] by (simp add: D)
    have fit: "i < length om" "i < length ol" using I(3,4) by (simp_all add: D)
    have C: "?copy \<le> SPECT (emb ?P (lift_acost ((1+(1+(1+0))) *m ?C)))"
      apply (rule spec_bindK[OF nth_K[OF lab Kpub_rest_parts(1)]], hypsubst)
      apply (rule spec_bindK[OF spec_oneK[OF array_upd_spec[OF fit(1)] Kpub_rest_parts(2)]], hypsubst)
      apply (rule spec_bindK[OF spec_oneK[OF array_upd_spec[OF fit(2)] Kpub_rest_parts(2)]], hypsubst)
      by (rule spec_retK) (simp add: wpub_restore_next_def D T F)
    have e: "1+(1+(1+0::nat)) = 3" by simp
    show "?copy \<le> SPECT (emb ?P (lift_acost (3 *m ?C)))" by (rule C[unfolded e])
  next
    assume nf: "\<not> has ! ?j"
    show "RETURNT out \<le> SPECT (emb ?P (lift_acost (3 *m ?C)))"
      apply (rule spec_retK)
      using nf by (simp add: wpub_restore_next_def D)
  qed

  have H: "(doN { j \<leftarrow> mop_array_nth cid i;
      b \<leftarrow> mop_array_nth has j;
      MIf b (doN {
        x \<leftarrow> mop_array_nth labels j;
        om' \<leftarrow> mop_array_upd om i True;
        ol' \<leftarrow> mop_array_upd ol i x;
        RETURN (om',ol') }) (RETURN out) })
      \<le> SPECT (emb ?P (lift_acost ((1+(1+(3+1))) *m ?C)))"
    if T: "mk ! i"
  proof -
    have u: "?j < length has" using J(1)[OF T] by (simp add: D)
    show ?thesis
      apply (rule spec_bindK[OF id], hypsubst)
      apply (rule spec_bindK[OF nth_K[OF u Kpub_rest_parts(1)]], hypsubst)
      by (rule B[OF T])
  qed
  have F: "wpub_restore_at TYPE('l) mk cid src i out \<le> SPECT
      (emb ?P (lift_acost ((1+((1+(1+(3+1)))+1)) *m ?C)))"
    unfolding wpub_restore_at_def D prod.case
    apply (rule spec_bindK[OF reach], hypsubst)
    apply (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    subgoal using H by (simp add: D)
    by (rule spec_retK) (simp add: wpub_restore_next_def D)
  have e: "1+((1+(1+(3+1)))+1::nat) = 8" by simp
  show ?thesis by (rule F[unfolded e])
qed

definition wpub_rest_inv where
  "wpub_rest_inv mk cid src n k out \<longleftrightarrow>
    length (fst out) = n \<and> length (snd out) = n \<and>
    (\<forall>v<n. wpub_project out v = (if v < k \<and> mk ! v then wpub_project src (cid ! v) else None))"

lemma wpub_rest_next_inv:
  assumes k: "k < n" and I: "wpub_rest_inv mk cid src n k out"
  shows "wpub_rest_inv mk cid src n (Suc k) (wpub_restore_next mk cid src k out)"
proof -
  have J: "length (fst out) = n" "length (snd out) = n"
    and i: "\<And>v. v < n \<Longrightarrow> wpub_project out v = (if v < k \<and> mk ! v then wpub_project src (cid ! v) else None)"
    using I unfolding wpub_rest_inv_def by auto
  have L: "length (fst (wpub_restore_next mk cid src k out)) = n"
    "length (snd (wpub_restore_next mk cid src k out)) = n"
    unfolding wpub_restore_next_def using J by simp_all
  have V: "wpub_project (wpub_restore_next mk cid src k out) v
        = (if v < Suc k \<and> mk ! v then wpub_project src (cid ! v) else None)" if "v < n" for v
  proof (cases "v = k")
    case True
    have N: "wpub_project out k = None" using i[OF k] by simp
    show ?thesis unfolding True using N k J
      by (cases "mk ! k"; cases "fst src ! (cid ! k)"; simp add: wpub_project_def wpub_restore_next_def)
  next
    case False
    then have V: "v < Suc k \<longleftrightarrow> v < k" by presburger
    have W: "wpub_project (wpub_restore_next mk cid src k out) v = wpub_project out v"
      using False by (simp add: wpub_project_def wpub_restore_next_def nth_list_update)
    show ?thesis unfolding W V by (rule i[OF that])
  qed
  show ?thesis unfolding wpub_rest_inv_def using L V by blast
qed

lemma wpub_restore_dist_spec:
  assumes n: "n < max_snat LENGTH('l::len2)" "length mk = n" "length cid = n"
    and J: "\<And>v. v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst src)"
      "\<And>v. v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (snd src)"
  shows "wpub_restore_dist TYPE('l) n mk cid src \<le> SPECT
    (emb (wpub_rest_inv mk cid src n n) (lift_acost ((11*n+3) *m Kpub_rest)))"
proof -
  let ?C = Kpub_rest
  let ?I = "wpub_rest_inv mk cid src n"
  let ?m = "replicate n False"
  let ?l = "replicate n (0::int)"
  have M: "mop_array_new bool1_assn False n \<le> SPECT (emb (\<lambda>x. x = ?m) (lift_acost ((n+1) *m ?C)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_rest_parts(5)]])
  have L: "wmsetup_labels TYPE('l) n \<le> SPECT (emb (\<lambda>x. x = ?l) (lift_acost ((n+1) *m ?C)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kpub_rest_parts(5)]])
  have W: "wfor TYPE('l) 0 n (wpub_restore_at TYPE('l) mk cid src) (?m,?l) \<le>
    SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 9::nat) [0..<n]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le n(1), where I="?I" and C="\<lambda>_. 8 *m ?C"])
    show "?I 0 (?m,?l)" by (simp add: wpub_rest_inv_def wpub_project_def)
    show "wfR2 (8 *m ?C)" for i by (rule wfR2_costmult[OF wfR2_Kpub_rest])
    show "for_exit_cost \<le> ?C" by (rule Kpub_rest_parts(4))
    have "8 *m ?C + for_it_cost \<le> (8 *m ?C) + (1 *m ?C)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_rest_parts(3))
    then show "8 *m ?C + for_it_cost \<le> 9 *m ?C" unfolding costmult_add_left[symmetric] by simp
  next
    fix i x assume I: "0 \<le> i" "i < n" "?I i x"
    have F: "i < length mk" "i < length cid" "i < length (fst x)" "i < length (snd x)"
      using I n(2,3) by (simp_all add: wpub_rest_inv_def)
    show "wpub_restore_at TYPE('l) mk cid src i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (8 *m ?C)))"
    proof (rule spec_postK[OF wpub_restore_at_spec[OF F J(1)[OF I(2)] J(2)[OF I(2)]]])
      fix y assume y: "y = wpub_restore_next mk cid src i x"
      show "?I (Suc i) y" unfolding y by (rule wpub_rest_next_inv[OF I(2,3)])
    qed
  qed
  have e: "11*n+3 = (n+1) + ((n+1)+(9*n+1))" by presburger
  show ?thesis unfolding wpub_restore_dist_def e
    apply (rule spec_bindK[OF M], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    using W by (simp add: sum_list_triv mult.commute)
qed

lemma wpub_restore_dist_observe:
  assumes I: "wpub_rest_inv mk cid src n n ds"
    and J: "\<And>v. v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst src)"
  shows "wpub_observe (3,ds) =
      Some (rrestore n mk cid (Distances (map (wpub_project src) [0..<length (fst src)])))"
proof -
  have N: "length (fst ds) = n" and E: "\<And>v. v < n \<Longrightarrow>
      wpub_project ds v = (if mk ! v then wpub_project src (cid ! v) else None)"
    using I by (auto simp: wpub_rest_inv_def)
  let ?src = "map (wpub_project src) [0..<length (fst src)]"
  have A: "map (wpub_project ds) [0..<n] =
      map (\<lambda>v. if mk ! v then ?src ! (cid ! v) else None) [0..<n]"
  proof (rule map_cong[OF refl])
    fix v assume v: "v \<in> set [0..<n]"
    have V: "v < n" using v by simp
    show "wpub_project ds v = (if mk ! v then ?src ! (cid ! v) else None)"
      unfolding E[OF V] using J[OF V] by (cases "mk ! v") (simp_all add: nth_map)
  qed
  show ?thesis unfolding wpub_observe_def rrestore_def N prod.case shortest_path_result.case by (simp add: A)
qed

lemma wpub_drop_dists_ret: "wpub_drop_dists TY x = RETURNT ()"
  by (cases x) (simp add: wpub_drop_dists_def mop_free_def nres_bind_left_identity)

text \<open>Keep the array lengths in the public postcondition. The observer
  alone does not specify the size of the signed-label array.\<close>

definition wpub_layout :: "nat \<Rightarrow> wpub_result \<Rightarrow> bool" where
  "wpub_layout n z \<longleftrightarrow> fst z \<in> {0,1,3} \<and>
     (fst z = 3 \<longrightarrow> length (fst (snd z)) = n \<and> length (snd (snd z)) = n)"

theorem wpub_restore_simr:
  assumes z: "wpub_observe z = Some r" "fst z \<in> {1,3}"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n" "length cid = n"
    and J: "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst (snd z))"
      "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (snd (snd z))"
  shows "simr (\<lambda>x y. wpub_observe x = y \<and> wpub_layout n x) (5 *m Kpub_rest)
    (trestore n mk cid r) (wpub_restore TYPE('l) n mk cid z)"
proof -
  obtain tag src where Z: "z = (tag,src)" by (cases z)
  let ?P = "\<lambda>x. wpub_observe x = Some (rrestore n mk cid r) \<and> wpub_layout n x"
  let ?C = Kpub_rest
  let ?N = "11*n+3"
  let ?yes = "doN {
          ds \<leftarrow> wpub_restore_dist TYPE('l) n mk cid src;
          wpub_drop_dists TYPE('l) src;
          mop_free mk;
          mop_free cid;
          RETURN (tag,ds) }"
  let ?no = "doN { mop_free mk; mop_free cid; RETURN (tag,src) }"
  have F: "MIf (tag=3) ?yes ?no \<le> SPECT (emb ?P (lift_acost ((?N+1) *m ?C)))"
  proof (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    assume t: "tag=3"
    have fz: "fst z = 3" using Z t by simp
    have D: "wpub_restore_dist TYPE('l) n mk cid src \<le> SPECT
        (emb (wpub_rest_inv mk cid src n n) (lift_acost (?N *m ?C)))"
      by (rule wpub_restore_dist_spec[OF n(1,3,4) J(1)[OF fz, unfolded Z snd_conv] J(2)[OF fz, unfolded Z snd_conv]])
    have R: "r = Distances (map (wpub_project src) [0..<length (fst src)])"
      using z(1) unfolding Z t wpub_observe_def prod.case by simp
    have "?yes \<le> SPECT (emb ?P (lift_acost ((?N+0) *m ?C)))"
      unfolding wpub_drop_dists_ret mop_free_def nres_bind_left_identity
      apply (rule spec_bindK[OF D])
      apply (rule spec_retK[where n=0])
      unfolding R t
      apply (rule conjI)
       apply (rule wpub_restore_dist_observe[OF _ J(1)[OF fz, unfolded Z snd_conv]], assumption)
      by (simp_all add: wpub_layout_def wpub_rest_inv_def)
    then show "?yes \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))" by simp
  next
    assume t: "tag \<noteq> 3"
    have tags: "tag=1" using z(2) unfolding Z fst_conv using t by auto
    have "?P (tag,src)" using z(1) unfolding Z tags wpub_observe_def prod.case
      by (auto simp: rrestore_def wpub_layout_def)
    then show "?no \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))"
      unfolding mop_free_def nres_bind_left_identity by (rule spec_retK)
  qed
  have c: "1 + ((?N+1)+0) \<le> (3*n+1)*5" by presburger
  show ?thesis unfolding simr_def Z wpub_restore_def prod.case trestore_eq tick_simps costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF n(2)])
     apply (rule spec_bindK[OF specc2_K[OF Kpub_rest_parts(6)]], hypsubst)
     apply (rule spec_bindK[OF F])
     apply (rule spec_retK[where n=0], assumption)
    by (rule c)
qed

lemmas wpub_restore_llvm =
  llvm_costed_refinement[OF wpub_restore_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_restore_simr[unfolded simr_def]]

lemma wfR2_Kpub_restore: "wfR2 (5 *m Kpub_rest)"
  by (rule wfR2_costmult[OF wfR2_Kpub_rest])

lemmas [public_word_checks] =
  wpub_restore_at_spec wpub_restore_dist_spec
  wpub_restore_dist_observe wpub_restore_simr wpub_restore_llvm wfR2_Kpub_restore

section \<open>Restoration from the counted compact names\<close>

lemma tpub_cid_len: "length (tval (tcid n ns)) = n"
proof -
  let ?F = "\<lambda>i (c::nat list). c[ns ! i := i]"
  have L: "length (fold ?F js c) = length c" for js c
    by (induction js arbitrary: c) simp_all
  show ?thesis unfolding tcid(1) L by simp
qed

lemma tpub_cid_guard:
  assumes D: "distinct ns" and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and M: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    and v: "v < n" "mk ! v"
  shows "tval (tcid n ns) ! v < length ns"
proof -
  have "v \<in> set ns" using M[OF v(1)] v(2) by simp
  then obtain j where j: "j < length ns" "v = ns ! j" by (auto simp: in_set_conv_nth)
  have "tval (tcid n ns) ! v = j" unfolding j(2) tcid(1) by (rule cid_nth[OF D R j(1)])
  then show ?thesis using j(1) by simp
qed

lemma wpub_restore_call_simr:
  assumes z: "wpub_observe z = Some r" "fst z \<in> {1,3}"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n"
    and D: "distinct ns" and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and M: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    and L: "fst z=3 \<Longrightarrow> length (fst (snd z)) = length ns"
      "fst z=3 \<Longrightarrow> length (snd (snd z)) = length ns"
  shows "simr (\<lambda>x y. wpub_observe x = y \<and> wpub_layout n x) (5 *m Kpub_rest)
    (trestore n mk (tval (tcid n ns)) r) (wpub_restore TYPE('l) n mk (tval (tcid n ns)) z)"
proof (rule wpub_restore_simr[OF z n tpub_cid_len])
  fix v
  assume t: "fst z=3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (fst (snd z))"
    unfolding L(1)[OF t] by (rule tpub_cid_guard[OF D R M v])
next
  fix v
  assume t: "fst z=3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (snd (snd z))"
    unfolding L(2)[OF t] by (rule tpub_cid_guard[OF D R M v])
qed

lemmas wpub_restore_call_llvm =
  llvm_costed_refinement[OF wpub_restore_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_restore_call_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  tpub_cid_guard wpub_restore_call_llvm

end
