section \<open>Keeping one minimum weight per ordered pair in linear time\<close>
theory Front_Edges_W
  imports "Mikan_Front_Arrays.Front_Arrays_W"
begin
hide_const (open) Correctness.cost

section \<open>Stable weighted compaction of reachable vertices\<close>

text \<open>The compact records grow by append. A per-row epoch and a dense
  position array let a repeated head overwrite its one existing record. The
  original weighted rows are extracted only for a read and restored to the
  same slots; the caller can dispose of the entire table separately.\<close>

type_synonym wpc_state = "arc list \<times> nat list \<times> nat list"
type_synonym wpc_rows = "(nat \<times> int) list option list"

abbreviation "wpc_state_assn TY \<equiv> medge_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpnat_assn TY"
abbreviation "wpc_rows_assn TY \<equiv> eoarray_assn (darc_assn TY)"

definition wpc_edge :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> int)
    \<Rightarrow> wpc_state \<Rightarrow> (wpc_state,ecost) nrest" where
  "wpc_edge TY i e cid p st = (case (p,st) of ((v,z),acc,sp,po) \<Rightarrow> doN {
    j \<leftarrow> mop_array_nth cid v;
    ep \<leftarrow> mop_array_nth sp v;
    old \<leftarrow> SPECc2 ''icmp_eq'' (=) ep e;
    MIf old
      (doN {
         pos \<leftarrow> mop_array_nth po v;
         (_,_,w) \<leftarrow> mop_dnth acc pos;
         better \<leftarrow> SPECc2 ''icmp_slt'' (<) z w;
         w \<leftarrow> MIf better (RETURN z) (RETURN w);
         acc \<leftarrow> mop_dset acc pos (i,j,w);
         RETURN (acc,sp,po) })
      (doN {
         lp \<leftarrow> mop_dlen acc;
         sp \<leftarrow> mop_array_upd sp v e;
         po \<leftarrow> mop_array_upd po v lp;
         ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
         acc \<leftarrow> mop_dpush acc (i,j,z);
         RETURN (acc,sp,po) }) })"

definition wpc_edge_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> int) list
    \<Rightarrow> nat \<Rightarrow> wpc_state \<Rightarrow> (wpc_state,ecost) nrest" where
  "wpc_edge_at TY i e cid row j st = doN { p \<leftarrow> mop_dnth row j; wpc_edge TY i e cid p st }"

definition wpc_row_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    wpc_rows \<times> wpc_state \<Rightarrow> (wpc_rows \<times> wpc_state,ecost) nrest" where
  "wpc_row_at TY ns cid i state = (case state of (adj,st) \<Rightarrow> doN {
    u \<leftarrow> mop_dnth ns i;
    (row,adj) \<leftarrow> mop_oarray_extract adj u;
    sz \<leftarrow> mop_dlen row;
    ASSERT (i + 1 < max_snat LENGTH('l));
    e \<leftarrow> SPECc2 ''add'' (+) i 1;
    st \<leftarrow> wfor TY 0 sz (wpc_edge_at TY i e cid row) st;
    adj \<leftarrow> mop_oarray_upd adj u row;
    RETURN (adj,st) })"

definition wpub_compact :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wpc_rows
    \<Rightarrow> (wpc_rows \<times> nat \<times> arc list,ecost) nrest" where
  "wpub_compact TY n ns cid adj = doN {
    k \<leftarrow> mop_dlen ns;
    sp \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
    po \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
    acc \<leftarrow> mop_dempty (wpub_arc_assn TY) TY;
    (adj,acc,sp,po) \<leftarrow> wfor TY 0 k (wpc_row_at TY ns cid) (adj,acc,sp,po);
    _ \<leftarrow> mop_free sp;
    _ \<leftarrow> mop_free po;
    m \<leftarrow> mop_dlen acc;
    RETURN (adj,m,acc) }"

lemmas [sepref_fr_rules] = dset_hfref[OF is_init_medge]

sepref_register "wpc_edge TYPE('l::len2)" "wpc_edge_at TYPE('l::len2)" "wpc_row_at TYPE('l::len2)"
  "wpub_compact TYPE('l::len2)"

sepref_def wpc_edge_impl is "uncurry4 (PR_CONST (wpc_edge TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wpc_state_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_state_assn TYPE('l)"
  unfolding PR_CONST_def wpc_edge_def by sepref

sepref_def wpc_edge_at_impl is "uncurry5 (PR_CONST (wpc_edge_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (darc_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpc_state_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_state_assn TYPE('l)"
  unfolding PR_CONST_def wpc_edge_at_def by sepref

sepref_def wpc_row_at_impl is "uncurry3 (PR_CONST (wpc_row_at TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpc_rows_assn TYPE('l) \<times>\<^sub>a wpc_state_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_rows_assn TYPE('l) \<times>\<^sub>a wpc_state_assn TYPE('l)"
  unfolding PR_CONST_def wpc_row_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_compact_impl is "uncurry3 (PR_CONST (wpub_compact TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (wpc_rows_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_rows_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wpub_compact_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition wpc_row_inv :: "nat \<Rightarrow> nat \<Rightarrow> wpc_state \<Rightarrow> bool" where
  "wpc_row_inv n i st \<longleftrightarrow> (case st of (acc,sp,po) \<Rightarrow>
    length sp = n \<and> length po = n \<and>
    (\<forall>v<n. sp ! v \<le> Suc i \<and> (sp ! v = Suc i \<longrightarrow> po ! v < length acc)))"

lemma wpc_row_init:
  assumes "length sp = n" "length po = n" "\<forall>v<n. sp ! v \<le> i"
  shows "wpc_row_inv n i (acc,sp,po)"
  unfolding wpc_row_inv_def prod.case using assms by fastforce

lemma wpc_row_step:
  assumes I: "wpc_row_inv n i st" and v: "fst p < n"
  shows "wpc_row_inv n i (cstep i cid p st)"
    "length (fst st) \<le> length (fst (cstep i cid p st))"
    "length (fst (cstep i cid p st)) \<le> Suc (length (fst st))"
proof -
  obtain acc sp po where S: "st = (acc,sp,po)" by (cases st rule: prod_cases3)
  obtain u z where P: "p = (u,z)" by (cases p)
  have A: "u < length sp" "u < length po" using I v by (simp_all add: S P wpc_row_inv_def)
  have upd: "wpc_row_inv n i (acc @ [(i,cid ! u,z)], sp[u := Suc i], po[u := length acc])"
    using I A by (auto simp: S wpc_row_inv_def nth_list_update)
  show "wpc_row_inv n i (cstep i cid p st)"
    using I upd by (simp add: S P wpc_row_inv_def)
  show "length (fst st) \<le> length (fst (cstep i cid p st))"
    "length (fst (cstep i cid p st)) \<le> Suc (length (fst st))"
    by (simp_all add: S P)
qed

lemma wpc_row_fold:
  assumes I: "wpc_row_inv n i st" and V: "\<And>p. p \<in> set ps \<Longrightarrow> fst p < n"
  shows "wpc_row_inv n i (fold (cstep i cid) ps st)"
    "length (fst (fold (cstep i cid) ps st)) \<le> length (fst st) + length ps"
proof -
  have "wpc_row_inv n i (fold (cstep i cid) ps st) \<and>
      length (fst (fold (cstep i cid) ps st)) \<le> length (fst st) + length ps"
    using I V
  proof (induction ps arbitrary: st)
    case Nil
    then show ?case by simp
  next
    case (Cons p ps)
    have v: "fst p < n" using Cons.prems(2) by simp
    note S = wpc_row_step[OF Cons.prems(1) v, of cid]
    have IH: "wpc_row_inv n i (fold (cstep i cid) ps (cstep i cid p st)) \<and>
      length (fst (fold (cstep i cid) ps (cstep i cid p st))) \<le> length (fst (cstep i cid p st)) + length ps"
      by (rule Cons.IH[OF S(1)]) (simp add: Cons.prems(2))
    then show ?case using S(3) by simp
  qed
  then show "wpc_row_inv n i (fold (cstep i cid) ps st)"
    "length (fst (fold (cstep i cid) ps st)) \<le> length (fst st) + length ps" by auto
qed

lemma wpc_tcompact_time:
  "ttime (tcompact n ns cid adjw) =
    2 * n + 3 + sum_list (map (\<lambda>i. 9 * length (adjw ! (ns ! i)) + 3) [0..<length ns])"
proof -
  have A: "ttime (tfold (\<lambda>i st. do { ps \<leftarrow> step 2 (adjw ! (ns ! i));
      tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st }) js st)
      = sum_list (map (\<lambda>i. 9 * length (adjw ! (ns ! i)) + 3) js) + 1" for js st
    by (induction js arbitrary: st) (simp_all add: wpub_tfold_const add_ac)
  show ?thesis unfolding tcompact_def using A by simp
qed

definition Kpc :: "(char list,nat) acost" where
  "Kpc = mop_array_nth_cost + (mop_array_upd_cost + (dpush_acost +
    (cost ''icmp_eq'' 1 + (cost ''icmp_slt'' 1 + (cost ''if'' 1 + (cost ''add'' 1 +
    (cost'_narray_new 1 + (cost'_narray_new 0 + (for_it_cost + for_exit_cost)))))))))"

lemma Kpc_parts:
  "mop_array_nth_cost \<le> Kpc" "mop_array_upd_cost \<le> Kpc" "dpush_acost \<le> Kpc"
  "cost ''icmp_eq'' 1 \<le> Kpc" "cost ''icmp_slt'' 1 \<le> Kpc" "cost ''if'' 1 \<le> Kpc" "cost ''add'' 1 \<le> Kpc"
  "cost'_narray_new 1 \<le> Kpc" "cost'_narray_new 0 \<le> Kpc" "for_it_cost \<le> Kpc" "for_exit_cost \<le> Kpc"
  unfolding Kpc_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpc:
  "wfR2 Kpc"
  unfolding Kpc_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wpc_iter_K: "a *m Kpc + for_it_cost \<le> (a+1) *m Kpc"
  unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kpc_parts(10)])

lemma wpc_nth_K:
  "j < length A \<Longrightarrow> mop_array_nth A j \<le> SPECT
    (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF wix_array_nth_spec Kpc_parts(1)])

lemma wpc_dnth_K:
  "j < length A \<Longrightarrow> mop_dnth A j \<le> SPECT
    (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF stack_nth_spec Kpc_parts(1)])

lemma wpc_set_K:
  "j < length A \<Longrightarrow> mop_array_upd A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF array_upd_spec Kpc_parts(2)])

lemma wpc_dset_K:
  "j < length A \<Longrightarrow> mop_dset A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kpc)))"
  unfolding mop_dset_def
  by (erule spec_assertK) (rule spec_oneK[OF order_refl Kpc_parts(2)])

lemma wpc_push_K:
  "mop_dpush A x \<le> SPECT (emb (\<lambda>r. r = A @ [x]) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF _ Kpc_parts(3)]) (simp add: mop_dpush_def)

lemma wpc_min_K:
  "(doN { b \<leftarrow> SPECc2 ''icmp_slt'' (<) (z::int) w; MIf b (RETURN z) (RETURN w) }) \<le> SPECT
    (emb (\<lambda>r. r = min z w) (lift_acost ((1+(0+1)) *m Kpc)))"
  apply (rule spec_bindK[OF specc2_K[OF Kpc_parts(5)]], hypsubst)
  apply (rule mif_K[OF _ _ Kpc_parts(6)])
  by (rule spec_retK[where n=0]; simp add: min_def)+

lemma wpc_edge_spec:
  assumes I: "wpc_row_inv n i (acc,sp,po)" and v: "v < n" and C: "length cid = n"
    and W: "length acc + length acc + 1 < max_snat LENGTH('l::len2)"
  shows "wpc_edge TYPE('l) i (Suc i) cid (v,z) (acc,sp,po) \<le> SPECT
    (emb (\<lambda>r. r = cstep i cid (v,z) (acc,sp,po)) (lift_acost (9 *m Kpc)))"
proof -
  let ?e = "sp ! v = Suc i"
  let ?P = "\<lambda>r. r = cstep i cid (v,z) (acc,sp,po)"
  let ?old = "doN { pos \<leftarrow> mop_array_nth po v; (_,_,w) \<leftarrow> mop_dnth acc pos;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) z w; w \<leftarrow> MIf better (RETURN z) (RETURN w);
    acc \<leftarrow> mop_dset acc pos (i,cid ! v,w); RETURN (acc,sp,po) }"
  let ?new = "doN { lp \<leftarrow> mop_dlen acc; sp \<leftarrow> mop_array_upd sp v (Suc i);
    po \<leftarrow> mop_array_upd po v lp; ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
    acc \<leftarrow> mop_dpush acc (i,cid ! v,z); RETURN (acc,sp,po) }"
  have b: "v < length cid" "v < length sp" "v < length po"
    using v C I by (simp_all add: wpc_row_inv_def)
  have old: "?old \<le> SPECT (emb ?P (lift_acost (5 *m Kpc)))" if e: ?e
  proof -
    have pos: "po ! v < length acc" using I v e by (simp add: wpc_row_inv_def)
    obtain a b w where E: "acc ! (po ! v) = (a,b,w)" by (cases "acc ! (po ! v)" rule: prod_cases3)
    have B: "(doN { w' \<leftarrow> (doN { better \<leftarrow> SPECc2 ''icmp_slt'' (<) z w;
           MIf better (RETURN z) (RETURN w) }); acc' \<leftarrow> mop_dset acc (po ! v) (i,cid ! v,w');
           RETURN (acc',sp,po) }) \<le> SPECT (emb ?P (lift_acost (((1+(0+1))+(1+0)) *m Kpc)))"
      apply (rule spec_bindK[OF wpc_min_K], hypsubst)
      apply (rule spec_bindK[OF wpc_dset_K[OF pos]], hypsubst)
      by (rule spec_retK[where n=0]) (simp add: e E)
    have A: "?old \<le> SPECT (emb ?P (lift_acost ((1+(1+((1+(0+1))+(1+0)))) *m Kpc)))"
      apply (rule spec_bindK[OF wpc_nth_K[OF b(3)]], hypsubst)
      apply (rule spec_bindK[OF wpc_dnth_K[OF pos]], hypsubst)
      unfolding E prod.case
      by (rule B[unfolded nres_acost_bind_assoc])
    have E5: "(1+(1+((1+(0+1))+(1+0)))) = (5::nat)" by simp
    show ?thesis by (rule A[unfolded E5])
  qed
  have new: "?new \<le> SPECT (emb ?P (lift_acost (5 *m Kpc)))" if e: "\<not> ?e"
  proof (rule spec_moreK)
    show "?new \<le> SPECT (emb ?P (lift_acost ((0+(1+(1+(1+0)))) *m Kpc)))"
      apply (rule spec_bindK[OF dlen_K], hypsubst)
      apply (rule spec_bindK[OF wpc_set_K[OF b(2)]], hypsubst)
      apply (rule spec_bindK[OF wpc_set_K[OF b(3)]], hypsubst)
      apply (rule spec_assertK[OF W])
      apply (rule spec_bindK[OF wpc_push_K], hypsubst)
      by (rule spec_retK[where n=0]) (simp add: e)
  qed simp
  have M: "MIf ?e ?old ?new \<le> SPECT (emb ?P (lift_acost ((5+1) *m Kpc)))"
    by (rule mif_K[OF old new Kpc_parts(6)])
  have F: "wpc_edge TYPE('l) i (Suc i) cid (v,z) (acc,sp,po) \<le>
     SPECT (emb ?P (lift_acost ((1+(1+(1+(5+1)))) *m Kpc)))"
    unfolding wpc_edge_def prod.case
    apply (rule spec_bindK[OF wpc_nth_K[OF b(1)]], hypsubst)
    apply (rule spec_bindK[OF wpc_nth_K[OF b(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpc_parts(4)]], hypsubst)
    by (rule M)
  have E9: "(1+(1+(1+(5+1)))) = (9::nat)" by simp
  show ?thesis by (rule F[unfolded E9])
qed

lemma wpc_edge_at_spec:
  assumes j: "j < length row" and I: "wpc_row_inv n i st" and v: "fst (row ! j) < n"
    and C: "length cid = n" and W: "length (fst st) + length (fst st) + 1 < max_snat LENGTH('l::len2)"
  shows "wpc_edge_at TYPE('l) i (Suc i) cid row j st \<le> SPECT
    (emb (\<lambda>r. r = cstep i cid (row ! j) st) (lift_acost (10 *m Kpc)))"
proof -
  obtain x z where p: "row ! j = (x,z)" by (cases "row ! j")
  obtain acc sp po where S: "st = (acc,sp,po)" by (cases st rule: prod_cases3)
  have w: "length acc + length acc + 1 < max_snat LENGTH('l)" using W unfolding S by simp
  have x: "x < n" using v unfolding p by simp
  have "wpc_edge_at TYPE('l) i (Suc i) cid row j st \<le> SPECT
    (emb (\<lambda>r. r = cstep i cid (row ! j) st) (lift_acost ((1+9) *m Kpc)))"
    unfolding wpc_edge_at_def
    apply (rule spec_bindK[OF wpc_dnth_K[OF j]], hypsubst)
    unfolding p S by (rule wpc_edge_spec[OF I[unfolded S] x C w])
  thus ?thesis by simp
qed

lemma wpc_row_loop:
  assumes I: "wpc_row_inv n i st" and V: "\<And>p. p \<in> set row \<Longrightarrow> fst p < n"
    and C: "length cid = n" and W: "2 * (length (fst st) + length row) + 1 < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 (length row) (wpc_edge_at TYPE('l) i (Suc i) cid row) st \<le> SPECT
    (emb (\<lambda>r. r = fold (cstep i cid) row st) (lift_acost ((11*length row+1) *m Kpc)))"
proof -
  let ?b = "length row"
  let ?F = "\<lambda>j. fold (cstep i cid) (take j row) st"
  let ?I = "\<lambda>j x. x = ?F j"
  have bl: "?b \<le> length (fst st) + ?b" by simp
  have bb: "length (fst st) + ?b \<le> 2 * (length (fst st) + ?b) + 1" by simp
  have b: "?b < max_snat LENGTH('l)" by (rule le_less_trans[OF le_trans[OF bl bb] W])
  have L: "wfor TYPE('l) 0 ?b (wpc_edge_at TYPE('l) i (Suc i) cid row) st \<le> SPECT
    (emb (?I ?b) (lift_acost ((sum_list (map (\<lambda>_. 11::nat) [0..<?b]) + 1) *m Kpc)))"
  proof (rule wfor_nrule[OF zero_le b, where I="?I" and C="\<lambda>_. 10 *m Kpc"])
    show "?I 0 st" by simp
    show "wfR2 (10 *m Kpc)" by (rule wfR2_costmult[OF wfR2_Kpc])
    show "for_exit_cost \<le> Kpc" by (rule Kpc_parts(11))
    show "10 *m Kpc + for_it_cost \<le> 11 *m Kpc" using wpc_iter_K[of "10::nat"] by simp
  next
    fix j x assume j: "0 \<le> j" "j < ?b" and x: "?I j x"
    have V': "fst p < n" if "p \<in> set (take j row)" for p
      by (rule V[OF subsetD[OF set_take_subset that]])
    note S = wpc_row_fold[where ps="take j row" and cid=cid, OF I V']
    have lx: "length (fst x) \<le> length (fst st) + length (take j row)" using S(2)[folded x] .
    have take: "length (take j row) \<le> length row" by simp
    have lxx: "length (fst x) \<le> length (fst st) + length row"
      by (rule le_trans[OF lx add_left_mono[OF take]])
    have d: "length (fst x)+length (fst x)+1 \<le>
        (length (fst st)+length row)+(length (fst st)+length row)+1"
      using add_le_mono[OF lxx lxx] by simp
    have W': "length (fst x)+length (fst x)+1 < max_snat LENGTH('l)"
      by (rule le_less_trans[OF d]) (use W in \<open>simp add: mult_2\<close>)
    have R: "?F (Suc j) = cstep i cid (row ! j) x"
      unfolding take_Suc_conv_app_nth[OF j(2)] using x by simp
    show "wpc_edge_at TYPE('l) i (Suc i) cid row j x \<le> SPECT (emb (?I (Suc j)) (lift_acost (10 *m Kpc)))"
      unfolding R by (rule wpc_edge_at_spec[OF j(2) S(1)[folded x] V[OF nth_mem[OF j(2)]] C W'])
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute)
qed

lemma wpc_row_at_spec:
  assumes i: "i < length ns" "i+1 < max_snat LENGTH('l::len2)" and u: "ns ! i < length adj"
    and I: "wpc_row_inv n i st" and V: "\<And>p. p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and C: "length cid = n"
    and W: "2 * (length (fst st) + length (adj ! (ns ! i))) + 1 < max_snat LENGTH('l)"
  shows "wpc_row_at TYPE('l) ns cid i (map Some adj,st) \<le> SPECT
    (emb (\<lambda>r. r = (map Some adj,fold (cstep i cid) (adj ! (ns ! i)) st))
      (lift_acost ((11 * length (adj ! (ns ! i)) + 5) *m Kpc)))"
proof -
  let ?u = "ns ! i"
  let ?A = "map Some adj"
  let ?row = "adj ! ?u"
  let ?D = "?A[?u := None]"
  let ?P = "\<lambda>r. r = (?A,fold (cstep i cid) ?row st)"
  let ?count = "11 * length ?row + 1"
  have b: "?u < length ?A" "?A ! ?u \<noteq> None" using u by simp_all
  have d: "?u < length ?D" "?D ! ?u = None" using u by simp_all
  have E: "the (?A ! ?u) = ?row" using u by simp
  have ie: "i+1 = Suc i" by simp
  have E': "?D[?u := Some ?row] = ?A" by (rule some_back[OF u])
  have L: "wfor TYPE('l) 0 (length ?row) (wpc_edge_at TYPE('l) i (Suc i) cid ?row) st \<le> SPECT
    (emb (\<lambda>r. r = fold (cstep i cid) ?row st) (lift_acost (?count *m Kpc)))"
    by (rule wpc_row_loop[OF I _ C W]) (erule V)
  have A: "wpc_row_at TYPE('l) ns cid i (?A,st) \<le> SPECT
    (emb ?P (lift_acost ((1+(1+(0+(1+(?count+(1+0)))))) *m Kpc)))"
    unfolding wpc_row_at_def prod.case
    apply (rule spec_bindK[OF wpc_dnth_K[OF i(1)]], hypsubst)
    apply (rule spec_bindK[OF extract_K[OF b Kpc_parts(1)]], hypsubst)
    apply (simp only: E prod.case)
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_assertK[OF i(2)])
    apply (rule spec_bindK[OF specc2_K[OF Kpc_parts(7)]], hypsubst)
    apply (simp only: ie)
    apply (rule spec_bindK[OF L], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF d Kpc_parts(2)]], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: E')
  have N: "1+(1+(0+(1+(?count+(1+0))))) = (11 * length ?row + 5)" by simp
  show ?thesis by (rule A[unfolded N])
qed

text \<open>Lengths, stamp validity, and the exact logical prefix suffice for
  the machine loop. Only the selected rows are traversed by compaction.\<close>

lemma wpc_full_loop:
  assumes U: "\<And>u. u \<in> set ns \<Longrightarrow> u < length adj"
    and V: "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and C: "length cid = n" and k: "length ns < max_snat LENGTH('l::len2)"
    and W: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 (length ns) (wpc_row_at TYPE('l) ns cid)
    (map Some adj,[],replicate n 0,replicate n 0) \<le> SPECT
    (emb (\<lambda>r. r = (map Some adj,compact_fold n ns cid adj))
      (lift_acost ((sum_list (map (\<lambda>i. 11 * length (adj ! (ns ! i)) + 6) [0..<length ns]) + 1) *m Kpc)))"
proof -
  let ?m = "length ns"
  let ?A = "map Some adj"
  let ?sz = "\<lambda>i. length (adj ! (ns ! i))"
  let ?B = "\<lambda>i. sum_list (map ?sz [0..<i])"
  let ?F = "\<lambda>i st. fold (cstep i cid) (adj ! (ns ! i)) st"
  let ?s0 = "([] :: arc list,replicate n (0::nat),replicate n (0::nat))"
  let ?G = "\<lambda>i. fold ?F [0..<i] ?s0"
  let ?P = "\<lambda>i x. \<exists>acc sp po. x = (?A,(acc,sp,po)) \<and> (acc,sp,po) = ?G i \<and>
    length acc \<le> ?B i \<and> length sp = n \<and> length po = n \<and> (\<forall>v<n. sp ! v \<le> i)"
  have S: "wfor TYPE('l) 0 ?m (wpc_row_at TYPE('l) ns cid) (?A,?s0) \<le> SPECT
     (emb (?P ?m) (lift_acost ((sum_list (map (\<lambda>i. 11 * ?sz i + 6) [0..<?m]) + 1) *m Kpc)))"
  proof (rule wfor_nrule[OF zero_le k, where I="?P" and C="\<lambda>i. (11 * ?sz i + 5) *m Kpc"])
    show "?P 0 (?A,?s0)" by auto
    show "\<And>i. wfR2 ((11 * ?sz i + 5) *m Kpc)" by (rule wfR2_costmult[OF wfR2_Kpc])
    show "for_exit_cost \<le> Kpc" by (rule Kpc_parts(11))
    show "(11 * ?sz j + 5) *m Kpc + for_it_cost \<le> (11 * ?sz j + 6) *m Kpc" for j
    proof -
      have eq: "(11 * ?sz j + 5) + 1 = 11 * ?sz j + 6" by simp
      show ?thesis by (rule wpc_iter_K[of "11 * ?sz j + 5", unfolded eq])
    qed
  next
    fix i x assume i: "0 \<le> i" "i < ?m" and I: "?P i x"
    obtain acc sp po where p: "x = (?A,(acc,sp,po))" "(acc,sp,po) = ?G i"
      "length acc \<le> ?B i" "length sp = n" "length po = n" "\<forall>v<n. sp ! v \<le> i" using I by blast
    have u: "ns ! i < length adj" using U nth_mem[OF i(2)] by blast
    have im: "i+1 < max_snat LENGTH('l)" using i k by linarith
    have E: "[0..<Suc i] = [0..<i] @ [i]" by simp
    have B: "?B (Suc i) = ?B i + ?sz i" by (simp only: E map_append sum_list_append list.map sum_list.Cons sum_list.Nil add_0)
    have t: "take (Suc i) [0..<?m] = [0..<Suc i]"
      using i(2) by (intro nth_equalityI) simp_all
    have wt: "?B (Suc i) \<le> ?B ?m" using sum_take_le[of ?sz "Suc i" "[0..<?m]"] unfolding t .
    have a: "length acc + ?sz i \<le> ?B (Suc i)" unfolding B by (rule add_right_mono[OF p(3)])
    have z: "2 * (length acc + ?sz i) + 1 \<le> 2 * ?B ?m + 1"
      by (rule add_right_mono[OF mult_le_mono2[OF le_trans[OF a wt]]])
    have w: "2 * (length (fst (acc,sp,po)) + ?sz i) + 1 < max_snat LENGTH('l)"
      using le_less_trans[OF z W] by (simp only: fst_conv)
    have ip: "wpc_row_inv n i (acc,sp,po)" by (rule wpc_row_init[OF p(4-6)])
    have R: "wpc_row_at TYPE('l) ns cid i (?A,acc,sp,po) \<le> SPECT
      (emb (\<lambda>r. r = (?A,?F i (acc,sp,po))) (lift_acost ((11 * ?sz i+5) *m Kpc)))"
      by (rule wpc_row_at_spec[OF i(2) im u ip _ C w]) (erule V[OF i(2)])
    show "wpc_row_at TYPE('l) ns cid i x \<le> SPECT
      (emb (?P (Suc i)) (lift_acost ((11 * ?sz i+5) *m Kpc)))"
    proof (unfold p(1), rule spec_postK[OF R])
      fix r assume r: "r = (?A,?F i (acc,sp,po))"
      obtain acs sps pos where Q: "?F i (acc,sp,po) = (acs,sps,pos)"
        by (cases "?F i (acc,sp,po)" rule: prod_cases3)
      have h: "fst pp < n" if "pp \<in> set (adj ! (ns ! i))" for pp by (rule V[OF i(2) that])
      note F = wpc_row_fold[where ps="adj ! (ns ! i)" and cid=cid, OF ip h]
      have lb: "length acs \<le> ?B (Suc i)" by (rule le_trans[OF F(2)[unfolded Q fst_conv] a])
      show "?P (Suc i) r" unfolding r Q
      proof (intro exI conjI)
        show "(?A,(acs,sps,pos)) = (?A,(acs,sps,pos))" by (rule refl)
        show "(acs,sps,pos) = ?G (Suc i)" unfolding Q[symmetric] E fold_append p(2) by simp
        show "length acs \<le> ?B (Suc i)" by (rule lb)
        show "length sps = n" "length pos = n" "\<forall>v<n. sps ! v \<le> Suc i"
          using F(1) unfolding Q wpc_row_inv_def by auto
      qed
    qed
  qed
  show ?thesis by (rule spec_postK[OF S]) (auto simp: compact_fold_def)
qed

lemma wpub_compact_simr:
  assumes U: "\<And>u. u \<in> set ns \<Longrightarrow> u < length adj"
    and V: "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and C: "length cid = n" and k: "length ns < max_snat LENGTH('l::len2)"
    and W: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
  shows "simr (\<lambda>r p. r = (map Some adj,length (fst p),fst p)) (2 *m Kpc)
     (tcompact n ns cid adj) (wpub_compact TYPE('l) n ns cid (map Some adj))"
proof -
  let ?P = "\<lambda>r. r = (map Some adj,length (fst (tval (tcompact n ns cid adj))),fst (tval (tcompact n ns cid adj)))"
  let ?A = "map Some adj"
  let ?z = "replicate n (0::nat)"
  let ?sz = "\<lambda>i. length (adj ! (ns ! i))"
  let ?m = "length ns"
  let ?I = "[0..<?m]"
  let ?cost = "sum_list (map (\<lambda>i. 11 * ?sz i + 6) ?I)"
  have N: "mop_array_new (snat_assn' TYPE('l)) (0::nat) n \<le> SPECT
    (emb (\<lambda>x. x = ?z) (lift_acost ((n+1) *m Kpc)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpc_parts(8)]])
  have E: "mop_dempty (wpub_arc_assn TYPE('l)) TYPE('l) \<le> SPECT
    (emb (\<lambda>x. x = []) (lift_acost (1 *m Kpc)))"
    unfolding mop_dempty_def by (rule spec_oneK[OF order_refl Kpc_parts(9)])
  have L: "wfor TYPE('l) 0 ?m (wpc_row_at TYPE('l) ns cid) (?A,[],?z,?z) \<le> SPECT
      (emb (\<lambda>r. r = (?A,compact_fold n ns cid adj)) (lift_acost ((?cost+1) *m Kpc)))"
    by (rule wpc_full_loop[OF _ _ C k W]) (erule U, erule V)
  let ?stfinal = "compact_fold n ns cid adj"
  obtain acc sp po where P: "?stfinal = (acc,sp,po)" by (cases ?stfinal rule: prod_cases3)
  have SS: "wpub_compact TYPE('l) n ns cid ?A \<le> SPECT (emb ?P
    (lift_acost ((0+((n+1)+((n+1)+(1+((?cost+1)+(0+0)))))) *m Kpc)))"
    unfolding wpub_compact_def
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    apply (simp only: P prod.case mop_free_def nres_bind_left_identity)
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    by (rule spec_retK[where n=0]) (simp add: tcompact(1) P)
  have Z: "?cost \<le> sum_list (map (\<lambda>i. 2 * (9 * ?sz i+3)) ?I)"
    by (rule sum_list_mono) simp
  have Z': "sum_list (map (\<lambda>i. 2 * (9 * ?sz i+3)) ?I)
      = 2 * sum_list (map (\<lambda>i. 9 * ?sz i+3) ?I)"
    by (simp only: sum_list_const_mult)
  have ar: "x \<le> 2 * y \<Longrightarrow> 0+((a+1)+((a+1)+(1+((x+1)+(0+0))))) \<le> (2*a+3+y)*2"
    for x y a :: nat by presburger
  have T: "0+((n+1)+((n+1)+(1+((?cost+1)+(0+0))))) \<le> ttime (tcompact n ns cid adj) * 2"
    unfolding wpc_tcompact_time by (rule ar[OF Z[unfolded Z']])
  show ?thesis unfolding simr_def costmult_assoc
    by (rule spec_moreK[OF SS T])
qed

lemmas wpub_compact_llvm =
  llvm_costed_refinement[OF wpub_compact_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_compact_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  wpub_cid_simr wpub_cid_llvm wfR2_Kpub_cid wpc_edge_spec wpc_row_loop
  wpub_compact_simr wpub_compact_llvm wfR2_Kpc

end
