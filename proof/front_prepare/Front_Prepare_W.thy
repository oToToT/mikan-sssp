section \<open>The reachable component in discovery order\<close>
theory Front_Prepare_W
  imports "Mikan_Front_DFS.Front_DFS_W"
begin
hide_const (open) Correctness.cost

section \<open>The public preparation stage\<close>

text \<open>The unweighted adjacency and finish order are not needed by the
  compact graph. Return the already-forward discovery vector and its
  marks with the owned weighted adjacency.\<close>

definition wpub_adj_dispose_at :: "nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list,ecost) nrest" where
  "wpub_adj_dispose_at i rows = doN {
     (row,rows) \<leftarrow> mop_oarray_extract rows i;
     vforget row;
     RETURN rows }"

definition wpub_adj_dispose :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (unit,ecost) nrest" where
  "wpub_adj_dispose TY n rows = doN {
     rows \<leftarrow> wfor TY 0 n wpub_adj_dispose_at rows;
     mop_oarray_free rows }"

definition wpub_prepare :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (nat list \<times> bool list \<times> (nat \<times> int) list option list,ecost) nrest" where
  "wpub_prepare TY n m src A = doN {
     (adj,adjw) \<leftarrow> wpub_buckets TY n m A;
     (adj,seen,ord,mk) \<leftarrow> wpub_dfs TY n src adj;
     wpub_adj_dispose TY n adj;
     vforget ord;
     RETURN (seen,mk,adjw) }"

sepref_register wpub_adj_dispose_at "wpub_adj_dispose TYPE('l::len2)" "wpub_prepare TYPE('l::len2)"

sepref_def wpub_adj_dispose_impl is "uncurry (PR_CONST (wpub_adj_dispose TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wpub_adj_dispose_def wpub_adj_dispose_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_prepare_impl is "uncurry3 (PR_CONST (wpub_prepare TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a
      vs_assn TYPE('l) \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a eoarray_assn (darc_assn TYPE('l))"
  unfolding PR_CONST_def wpub_prepare_def by sepref

lemma wpub_vforget_ret: "vforget x = RETURNT ()"
  unfolding vforget_def RETURNT_def by (auto simp: emb'_def fun_eq_iff)

lemma wpub_adj_dispose_body_spec:
  assumes i: "i < length rows" "rows ! i \<noteq> None"
  shows "wpub_adj_dispose_at i rows \<le> SPECT (emb (\<lambda>r. r = rows[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wpub_adj_dispose_at_def
  by (rule spec_bind[OF extract_spec[OF i], where C = 0, simplified])
    (simp add: wpub_vforget_ret ret_spec)

lemma wpub_adj_dispose_spec:
  assumes n: "n = length rows" "n < max_snat LENGTH('l::len2)"
  shows "wpub_adj_dispose TYPE('l) n (map Some rows) \<le> SPECT
      (emb (\<lambda>r. r = ()) (lift_acost ((n + 1) *m Kdown_free)))"
proof -
  let ?xs = "map Some rows"
  let ?I = "\<lambda>i r. r = replicate i None @ drop i ?xs"
  let ?K = Kdown_free
  have W: "wfor TYPE('l) 0 n wpub_adj_dispose_at ?xs \<le> SPECT
    (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I = ?I and C = "\<lambda>_. mop_array_nth_cost"])
    show "?I 0 ?xs" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m ?K"
      unfolding Kdown_free_def costmult_one by (subst add.commute, rule acost_le_add_left)
    show "for_exit_cost \<le> ?K" unfolding Kdown_free_def by (rule acost_le_add_left)
  next
    fix i r assume i: "0 \<le> i" "i < n" and r: "?I i r"
    have ix: "i < length ?xs" using i n by simp
    note E = rnone_step[OF ix]
    have a: "i < length r" "r ! i \<noteq> None" using r E ix by simp_all
    show "wpub_adj_dispose_at i r \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wpub_adj_dispose_body_spec[OF a]]) (simp only: r E)
  qed
  have empty: "set (replicate n None @ drop n ?xs) \<subseteq> {None}" using n by (simp add: set_replicate_conv_if)
  have F: "wfor TYPE('l) 0 n wpub_adj_dispose_at ?xs \<le> SPECT
    (emb (?I n) (lift_acost ((n + 1) *m ?K)))"
    using W by (simp add: sum_list_triv)
  show ?thesis unfolding wpub_adj_dispose_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF F], hypsubst)
     apply (rule oarray_free_K[OF empty])
    by simp
qed

definition tpub_prepare :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> (nat list \<times> bool list \<times> (nat \<times> int) list list) tick" where
  "tpub_prepare n A src = do {
     bs \<leftarrow> tpub_buckets n A;
     d \<leftarrow> tdfs (fst bs) n src;
     ns \<leftarrow> trev 2 (fst (snd (fst d))) [];
     tret (ns,snd d,snd bs) }"

definition wpub_prepare_rel where
  "wpub_prepare_rel q r \<longleftrightarrow> (case r of (ns,mk,adjw) \<Rightarrow> q = (ns,mk,map Some adjw))"

definition Kpub_prep_component :: "(char list,nat) acost" where
  "Kpub_prep_component = (2 *m Kpub_bucket) + (Kpd + Kdown_free)"

lemma Kpub_prep_components:
  "2 *m Kpub_bucket \<le> Kpub_prep_component" "Kpd \<le> Kpub_prep_component" "Kdown_free \<le> Kpub_prep_component"
  unfolding Kpub_prep_component_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kpub_prep :: "(char list,nat) acost" where
  "Kpub_prep = 2 *m Kpub_prep_component"

lemma wfR2_Kpub_prep: "wfR2 Kpub_prep"
  unfolding Kpub_prep_def Kpub_prep_component_def
  by (simp add: wfR2_costmult wfR2_Kpub_bucket wfR2_Kpd wfR2_Kdown_free)

lemma wpub_prepare_simr:
  assumes V: "valid_unbounded_input n A src" and m: "m = length A"
    and fit: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)"
  shows "simr wpub_prepare_rel Kpub_prep (tpub_prepare n A src)
    (wpub_prepare TYPE('l) n m src A)"
proof -
  let ?B = "tpub_buckets n A"
  let ?adj = "wpub_adj n A"
  let ?adjw = "tval (tbucket fst (\<lambda>(_,v,z). (v,z)) n A)"
  let ?D = "tdfs ?adj n src"
  let ?R = "trev 2 (fst (snd (fst (tval ?D)))) []"
  let ?P = "tpub_prepare n A src"
  let ?K = Kpub_prep_component
  let ?E = "\<lambda>r. wpub_prepare_rel r (tval ?P)"
  have w1: "n < max_snat LENGTH('l)" using fit by presburger
  have w2: "m < max_snat LENGTH('l)" using fit unfolding m by presburger
  have w3: "2 * m + 1 < max_snat LENGTH('l)" using fit unfolding m by presburger
  note w = w1 w2 w3
  have B: "wpub_buckets TYPE('l) n m A \<le> SPECT
      (emb (\<lambda>r. r = (map Some ?adj,map Some ?adjw)) (lift_acost (ttime ?B *m ?K)))"
    using simr_mono[OF wpub_buckets_simr[OF w(1) m w(2,3) V] Kpub_prep_components(1)]
    unfolding simr_def tpub_buckets_def wpub_buckets_rel_def tick_simps
    by (simp add: prod_eq_iff)
  obtain evs seen ord mk where D0: "tval ?D = ((evs,seen,ord),mk)" by (cases "tval ?D") (auto split: prod.splits)
  note DD = simr_mono[OF wpub_dfs_public_simr[OF V fit] Kpub_prep_components(2),
    unfolded simr_def D0 wpub_dfs_result_def prod.case]
  have D: "wpub_dfs TYPE('l) n src (map Some ?adj) \<le> SPECT
      (emb (\<lambda>r. r = (map Some ?adj,rev seen,rev ord,mk)) (lift_acost (ttime ?D *m ?K)))"
    by (rule spec_postK[OF DD]) blast
  have G: "wpub_adj_dispose TYPE('l) n (map Some ?adj) \<le> SPECT
      (emb (\<lambda>r. r = ()) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF wpub_adj_dispose_spec[OF wpub_adj_valid(2)[OF V, symmetric] w(1)]
      costmult_mono_right[OF Kpub_prep_components(3)]])
  have Val: "tval ?P = (rev seen,mk,?adjw)"
    unfolding tpub_prepare_def tpub_buckets_def
    by (simp only: tick_simps D0 trev_eq fst_conv snd_conv prod.case append_Nil2)
  have Ti: "ttime ?P = ttime ?B + (ttime ?D + ttime ?R)"
    unfolding tpub_prepare_def tpub_buckets_def by (simp only: tick_simps fst_conv snd_conv add_0_right)
  have c: "n + 1 \<le> ttime ?B" unfolding tpub_buckets_def tbucket_def tick_simps by simp
  have price: "ttime ?B + (ttime ?D + ((n+1) + (0+0))) \<le> ttime ?P * 2"
    using c unfolding Ti by presburger
  show ?thesis unfolding simr_def Kpub_prep_def costmult_assoc wpub_prepare_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF B], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF D], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF G])
     apply (rule spec_bindK[OF vforget_K])
     apply (rule spec_retK[where n=0])
     apply (simp only: Val wpub_prepare_rel_def prod.case)
    by (rule price)
qed

lemmas wpub_prepare_llvm =
  llvm_costed_refinement[OF wpub_prepare_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_prepare_simr[unfolded simr_def]]

lemma tpub_prepare_bind:
  fixes f :: "nat list \<Rightarrow> bool list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> 'a tick"
    and n src :: nat and A :: "arc list"
  defines "q \<equiv> (do {
      a \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      b \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A;
      d \<leftarrow> tdfs a n src;
      ns \<leftarrow> trev 2 (fst (snd (fst d))) [];
      f ns (snd d) b })"
  shows "tval (tbind (tpub_prepare n A src) (\<lambda>(ns,mk,adjw). f ns mk adjw)) = tval q"
    "ttime (tbind (tpub_prepare n A src) (\<lambda>(ns,mk,adjw). f ns mk adjw)) = ttime q"
  unfolding tpub_prepare_def tpub_buckets_def q_def
  by (simp_all only: tick_simps prod.case fst_conv snd_conv add_0_right add.assoc)

lemmas [public_word_checks] =
  wpub_adj_dispose_spec wfR2_Kpub_prep wpub_prepare_simr wpub_prepare_llvm tpub_prepare_bind

section \<open>Properties of the reachable public prefix\<close>

lemma tpub_prepare_ready:
  fixes A :: "arc list"
  assumes V: "valid_unbounded_input n A src"
  obtains ns mk adjw where
    "tval (tpub_prepare n A src) = (ns,mk,adjw)"
    "unbounded_compaction n A src ns"
    "0 < length ns" "length ns \<le> n" "distinct ns"
    "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    "length mk = n" "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    "length adjw = n"
    "\<And>u. u < n \<Longrightarrow> adjw ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adjw ! (ns ! i)) \<Longrightarrow> fst p < n"
    "sum_list (map length adjw) = length A"
    "\<exists>ord. dfs_data.dfs A src = Some ([],rev ns,ord)"
    "ttime (tpub_prepare n A src) \<le> 19 * n + 28 * length A + 20"
proof -
  let ?f = "(\<lambda>(_,v,z). (v,z)) :: arc \<Rightarrow> nat \<times> int"
  let ?adj = "bucket fst (\<lambda>(_,v,_). v) n A"
  let ?adjw = "bucket fst ?f n A"
  have ends: "fst x < n" "fst (snd x) < n" if "x \<in> set A" for x
    using wpub_input_ends(2)[OF V that] by blast+
  interpret G: input_graph n A src
    by (rule input_graph.intro[OF V])
  have adj: "length ?adj = n" "\<And>u. u < n \<Longrightarrow> ?adj ! u = G.heads u"
    by (simp_all add: bucket_length bucket_nth[OF ends(1)] dfs_data.heads_def filter_map comp_def case_prod_unfold)
  obtain seen ord mk where D: "G.dfs = Some ([],seen,ord)" "G.dfs_inv ([],seen,ord)"
    "tval (tdfs ?adj n src) = (([],seen,ord),mk)" "length mk = n"
    "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set seen"
    "ttime (tdfs ?adj n src) \<le> 15 * n + 14 * length A + 13"
    by (rule G.tdfs_spec[OF adj]) blast+
  let ?ns = "rev seen"
  note g = G.dfs_reachable[OF D(2)]
  have C: "unbounded_compaction n A src ?ns"
    by (rule unbounded_compaction.intro[OF G.input_graph_axioms], rule unbounded_compaction_axioms.intro)
       (use g in \<open>simp_all add: rev_nth last_conv_nth\<close>)
  have range: "v < n" if "v \<in> set ?ns" for v using D(2) that by (auto simp: G.dfs_inv_def)
  have dst: "distinct ?ns" and ne: "0 < length ?ns" using g by (simp_all)
  have len: "length ?ns \<le> n"
  proof -
    have "length ?ns = card (set ?ns)" by (rule distinct_card[OF dst, symmetric])
    also have "\<dots> \<le> card {..<n}" by (rule card_mono) (use range in auto)
    finally show ?thesis by simp
  qed
  have val: "tval (tpub_prepare n A src) = (?ns,mk,?adjw)"
    unfolding tpub_prepare_def tpub_buckets_def
    by (simp only: tick_simps tbucket(1) fst_conv snd_conv D(3) trev_eq append_Nil2)
  have marks: "mk ! v \<longleftrightarrow> v \<in> set ?ns" if "v < n" for v using D(5)[OF that] by simp
  have lw: "length ?adjw = n" by (rule bucket_length)
  have row: "?adjw ! u = map ?f (filter (\<lambda>a. fst a = u) A)" if "u<n" for u by (rule bucket_nth[OF ends(1) that])
  have head: "fst p < n" if i: "i < length ?ns" and p: "p \<in> set (?adjw ! (?ns ! i))" for i p
  proof -
    have v: "?ns ! i < n" by (rule range[OF nth_mem[OF i]])
    obtain x where x: "x \<in> set A" "p = (fst (snd x), snd (snd x))"
      using p unfolding row[OF v] by (auto split: prod.splits)
    show ?thesis using ends(2)[OF x(1)] unfolding x(2) by simp
  qed
  have Ml: "map (\<lambda>v. length (?adjw ! v)) [0..<n] = map length ?adjw"
    using map_nth_comp[of length ?adjw] unfolding lw .
  have S: "(\<Sum>v\<in> set [0..<n]. length (?adjw ! v)) =
      sum_list (map (\<lambda>v. length (?adjw ! v)) [0..<n])"
    by (rule sum_list_distinct_conv_sum_set[symmetric]) simp
  have U: "set [0..<n] = {..<n}" by (simp add: lessThan_atLeast0)
  have cp: "(\<Sum>v<n. length (?adjw ! v)) = sum_list (map length ?adjw)"
    by (rule S[unfolded U Ml])
  have "(\<Sum>v<n. length (?adjw ! v)) = (\<Sum>v<n. length (filter (\<lambda>a. fst a = v) A))"
  proof (rule sum.cong[OF refl])
    fix v assume "v \<in> {..<n}"
    then have Vn: "v<n" by simp
    show "length (?adjw ! v) = length (filter (\<lambda>a. fst a = v) A)"
      unfolding row[OF Vn] length_map ..
  qed
  also have "\<dots> = length A" by (rule bucket_count[OF ends(1)])
  finally have count: "sum_list (map length ?adjw) = length A" unfolding cp .
  have dfs: "\<exists>ord. dfs_data.dfs A src = Some ([],rev ?ns,ord)" using D(1) by simp
  have T: "ttime (tpub_prepare n A src) \<le> 19 * n + 28 * length A + 20"
    unfolding tpub_prepare_def tpub_buckets_def
    by (simp only: tick_simps tbucket(1) fst_conv snd_conv D(3) trev_eq;
        use tbucket(2)[of fst "\<lambda>(_,v,z). v" n A] tbucket(2)[of fst ?f n A]
          D(6) len[unfolded length_rev] in presburger)
  show thesis by (rule that[OF val C ne len dst range D(4) marks lw row head count dfs T])
qed

lemmas [public_word_checks] =
  tpub_prepare_ready

definition wpub_condense :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wpc_rows
    \<Rightarrow> (wpc_rows \<times> nat \<times> nat list \<times> nat \<times> arc list,ecost) nrest" where
  "wpub_condense TY n ns adj = doN {
    (k,cid) \<leftarrow> wpub_cid TY n ns;
    (adj,m,C) \<leftarrow> wpub_compact TY n ns cid adj;
    RETURN (adj,k,cid,m,C) }"

sepref_register "wpub_condense TYPE('l::len2)"

sepref_def wpub_condense_impl is "uncurry2 (PR_CONST (wpub_condense TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (wpc_rows_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wpc_rows_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a cpnat_assn TYPE('l)
      \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wpub_condense_def by sepref

definition tpub_condense :: "nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (nat list \<times> wpc_state) tick" where
  "tpub_condense n ns adj = do {
     cid \<leftarrow> tcid n ns;
     st \<leftarrow> tcompact n ns cid adj;
     tret (cid,st) }"

abbreviation "wpub_condense_result ns adj r p \<equiv> r = (map Some adj,length ns,fst p,length (fst (snd p)),fst (snd p))"

definition Kpub_condense :: "(char list,nat) acost" where "Kpub_condense = Kpub_cid + 2 *m Kpc"

lemma wfR2_Kpub_condense: "wfR2 Kpub_condense"
  unfolding Kpub_condense_def by (simp add: wfR2_Kpub_cid wfR2_Kpc wfR2_costmult)

lemma wpub_cid_len: "length (tval (tcid n ns)) = n"
proof -
  have "length (fold (\<lambda>i a. a[ns ! i := i]) js c) = length c" for js c
    by (induction js arbitrary: c) simp_all
  then show ?thesis by (simp only: tcid(1) length_replicate)
qed

lemma wpub_condense_simr:
  assumes U: "\<And>u. u \<in> set ns \<Longrightarrow> u < n" and A: "length adj = n"
    and V: "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and k: "length ns < max_snat LENGTH('l::len2)"
    and W: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
  shows "simr (wpub_condense_result ns adj) Kpub_condense
     (tpub_condense n ns adj) (wpub_condense TYPE('l) n ns (map Some adj))"
proof -
  let ?ci = "tval (tcid n ns)"
  let ?c = "tcompact n ns ?ci adj"
  let ?f = "fst (tval ?c)"
  let ?P = "\<lambda>r. r = (map Some adj,length ns,?ci,length ?f,?f)"
  let ?K = Kpub_condense
  have U': "\<And>u. u \<in> set ns \<Longrightarrow> u < length adj" unfolding A by (rule U)
  have K: "Kpub_cid \<le> ?K" "2 *m Kpc \<le> ?K"
    unfolding Kpub_condense_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have II: "simr (\<lambda>r p. r = (length ns,p)) Kpub_cid (tcid n ns) (wpub_cid TYPE('l) n ns)"
    by (rule wpub_cid_simr[OF _ k]) (erule U)
  have CC: "simr (\<lambda>r p. r = (map Some adj,length (fst p),fst p)) (2 *m Kpc)
       ?c (wpub_compact TYPE('l) n ns ?ci (map Some adj))"
    by (rule wpub_compact_simr[OF _ _ wpub_cid_len k W]) (blast intro: U', blast intro: V)
  note I = simr_mono[OF II K(1), unfolded simr_def]
  note C = simr_mono[OF CC K(2), unfolded simr_def]
  have S: "wpub_condense TYPE('l) n ns (map Some adj) \<le> SPECT
      (emb ?P (lift_acost ((ttime (tcid n ns) + (ttime ?c+0)) *m ?K)))"
    unfolding wpub_condense_def
    apply (rule spec_bindK[OF I], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF C], hypsubst)
    apply (simp only: prod.case)
    by (rule spec_retK[where n=0]) (rule refl)
  show ?thesis using S unfolding simr_def tpub_condense_def by (simp only: tick_simps fst_conv snd_conv add_0)
qed

lemmas wpub_condense_llvm =
  llvm_costed_refinement[OF wpub_condense_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_condense_simr[unfolded simr_def]]

lemma wpub_condense_ready:
  assumes V: "valid_unbounded_input n A src" and P: "tval (tpub_prepare n A src) = (ns,mk,adj)"
    and W: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)"
  shows "simr (wpub_condense_result ns adj) Kpub_condense (tpub_condense n ns adj)
    (wpub_condense TYPE('l) n ns (map Some adj))"
proof -
  obtain ns' mk' adj' where H:
    "tval (tpub_prepare n A src) = (ns',mk',adj')" "length ns' \<le> n" "distinct ns'"
    "\<And>v. v \<in> set ns' \<Longrightarrow> v < n" "length adj' = n"
    "\<And>u. u < n \<Longrightarrow> adj' ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    "\<And>i p. i < length ns' \<Longrightarrow> p \<in> set (adj' ! (ns' ! i)) \<Longrightarrow> fst p < n"
    by (rule tpub_prepare_ready[OF V], rule that, assumption+)
  have E: "ns' = ns" "adj' = adj" using P H(1) by simp_all
  note D = H(2-7)[unfolded E]
  have row: "length (adj ! u) = length (filter (\<lambda>a. fst a = u) A)" if "u \<in> set ns" for u
    using D(5)[OF D(3)[OF that]] by simp
  have "map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns] = map (\<lambda>u. length (adj ! u)) ns"
    by (rule map_nth_comp)
  also have "\<dots> = map (\<lambda>u. length (filter (\<lambda>a. fst a = u) A)) ns" by (rule map_cong[OF refl row])
  finally have len: "sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) \<le> length A"
    using bucket_count_distinct[OF D(2), where kf=fst and xs=A] by simp
  have ar: "u \<le> n \<Longrightarrow> u \<le> 2*(m+2*n)+1" for u n m :: nat
    unfolding mult_2 by (rule order.trans[OF _ le_add1], rule order.trans[OF _ le_add1],
      rule order.trans[OF _ le_add2], rule order.trans[OF _ le_add1], assumption)
  have k: "length ns < max_snat LENGTH('l)" by (rule le_less_trans[OF ar[OF D(1)] W])
  have fit: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
    by (rule le_less_trans[OF add_right_mono[OF mult_le_mono2[OF le_trans[OF len _]]] W]) simp
  show ?thesis by (rule wpub_condense_simr[OF _ D(4) _ k fit]) (blast intro: D(3), blast intro: D(6))
qed

lemmas wpub_condense_ready_llvm =
  llvm_costed_refinement[OF wpub_condense_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_condense_ready[unfolded simr_def]]

lemmas [public_word_checks] =
  wpub_condense_simr wpub_condense_llvm
  wpub_condense_ready wpub_condense_ready_llvm wfR2_Kpub_condense

lemma tpub_condense_bind:
  fixes F :: "nat list \<Rightarrow> wpc_state \<Rightarrow> 'a::mag tick" and n :: nat and ns :: "nat list" and adj :: "(nat \<times> int) list list"
  defines "x \<equiv> do { p \<leftarrow> tpub_condense n ns adj; F (fst p) (snd p) }"
    and "y \<equiv> do { cid \<leftarrow> tcid n ns; st \<leftarrow> tcompact n ns cid adj; F cid st }"
  shows "tval x = tval y" "ttime x = ttime y"
  unfolding x_def y_def tpub_condense_def by (simp_all add: tick_simps add.assoc)

lemma tpub_condense_core_ready:
  assumes C: "unbounded_compaction n A src ns"
    and D: "distinct ns"
    and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and Adj: "\<And>u. u < n \<Longrightarrow> adj ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
  defines "out \<equiv> tval (tpub_condense n ns adj)"
  shows "fst out = tval (tcid n ns)" "length (fst out) = n"
    "\<And>i. i < length ns \<Longrightarrow> fst out ! (ns ! i) = i"
    "fst (snd out) = weighted_records A ns"
proof -
  interpret C: unbounded_compaction n A src ns by (rule C)
  let ?ci = "tval (tcid n ns)"
  have O: "out = (?ci, compact_fold n ns ?ci adj)"
    unfolding out_def tpub_condense_def by (simp only: tick_simps tcompact(1))
  have q: "?ci ! (ns ! j) = j" if "j < length ns" for j
    unfolding tcid(1) by (rule cid_nth[OF D R that])
  show "fst out = ?ci" "length (fst out) = n" using O wpub_cid_len[of n ns] by simp_all
  show "\<And>i. i < length ns \<Longrightarrow> fst out ! (ns ! i) = i" by (simp only: O fst_conv q)
  show "fst (snd out) = weighted_records A ns" unfolding O snd_conv
    by (rule C.weighted_records_ram) (blast intro: Adj, erule q, erule R)
qed

lemmas [public_word_checks] =
  tpub_condense_bind tpub_condense_core_ready

end
