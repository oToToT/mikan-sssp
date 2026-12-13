section \<open>A mark array and a stack for search in input order\<close>
theory Front_DFS_W
  imports "Mikan_Front_Edges.Front_Edges_W"
begin
hide_const (open) Correctness.cost

lemma map_nth_comp: "map (\<lambda>i. f (xs ! i)) [0..<length xs] = map f xs"
  by (rule nth_equalityI) simp_all

section \<open>Original-order DFS on the owned public adjacency\<close>

type_synonym wpd_events = "(nat \<times> nat) list"
type_synonym wpd_state = "nat list option list \<times> wpd_events \<times> nat list \<times> nat list \<times> bool list"
type_synonym wpd_output = "nat list option list \<times> nat list \<times> nat list \<times> bool list"

abbreviation "wpd_state_assn TY \<equiv> bk_assn TY \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a vs_assn TY
    \<times>\<^sub>a vs_assn TY \<times>\<^sub>a array_assn bool1_assn"
abbreviation "wpd_output_assn TY \<equiv> bk_assn TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a array_assn bool1_assn"

definition wpd_push_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
     wpd_events \<Rightarrow> (wpd_events,ecost) nrest" where
  "wpd_push_at TY row r i evs = doN {
      ASSERT (i < r);
      j \<leftarrow> SPECc2 ''sub'' (-) r i;
      ASSERT (1 \<le> j);
      k \<leftarrow> SPECc2 ''sub'' (-) j 1;
      u \<leftarrow> mop_dnth row k;
      ASSERT (length evs + length evs + 1 < max_snat LENGTH('l));
      mop_dpush evs (0,u) }"

definition wpd_push :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> wpd_events \<Rightarrow> (wpd_events,ecost) nrest" where
  "wpd_push TY row evs = doN {
      r \<leftarrow> mop_dlen row;
      wfor TY 0 r (wpd_push_at TY row r) evs }"

definition wpd_open :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wpd_state \<Rightarrow> (wpd_state,ecost) nrest" where
  "wpd_open TY v st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow> doN {
      (row,adj) \<leftarrow> mop_oarray_extract adj v;
      ASSERT (length evs + length evs + 1 < max_snat LENGTH('l));
      evs \<leftarrow> mop_dpush evs (1,v);
      evs \<leftarrow> wpd_push TY row evs;
      adj \<leftarrow> mop_oarray_upd adj v row;
      ASSERT (length seen + length seen + 1 < max_snat LENGTH('l));
      seen \<leftarrow> mop_dpush seen v;
      mk \<leftarrow> mop_array_upd mk v True;
      RETURN (adj,evs,seen,ord,mk) })"

definition wpd_guard :: "wpd_state \<Rightarrow> (bool,ecost) nrest" where
  "wpd_guard st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow> doN {
      k \<leftarrow> mop_dlen evs;
      SPECc2 ''icmp_slt'' (<) 0 k })"

definition wpd_step :: "'l::len2 itself \<Rightarrow> wpd_state \<Rightarrow> (wpd_state,ecost) nrest" where
  "wpd_step TY st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow> doN {
      (tg,v) \<leftarrow> mop_dlast evs;
      evs \<leftarrow> mop_dpop evs;
      finish \<leftarrow> SPECc2 ''icmp_eq'' (=) tg 1;
      MIf finish (doN {
        ASSERT (length ord + length ord + 1 < max_snat LENGTH('l));
        ord \<leftarrow> mop_dpush ord v;
        RETURN (adj,evs,seen,ord,mk) })
      (doN {
        visited \<leftarrow> mop_array_nth mk v;
        MIf visited (RETURN (adj,evs,seen,ord,mk))
          (wpd_open TY v (adj,evs,seen,ord,mk)) }) })"

definition wpd_start :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (wpd_state,ecost) nrest" where
  "wpd_start TY n src adj = doN {
      evs \<leftarrow> mop_dempty (wpair_assn TY) TY;
      seen \<leftarrow> mop_dempty (snat_assn' TY) TY;
      ord \<leftarrow> mop_dempty (snat_assn' TY) TY;
      mk \<leftarrow> mop_array_new bool1_assn False n;
      wpd_open TY src (adj,evs,seen,ord,mk) }"

definition wpub_dfs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (wpd_output,ecost) nrest" where
  "wpub_dfs TY n src adj = doN {
      st \<leftarrow> wpd_start TY n src adj;
      (adj,evs,seen,ord,mk) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) wpd_guard (wpd_step TY) st;
      wforget evs;
      RETURN (adj,seen,ord,mk) }"

sepref_register "wpd_push_at TYPE('l::len2)" "wpd_push TYPE('l::len2)" "wpd_open TYPE('l::len2)" "wpd_step TYPE('l::len2)"
  "wpd_start TYPE('l::len2)" "wpub_dfs TYPE('l::len2)"

sepref_def wpd_push_at_impl is "uncurry3 (PR_CONST (wpd_push_at TYPE('l::len2)))"
  :: "(vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wpd_push_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_push_impl is "uncurry (PR_CONST (wpd_push TYPE('l::len2)))"
  :: "(vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wpd_push_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_open_impl is "uncurry (PR_CONST (wpd_open TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wpd_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpd_state_assn TYPE('l)"
  unfolding PR_CONST_def wpd_open_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_step_impl is "PR_CONST (wpd_step TYPE('l::len2))"
  :: "(wpd_state_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a wpd_state_assn TYPE('l)"
  unfolding PR_CONST_def wpd_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_start_impl is "uncurry2 (PR_CONST (wpd_start TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpd_state_assn TYPE('l)"
  unfolding PR_CONST_def wpd_start_def by sepref

sepref_def wpub_dfs_impl is "uncurry2 (PR_CONST (wpub_dfs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpd_output_assn TYPE('l)"
  unfolding PR_CONST_def wpub_dfs_def wpd_guard_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

section \<open>DFS order, loop termination, and stack occupancy\<close>

type_synonym pd_state = "dfs_state \<times> bool list"

definition wpd_valid where
  "wpd_valid adj \<longleftrightarrow> (\<forall>v<length adj. \<forall>u\<in>set (adj ! v). u < length adj)"

definition wpd_ok :: "nat list list \<Rightarrow> pd_state \<Rightarrow> bool" where
  "wpd_ok adj s \<longleftrightarrow>
    length (snd s) = length adj \<and> (\<forall>e\<in>set (fst (fst s)). ev_vertex e < length adj)"

definition wpd_left :: "nat list list \<Rightarrow> bool list \<Rightarrow> nat" where
  "wpd_left adj mk = (\<Sum>v\<in>{v. v<length adj \<and> \<not> mk ! v}. length (adj ! v) + 2)"

definition wpd_amount :: "nat list list \<Rightarrow> pd_state \<Rightarrow> nat" where
  "wpd_amount adj s = (case s of ((evs,seen,ord),mk) \<Rightarrow>
     length evs + length seen + length ord + wpd_left adj mk)"

definition wpd_work :: "nat list list \<Rightarrow> pd_state \<Rightarrow> nat" where
  "wpd_work adj s = length (fst (fst s)) + wpd_left adj (snd s)"

definition wpd_grow :: "nat list list \<Rightarrow> nat \<Rightarrow> pd_state \<Rightarrow> pd_state" where
  "wpd_grow adj v s = (case s of ((evs,seen,ord),mk) \<Rightarrow>
     ((map Discover (adj ! v) @ Finish v # evs, v # seen,ord),mk[v:=True]))"

definition wpd_initial :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> pd_state" where
  "wpd_initial adj n src = wpd_grow adj src (([],[],[]),replicate n False)"

lemma wpd_left_remove:
  assumes mk: "length mk = length adj" and v: "v < length adj" "\<not> mk ! v"
  shows "wpd_left adj mk = (length (adj ! v) + 2) + wpd_left adj (mk[v:=True])"
proof -
  let ?U = "{u. u < length adj \<and> \<not> mk ! u}"
  have E: "{u. u < length adj \<and> \<not> (mk[v:=True]) ! u} = ?U - {v}"
    using mk v by (auto simp: nth_list_update)
  show ?thesis unfolding wpd_left_def E
    by (rule sum.remove[OF _ _]) (use v in auto)
qed

lemma wpd_left_sum:
  assumes L: "length mk = length adj"
  shows "wpd_left adj mk \<le> sum_list (map length adj) + 2 * length adj"
proof -
  let ?n = "length adj"
  have "wpd_left adj mk \<le> (\<Sum>v<?n. length (adj ! v) + 2)"
    unfolding wpd_left_def by (rule sum_mono2) auto
  also have "\<dots> = (\<Sum>v<?n. length (adj ! v)) + 2 * ?n"
    by (subst sum.distrib) simp
  also have "(\<Sum>v<?n. length (adj ! v)) + 2 * ?n = sum_list (map length adj) + 2 * ?n"
  proof -
    have "(\<Sum>v\<in>set [0..<?n]. length (adj ! v)) = sum_list (map (\<lambda>v. length (adj ! v)) [0..<?n])"
      by (rule sum_list_distinct_conv_sum_set[symmetric]) simp
    then show ?thesis by (simp add: map_nth_comp lessThan_atLeast0)
  qed
  finally show ?thesis .
qed

lemma wpd_grow_ok:
  assumes V: "wpd_valid adj" and X: "wpd_ok adj s" and v: "v < length adj" "\<not> snd s ! v"
  shows "wpd_ok adj (wpd_grow adj v s)"
    "wpd_amount adj (wpd_grow adj v s) = wpd_amount adj s"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  have L: "length mk = length adj" using X by (simp add: S wpd_ok_def)
  have M: "\<not> mk ! v" using v(2) by (simp add: S)
  note R = wpd_left_remove[OF L v(1) M]
  show "wpd_ok adj (wpd_grow adj v s)"
    using V X v(1) unfolding S wpd_valid_def wpd_ok_def wpd_grow_def by auto
  show "wpd_amount adj (wpd_grow adj v s) = wpd_amount adj s"
    unfolding S wpd_grow_def wpd_amount_def prod.case
    using R by (simp add: add_ac)
qed

lemma wpd_initial_ok:
  assumes V: "wpd_valid adj" and n: "n = length adj" and src: "src < n"
  shows "wpd_ok adj (wpd_initial adj n src)"
    "wpd_amount adj (wpd_initial adj n src) \<le> sum_list (map length adj) + 2 * n"
proof -
  let ?s = "(([],[],[]),replicate n False)"
  have I: "wpd_ok adj ?s" unfolding wpd_ok_def n by simp
  have S: "src < length adj" "\<not> snd ?s ! src" using n src by simp_all
  show "wpd_ok adj (wpd_initial adj n src)" unfolding wpd_initial_def by (rule wpd_grow_ok(1)[OF V I S])
  have E: "wpd_amount adj (wpd_initial adj n src) = wpd_amount adj ?s"
    unfolding wpd_initial_def by (rule wpd_grow_ok(2)[OF V I S])
  show "wpd_amount adj (wpd_initial adj n src) \<le> sum_list (map length adj) + 2 * n"
    unfolding E
    using wpd_left_sum[of "replicate n False" adj] n by (simp add: wpd_amount_def)
qed

lemma wpd_step_ok:
  assumes V: "wpd_valid adj" and X: "wpd_ok adj s" and N: "fst (fst s) \<noteq> []"
  shows "wpd_ok adj (rdfs_step adj s)"
    "wpd_amount adj (rdfs_step adj s) \<le> wpd_amount adj s"
    "wpd_work adj (rdfs_step adj s) < wpd_work adj s"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  obtain e xs where E: "es = e # xs" using N unfolding S fst_conv by (cases es) auto
  have A: "length mk = length adj" "\<forall>e\<in>set (e # xs). ev_vertex e < length adj"
    using X unfolding S E wpd_ok_def fst_conv snd_conv by blast+
  have P: "wpd_ok adj (rdfs_step adj s) \<and>
    wpd_amount adj (rdfs_step adj s) \<le> wpd_amount adj s \<and>
    wpd_work adj (rdfs_step adj s) < wpd_work adj s"
  proof (cases e)
    case (Finish v)
    then show ?thesis using A unfolding S E
      by (simp add: wpd_ok_def wpd_amount_def wpd_work_def add_ac)
  next
    case (Discover v)
    have v: "v < length adj" using A(2) Discover by simp
    show ?thesis
    proof (cases "mk ! v")
      case True
      then show ?thesis using A unfolding S E Discover
        by (simp add: wpd_ok_def wpd_amount_def wpd_work_def add_ac)
    next
      case False
      note R = wpd_left_remove[OF A(1) v False]
      have H: "\<forall>u\<in>set (adj ! v). u < length adj" using V v by (auto simp: wpd_valid_def)
      show ?thesis using A H v False R unfolding S E Discover
        by (auto simp: wpd_ok_def wpd_amount_def wpd_work_def add_ac)
    qed
  qed
  then show "wpd_ok adj (rdfs_step adj s)" "wpd_amount adj (rdfs_step adj s) \<le> wpd_amount adj s"
    "wpd_work adj (rdfs_step adj s) < wpd_work adj s" by blast+
qed

lemma wpd_runs:
  assumes V: "wpd_valid adj" and X: "wpd_ok adj s"
  shows "while_option (\<lambda>s. fst (fst s) \<noteq> []) (rdfs_step adj) s \<noteq> None"
  using measure_while_option_Some[where P="wpd_ok adj" and f="wpd_work adj" and s=s
      and b="\<lambda>s. fst (fst s) \<noteq> []" and c="rdfs_step adj"]
    X wpd_step_ok[OF V]
  by blast

lemma wpd_tdfs_counted:
  "tdfs adj n src = do {
      t \<leftarrow> step (2 * length (adj ! src) + n + 6) (wpd_initial adj n src);
      twhile 2 (\<lambda>s. fst (fst s) \<noteq> []) (tdfs_step adj) t }"
proof -
  have F: "tdfs_step adj = (\<lambda>s. step (rdfs_cost adj s) (rdfs_step adj s))"
    by (rule ext, rule tdfs_step)
  show ?thesis unfolding tdfs_def wpd_initial_def wpd_grow_def prod.case F by simp
qed

definition Kpd0 :: "(char list,nat) acost" where
  "Kpd0 = (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1) +
    (cost ''icmp_eq'' 1 + (cost ''if'' 1 + (cost ''sub'' 1 + ((cost ''sub'' 1 + mop_array_nth_cost) +
    (mop_array_nth_cost + (mop_array_upd_cost + (dpush_acost + (cost'_narray_new 0 +
    (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))))))))"

lemma Kpd0_parts:
  "cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> Kpd0"
  "cost ''icmp_eq'' 1 \<le> Kpd0" "cost ''if'' 1 \<le> Kpd0" "cost ''sub'' 1 \<le> Kpd0"
  "cost ''sub'' 1 + mop_array_nth_cost \<le> Kpd0" "mop_array_nth_cost \<le> Kpd0"
  "mop_array_upd_cost \<le> Kpd0" "dpush_acost \<le> Kpd0"
  "cost'_narray_new 0 \<le> Kpd0" "cost'_narray_new 1 \<le> Kpd0"
  "for_it_cost \<le> Kpd0" "for_exit_cost \<le> Kpd0"
  unfolding Kpd0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpd0: "wfR2 Kpd0"
  unfolding Kpd0_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wpd_dpush_K:
  "mop_dpush xs x \<le> SPECT (emb (\<lambda>r. r = xs @ [x]) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(8)]) (simp add: mop_dpush_def)

lemma wpd_dempty_K:
  "mop_dempty R TY \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(9)]) (simp add: mop_dempty_def)

lemma wpd_dlast_K:
  "xs \<noteq> [] \<Longrightarrow> mop_dlast xs \<le> SPECT (emb (\<lambda>r. r = last xs) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(5)]) (simp add: mop_dlast_def)

lemma wpd_dpop_K:
  "xs \<noteq> [] \<Longrightarrow> mop_dpop xs \<le> SPECT (emb (\<lambda>r. r = butlast xs) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(4)]) (simp add: mop_dpop_def)

lemma wpd_it_K: "a *m Kpd0 + for_it_cost \<le> (a+1) *m Kpd0"
  unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kpd0_parts(11)])

lemma wpd_push_at_spec:
  assumes r: "r = length row" "i < r" and fit: "length es + length es + 1 < max_snat LENGTH('l::len2)"
  shows "wpd_push_at TYPE('l) row r i es \<le> SPECT
    (emb (\<lambda>x. x = es @ [(0,row ! (r-i-1))]) (lift_acost (4 *m Kpd0)))"
proof -
  have k: "r-i-1 < length row" and j: "1 \<le> r-i" using r by simp_all
  have N: "mop_dnth row (r-i-1) \<le> SPECT
    (emb (\<lambda>x. x = row ! (r-i-1)) (lift_acost (1 *m Kpd0)))"
    by (rule spec_oneK[OF stack_nth_spec[OF k] Kpd0_parts(6)])
  show ?thesis unfolding wpd_push_at_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF r(2)])
     apply (rule spec_bindK[OF specc2_K[OF Kpd0_parts(4)]], hypsubst)
     apply (rule spec_assertK[OF j])
     apply (rule spec_bindK[OF specc2_K[OF Kpd0_parts(4)]], hypsubst)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_assertK[OF fit])
     apply (rule wpd_dpush_K)
    by simp
qed

lemma wpd_push_spec:
  assumes fit: "2 * (length es + length row) + 1 < max_snat LENGTH('l::len2)"
  shows "wpd_push TYPE('l) row es \<le> SPECT
    (emb (\<lambda>x. x = es @ map (Pair (0::nat)) (rev row)) (lift_acost ((5 * length row+1) *m Kpd0)))"
proof -
  let ?r = "length row"
  let ?I = "\<lambda>i x. x = es @ map (Pair (0::nat)) (rev (drop (?r-i) row))"
  have F: "?r < max_snat LENGTH('l)" using fit by presburger
  have L: "wfor TYPE('l) 0 ?r (wpd_push_at TYPE('l) row ?r) es \<le> SPECT
      (emb (?I ?r) (lift_acost ((sum_list (map (\<lambda>_. 5) [0..<?r]) + 1) *m Kpd0)))"
  proof (rule wfor_nrule[OF zero_le F, where I="?I" and C="\<lambda>_. 4 *m Kpd0"])
    show "?I 0 es" by simp
    show "wfR2 (4 *m Kpd0)" by (rule wfR2_costmult[OF wfR2_Kpd0])
    have X: "(4+1::nat) = 5" by simp
    show "(4 *m Kpd0) + for_it_cost \<le> 5 *m Kpd0" using wpd_it_K[of 4] unfolding X .
    show "for_exit_cost \<le> Kpd0" by (rule Kpd0_parts(12))
  next
    fix i xs assume i: "0 \<le> i" "i < ?r" and X: "?I i xs"
    let ?j = "?r-i-1"
    have j: "?j < ?r" "Suc ?j = ?r-i" "?r-Suc i = ?j" using i by simp_all
    have D: "drop (?r-Suc i) row = row ! ?j # drop (?r-i) row"
    proof -
      have "drop (?r-Suc i) row = drop ?j row" unfolding j(3) ..
      also have "drop ?j row = row ! ?j # drop (Suc ?j) row" by (rule Cons_nth_drop_Suc[OF j(1), symmetric])
      also have "drop (Suc ?j) row = drop (?r-i) row" unfolding j(2) ..
      finally show ?thesis .
    qed
    have W: "map (Pair (0::nat)) (rev (drop (?r - Suc i) row)) =
       map (Pair (0::nat)) (rev (drop (?r-i) row)) @ [(0,row ! ?j)]"
      by (subst D) simp
    have H: "xs = es @ map (Pair (0::nat)) (rev (drop (?r-i) row))" by (rule X)
    have Y: "?I (Suc i) (xs @ [(0,row ! ?j)])"
      apply (subst H)
      apply (subst W)
      by (rule append_assoc)
    have l: "length xs = length es + i" using i by (simp add: X)
    have q: "length xs + length xs + 1 < max_snat LENGTH('l)" using l i(2) fit by presburger
    show "wpd_push_at TYPE('l) row ?r i xs \<le> SPECT (emb (?I (Suc i)) (lift_acost (4 *m Kpd0)))"
      by (rule spec_postK[OF wpd_push_at_spec[OF refl i(2) q]]) (hypsubst, rule Y)
  qed
  have S: "wfor TYPE('l) 0 ?r (wpd_push_at TYPE('l) row ?r) es \<le> SPECT
      (emb (\<lambda>x. x = es @ map (Pair (0::nat)) (rev row)) (lift_acost ((5 * ?r+1) *m Kpd0)))"
    using L by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding wpd_push_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF dlen_K], hypsubst)
     apply (rule S)
    by simp
qed

fun wpd_tag :: "dfs_event \<Rightarrow> nat \<times> nat" where
  "wpd_tag (Discover v) = (0,v)"
| "wpd_tag (Finish v) = (1,v)"

fun wpd_event :: "nat \<times> nat \<Rightarrow> dfs_event" where
  "wpd_event (d,v) = (if d=1 then Finish v else Discover v)"

lemma wpd_untag [simp]: "wpd_event (wpd_tag e) = e" by (cases e) simp_all

definition wpd_pack :: "nat list list \<Rightarrow> pd_state \<Rightarrow> wpd_state" where
  "wpd_pack adj s = (case s of ((evs,seen,ord),mk) \<Rightarrow>
     (map Some adj,map wpd_tag (rev evs),rev seen,rev ord,mk))"

definition wpd_unpack :: "wpd_state \<Rightarrow> pd_state" where
  "wpd_unpack st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow>
     ((map wpd_event (rev evs),rev seen,rev ord),mk))"

lemma wpd_unpack_pack [simp]: "wpd_unpack (wpd_pack adj s) = s"
proof -
  have A: "map wpd_event (map wpd_tag es) = es" for es by (induction es) simp_all
  show ?thesis by (cases s) (simp add: wpd_unpack_def wpd_pack_def rev_map A comp_def split: prod.splits)
qed

lemma wpd_open_spec:
  assumes v: "v < length adj" "v < length mk"
    and fit: "2 * ((length es+1) + length (adj ! v)) + 1 < max_snat LENGTH('l::len2)"
      "length seen + length seen + 1 < max_snat LENGTH('l)"
  shows "wpd_open TYPE('l) v (map Some adj,es,seen,ord,mk) \<le> SPECT
    (emb (\<lambda>x. x = (map Some adj,(es@[(1,v)]) @ map (Pair (0::nat)) (rev (adj ! v)),seen@[v],ord,mk[v:=True]))
      (lift_acost ((5 * length (adj ! v)+6) *m Kpd0)))"
proof -
  let ?adj = "map Some adj"
  let ?c = "length (adj ! v)"
  have vl: "v < length ?adj" "?adj ! v \<noteq> None" using v(1) by simp_all
  have eb: "?adj[v:=None] ! v = None" "v < length (?adj[v:=None])" using v(1) by simp_all
  have f1: "length es + length es + 1 < max_snat LENGTH('l)" using fit(1) by presburger
  have f2: "2 * (length (es@[(1,v)]) + ?c) + 1 < max_snat LENGTH('l)" using fit(1) by simp
  have N: "mop_array_upd mk v True \<le> SPECT
     (emb (\<lambda>x. x = mk[v:=True]) (lift_acost (1 *m Kpd0)))"
    by (rule spec_oneK[OF Sim.array_upd_spec[OF v(2)] Kpd0_parts(7)])
  have E: "the (?adj ! v) = adj ! v" using v(1) by simp
  have ar: "1+(1+((5 * k+1)+(1+(1+(1+0))))) \<le> 5 * k+6" for k :: nat by presburger
  show ?thesis unfolding wpd_open_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF extract_K[OF vl Kpd0_parts(6)]], hypsubst)
     apply (simp only: prod.case E)
     apply (rule spec_assertK[OF f1])
     apply (rule spec_bindK[OF wpd_dpush_K], hypsubst)
     apply (rule spec_bindK[OF wpd_push_spec[OF f2]], hypsubst)
     apply (rule spec_bindK[OF upd_K[OF eb(2) eb(1) Kpd0_parts(7)]], hypsubst)
     apply (rule spec_assertK[OF fit(2)])
     apply (rule spec_bindK[OF wpd_dpush_K], hypsubst)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: some_back[OF v(1)])
    by (rule ar)
qed

definition Kpd :: "(char list,nat) acost" where "Kpd = 10 *m Kpd0"

lemma wfR2_Kpd: "wfR2 Kpd" unfolding Kpd_def by (rule wfR2_costmult[OF wfR2_Kpd0])

lemma wpd_step_spec:
  assumes V: "wpd_ok adj s" and N: "fst (fst s) \<noteq> []"
    and L: "wpd_amount adj s \<le> B" and F: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r next. r = wpd_pack adj next) Kpd
    (tdfs_step adj s) (wpd_step TYPE('l) (wpd_pack adj s))"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  obtain e xs where E: "es = e # xs" using N unfolding S fst_conv by (cases es) auto
  obtain tg v where T: "wpd_tag e = (tg,v)" by (cases "wpd_tag e")
  have v: "v < length adj" "v < length mk"
    using V unfolding S E wpd_ok_def by (cases e; use T in auto)+
  have M: "length mk = length adj" using V by (simp add: S wpd_ok_def)
  let ?adj = "map Some adj"
  let ?es = "map wpd_tag (rev xs)"
  let ?seen = "rev seen"
  let ?ord = "rev ord"
  let ?pt = "(?adj,?es,?seen,?ord,mk)"
  let ?P = "\<lambda>r. r = wpd_pack adj (rdfs_step adj s)"
  let ?C = Kpd0
  let ?t = "rdfs_cost adj s"
  let ?yn = "doN { ASSERT (length ?ord + length ?ord + 1 < max_snat LENGTH('l));
    ord' \<leftarrow> mop_dpush ?ord v; RETURN (?adj,?es,?seen,ord',mk) }"
  let ?open = "wpd_open TYPE('l) v ?pt"
  let ?branch = "MIf (mk ! v) (RETURN ?pt) ?open"
  let ?nn = "doN { visited \<leftarrow> mop_array_nth mk v;
    MIf visited (RETURN ?pt) ?open }"
  have Vol: "length xs + 1 + length seen + length ord + wpd_left adj mk \<le> B"
    using L unfolding S E wpd_amount_def prod.case by simp
  have time: "3 \<le> ?t" unfolding S E by (cases e) auto
  have Cap: "length ?ord + length ?ord + 1 < max_snat LENGTH('l)" using Vol F by (simp only: length_rev; presburger)
  have X: "?yn \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 4) *m ?C)))"
    if f: "tg = 1"
  proof -
    have e: "e = Finish v" using T f by (cases e) auto
    have P: "?P (?adj,?es,?seen,?ord@[v],mk)" unfolding S E e by (simp add: wpd_pack_def)
    show ?thesis
      apply (rule spec_moreK)
       apply (rule spec_assertK[OF Cap])
       apply (rule spec_bindK[OF wpd_dpush_K], hypsubst)
       apply (rule spec_retK[where n=0], rule P)
      using time by presburger
  qed
  have Y: "?nn \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 4) *m ?C)))"
    if f: "tg \<noteq> 1"
  proof -
    have e: "e = Discover v" using T f by (cases e) auto
    have H: "?branch \<le> SPECT (emb ?P (lift_acost (((10 * ?t - 6) + 1) *m ?C)))"
    proof (rule mif_K[OF _ _ Kpd0_parts(3)])
      assume m: "mk ! v"
      have "?P ?pt" unfolding S E e using m by (simp add: wpd_pack_def)
      then show "RETURNT ?pt \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 6) *m ?C)))"
        by (rule spec_retK)
    next
      assume m: "\<not> mk ! v"
      have R: "length (adj ! v) + 2 \<le> wpd_left adj mk" using wpd_left_remove[OF M v(1) m] by simp
      have fi: "2 * ((length ?es+1) + length (adj ! v)) + 1 < max_snat LENGTH('l)"
        "length ?seen + length ?seen + 1 < max_snat LENGTH('l)"
        using Vol F R by (simp only: length_map length_rev; presburger)+
      have P: "wpd_pack adj (rdfs_step adj s) =
        (?adj,(?es@[(1,v)]) @ map (Pair 0) (rev (adj ! v)),?seen@[v],?ord,mk[v:=True])"
        unfolding S E e using m by (simp add: wpd_pack_def rev_map map_map comp_def)
      have pc: "5 * length (adj ! v) + 6 \<le> 10 * ?t - 6"
        unfolding S E e using m by (simp only: rdfs_cost.simps if_False; presburger)
      show "?open \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 6) *m ?C)))"
        unfolding P by (rule spec_moreK[OF wpd_open_spec[OF v fi] pc])
    qed
    have pc: "1 + ((10 * ?t - 6) + 1) \<le> 10 * ?t - 4" using time by presburger
    show ?thesis
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF nth_K[OF v(2) Kpd0_parts(6)]], hypsubst)
       apply (rule H)
      by (rule pc)
  qed
  have K: "MIf (tg = 1) ?yn ?nn \<le> SPECT (emb ?P (lift_acost (((10 * ?t - 4) + 1) *m ?C)))"
    by (rule mif_K[OF X Y Kpd0_parts(3)])
  have EL: "(?es@[(tg,v)]) \<noteq> []" by simp
  have ep: "wpd_pack adj s = (?adj,?es@[(tg,v)],?seen,?ord,mk)"
    unfolding S E wpd_pack_def prod.case by (simp add: T)
  have ar: "1+(1+(1+((10 * ?t - 4)+1))) \<le> ?t * 10" using time by presburger
  show ?thesis unfolding simr_def tdfs_step tick_simps Kpd_def costmult_assoc wpd_step_def ep prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wpd_dlast_K[OF EL]], hypsubst)
     apply (simp only: last_snoc prod.case)
     apply (rule spec_bindK[OF wpd_dpop_K[OF EL]], hypsubst)
     apply (simp only: butlast_snoc)
     apply (rule spec_bindK[OF specc2_K[OF Kpd0_parts(2)]], hypsubst)
     apply (rule K)
    by (rule ar)
qed

lemma wpd_guard_pack:
  "wpd_guard (wpd_pack adj s) \<le> SPECT [(fst (fst s) \<noteq> []) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  have E: "(0 < length (map wpd_tag (rev es))) = (es \<noteq> [])" by auto
  show ?thesis unfolding wpd_guard_def wpd_pack_def S prod.case mop_dlen_def nres_bind_left_identity
      fst_conv E SPECc2_def
    by (rule gwp_specifies_I) (refine_vcg \<open>-\<close>, simp add: lift_acost_cost one_enat_def lift_acost_zero)
qed

lemma wpd_loop_simr:
  assumes V: "wpd_valid adj" and I: "wpd_ok adj s" and L: "wpd_amount adj s \<le> B"
    and F: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r v. r = wpd_pack adj v) Kpd
    (twhile 2 (\<lambda>s. fst (fst s) \<noteq> []) (tdfs_step adj) s)
    (monadic_WHILEIT (\<lambda>_. True) wpd_guard (wpd_step TYPE('l)) (wpd_pack adj s))"
proof -
  let ?S = "wpd_pack adj s"
  let ?b = "\<lambda>s::pd_state. fst (fst s) \<noteq> []"
  let ?f = "tdfs_step adj"
  let ?a = wpd_unpack
  let ?I = "\<lambda>t. t = wpd_pack adj (?a t) \<and> wpd_ok adj (?a t) \<and> wpd_amount adj (?a t) \<le> B"
  let ?r = "\<lambda>t v. v = ?a t \<and> ?I t"
  let ?cc = "cost ''icmp_slt'' 1"
  have Q0: "?I ?S" by (simp add: I L)
  have run: "while_option ?b (\<lambda>s. tval (?f s)) (?a ?S) \<noteq> None"
    using wpd_runs[OF V I] by (simp add: tdfs_step)
  have K: "?cc + cost ''if'' 1 + cost ''call'' 1 \<le> 2 *m Kpd"
  proof -
    have A: "(1::nat) \<le> 2 * 10" by simp
    have B: "1 *m Kpd0 \<le> (2 * 10) *m Kpd0" by (rule costmult_mono_left[OF A])
    show ?thesis unfolding Kpd_def costmult_assoc
      by (rule acost_le_trans_nat[OF Kpd0_parts(1) B[unfolded costmult_one]])
  qed
  have H: "simr ?r Kpd (twhile 2 ?b ?f (?a ?S))
       (monadic_WHILEIT (\<lambda>_. True) wpd_guard (wpd_step TYPE('l)) ?S)"
  proof (rule twhile_simr[where \<alpha>="?a" and W="?I" and b="?b" and f="?f"
      and c=2 and K=Kpd and Cc="?cc" and cq=wpd_guard and fq="wpd_step TYPE('l)",
      OF run Q0 wfR2_Kpd _ _ K])
    fix t assume A: "?I t"
    then have E: "t = wpd_pack adj (?a t)" by blast
    show "wpd_guard t \<le> SPECT [?b (?a t) \<mapsto> lift_acost ?cc]" using wpd_guard_pack[of adj "?a t"] E by metis
  next
    fix t assume A: "?I t" "?b (?a t)"
    have E: "t = wpd_pack adj (?a t)" and I: "wpd_ok adj (?a t)" and L: "wpd_amount adj (?a t) \<le> B"
      using A by blast+
    note S = wpd_step_spec[OF I A(2) L F, unfolded simr_def]
    note G = wpd_step_ok[OF V I A(2)]
    show "simr ?r Kpd (?f (?a t)) (wpd_step TYPE('l) t)"
      unfolding simr_def
      by (rule spec_postK[OF S[folded E]]) (use G L in \<open>auto simp: tdfs_step\<close>)
  qed
  show ?thesis
    unfolding simr_def
    by (rule spec_postK[OF H[unfolded wpd_unpack_pack simr_def]]) auto
qed

lemma wpd_start_spec:
  assumes n: "n = length adj" and src: "src < n"
    and f: "2 * (length (adj ! src) + 1) + 1 < max_snat LENGTH('l::len2)"
  shows "wpd_start TYPE('l) n src (map Some adj) \<le> SPECT
    (emb (\<lambda>x. x = wpd_pack adj (wpd_initial adj n src)) (lift_acost ((5 * length (adj!src)+ n + 10) *m Kpd0)))"
proof -
  let ?r = "length (adj ! src)"
  have s: "src < length adj" "src < length (replicate n False)" using n src by simp_all
  have fsmall: "(1::nat) < max_snat LENGTH('l)" using f by presburger
  have f1: "2 * ((length ([]::wpd_events)+1) + ?r) + 1 < max_snat LENGTH('l)"
    "length ([]::nat list) + length ([]::nat list) + 1 < max_snat LENGTH('l)"
    using f fsmall by simp_all
  have A: "mop_array_new bool1_assn False n \<le> SPECT (emb (\<lambda>x. x = replicate n False)
       (lift_acost ((n+1) *m Kpd0)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpd0_parts(10)]])
  have O: "wpd_open TYPE('l) src (map Some adj,[],[],[],replicate n False) \<le> SPECT
    (emb (\<lambda>x. x = wpd_pack adj (wpd_initial adj n src)) (lift_acost ((5 * ?r + 6) *m Kpd0)))"
    using wpd_open_spec[OF s f1, of "[]"] unfolding wpd_initial_def wpd_grow_def wpd_pack_def prod.case
    by (simp add: rev_map map_map comp_def)
  have ar: "1 + (1 + (1 + ((n+1) + (5 * ?r+6)))) \<le> 5 * ?r + n + 10"
    by presburger
  show ?thesis unfolding wpd_start_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wpd_dempty_K], hypsubst)+
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule O)
    by (rule ar)
qed

definition wpub_dfs_result :: "nat list list \<Rightarrow> wpd_output \<Rightarrow> pd_state \<Rightarrow> bool" where
  "wpub_dfs_result adj r q \<longleftrightarrow>
    (case q of ((evs,seen,ord),mk) \<Rightarrow> evs=[] \<and> r=(map Some adj,rev seen,rev ord,mk))"

theorem wpub_dfs_simr:
  assumes V: "wpd_valid adj" and n: "n = length adj" and src: "src < n"
    and L: "sum_list (map length adj) + 2 * n \<le> B"
    and F: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (wpub_dfs_result adj) Kpd (tdfs adj n src) (wpub_dfs TYPE('l) n src (map Some adj))"
proof -
  let ?S = "wpd_initial adj n src"
  let ?b = "\<lambda>s::pd_state. fst (fst s) \<noteq> []"
  let ?f = "tdfs_step adj"
  let ?x = "twhile 2 ?b ?f ?S"
  let ?r = "length (adj ! src)"
  let ?g = "wpd_guard"
  let ?bs = "wpd_step TYPE('l)"
  let ?d = "map Some adj"
  let ?P = "\<lambda>r. wpub_dfs_result adj r (tval ?x)"
  let ?init = "2 * ?r + n + 6"
  have s: "src < length adj" using n src by simp
  have I: "wpd_ok adj ?S" and A: "wpd_amount adj ?S \<le> B" using wpd_initial_ok[OF V n src] L by auto
  have R: "?r \<le> sum_list (map length adj)" using wsrt_row_le[OF s] by (simp add: length_concat)
  have q: "2 * (?r + 1) + 1 < max_snat LENGTH('l)" using R L F src by presburger
  have C: "5 * ?r + n + 10 \<le> ?init * 10" by presburger
  have Init: "wpd_start TYPE('l) n src ?d \<le> SPECT
      (emb (\<lambda>x. x = wpd_pack adj ?S) (lift_acost (?init *m Kpd)))"
    unfolding Kpd_def costmult_assoc by (rule spec_moreK[OF wpd_start_spec[OF n src q] C])
  have Loop: "monadic_WHILEIT (\<lambda>_. True) ?g ?bs (wpd_pack adj ?S) \<le> SPECT
      (emb (\<lambda>r. r = wpd_pack adj (tval ?x)) (lift_acost (ttime ?x *m Kpd)))"
    using wpd_loop_simr[OF V I A F] unfolding simr_def .
  obtain a where run: "while_option ?b (\<lambda>s. tval (?f s)) ?S = Some a"
    using wpd_runs[OF V I] by (cases "while_option ?b (rdfs_step adj) ?S") (simp_all add: tdfs_step)
  have av: "tval ?x = a" by (rule twhile_value[OF run])
  have qt: "fst (fst (tval ?x)) = []" using while_option_stop[OF run] unfolding av by blast
  obtain evs seen ord mk where e: "tval ?x = ((evs,seen,ord),mk)"
    by (cases "tval ?x") (auto split: prod.splits)
  have Fini: "(case wpd_pack adj (tval ?x) of (adj,evs,seen,ord,mk) \<Rightarrow>
          doN { wforget evs; RETURN (adj,seen,ord,mk) })
       \<le> SPECT (emb ?P (lift_acost (0 *m Kpd)))"
  proof -
    have en: "evs=[]" using qt unfolding e by simp
    show ?thesis unfolding e en wpd_pack_def prod.case
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF wforget_K])
       apply (rule spec_retK[where n=0])
       apply (simp only: wpub_dfs_result_def prod.case)
      by simp
  qed
  show ?thesis unfolding simr_def wpd_tdfs_counted tick_simps wpub_dfs_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF Init], hypsubst)
     apply (rule spec_bindK[OF Loop], hypsubst)
     apply (rule Fini)
    by simp
qed

lemmas wpub_dfs_llvm =
  llvm_costed_refinement[OF wpub_dfs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_dfs_simr[unfolded simr_def]]

section \<open>Adjacency on the successful public-input branch\<close>

lemma wpub_input_ends:
  assumes V: "valid_unbounded_input n A s"
  shows "s < n" "\<And>a. a \<in> set A \<Longrightarrow> fst a < n \<and> fst (snd a) < n"
  using V by (auto simp: valid_unbounded_input_def list_all_iff)

definition wpub_buckets :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> (nat list option list \<times> (nat \<times> int) list option list,ecost) nrest" where
  "wpub_buckets TY n m A = doN {
      adj \<leftarrow> wpub_bucket TY n m A;
      adjw \<leftarrow> wpub_bucket_w TY n m A;
      RETURN (adj,adjw) }"

definition tpub_buckets :: "nat \<Rightarrow> arc list \<Rightarrow> (nat list list \<times> (nat \<times> int) list list) tick" where
  "tpub_buckets n A = do {
      adj \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      adjw \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A;
      tret (adj,adjw) }"

definition wpub_buckets_rel where
  "wpub_buckets_rel a b \<longleftrightarrow> fst a = map Some (fst b) \<and> snd a = map Some (snd b)"

sepref_register "wpub_buckets TYPE('l::len2)"

sepref_def wpub_buckets_impl is "uncurry2 (PR_CONST (wpub_buckets TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a eoarray_assn (darc_assn TYPE('l))"
  unfolding PR_CONST_def wpub_buckets_def by sepref

lemma wpub_buckets_simr:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length A" "m < max_snat LENGTH('l)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "valid_unbounded_input n A s"
  shows "simr wpub_buckets_rel (2 *m Kpub_bucket) (tpub_buckets n A) (wpub_buckets TYPE('l) n m A)"
proof -
  let ?U = "tbucket fst (\<lambda>(_,v,_). v) n A"
  let ?W = "tbucket fst (\<lambda>(_,v,z). (v,z)) n A"
  let ?K = "2 *m Kpub_bucket"
  have E: "fst a < n" if "a \<in> set A" for a using wpub_input_ends(2)[OF V that] by simp
  note U = wpub_bucket_simr[OF n m E, unfolded simr_def]
  note W = wpub_bucket_w_simr[OF n m E, unfolded simr_def]
  show ?thesis
    unfolding simr_def wpub_buckets_def tpub_buckets_def tick_simps wpub_buckets_rel_def prod.case fst_conv snd_conv
    apply (rule spec_bindK[where a="ttime ?U" and b="ttime ?W + 0" and K="?K"])
     apply (rule U, assumption)
    apply (rule spec_bindK[where a="ttime ?W" and b="0" and K="?K"])
     apply (rule W, assumption)
    by (rule spec_retK[where n=0]) simp
qed

lemmas wpub_buckets_llvm =
  llvm_costed_refinement[OF wpub_buckets_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_buckets_simr[unfolded simr_def]]

lemma tpub_buckets_bind:
  fixes f :: "nat list list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> 'a tick"
  shows "tval (tbind (tpub_buckets n A) (case_prod f)) =
    tval (do { a \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      b \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A; f a b })"
    "ttime (tbind (tpub_buckets n A) (case_prod f)) =
    ttime (do { a \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      b \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A; f a b })"
  unfolding tpub_buckets_def by (simp_all only: tick_simps prod.case add_0_right add.assoc)

lemmas [public_word_checks] =
  wpub_input_simr wpub_input_llvm wpub_bucket_simr wpub_bucket_llvm
  wpub_bucket_w_simr wpub_bucket_w_llvm wpub_buckets_simr wpub_buckets_llvm tpub_buckets_bind
  wfR2_Kpub_input wfR2_Kpub_bucket

abbreviation "wpub_adj n A \<equiv> tval (tbucket fst (\<lambda>(_,v,_). v) n A)"

lemma wpub_adj_valid:
  fixes A :: "arc list"
  assumes V: "valid_unbounded_input n A src"
  shows "wpd_valid (wpub_adj n A)" "length (wpub_adj n A) = n"
    "sum_list (map length (wpub_adj n A)) = length A"
proof -
  let ?f = "(\<lambda>(u,v,z). v)::arc \<Rightarrow> nat"
  let ?adj = "wpub_adj n A"
  have E: "fst a < n" "?f a < n" if "a \<in> set A" for a :: arc
    using wpub_input_ends(2)[OF V that] by (cases a; auto split: prod.splits)+
  have L: "length ?adj = n" by (simp add: tbucket(1) bucket_length)
  show "length ?adj = n" by fact
  have I: "?adj ! v = map ?f (filter (\<lambda>a. fst a = v) A)" if "v < n" for v
    unfolding tbucket(1) by (rule bucket_nth[OF _ that]) (erule E(1))
  show "wpd_valid ?adj" unfolding wpd_valid_def L using I E(2) by auto
  have Ml: "map (\<lambda>v. length (?adj ! v)) [0..<n] = map length ?adj"
    using map_nth_comp[of length ?adj] unfolding L .
  have "(\<Sum>v\<in>set [0..<n]. length (?adj ! v)) =
      sum_list (map (\<lambda>v. length (?adj ! v)) [0..<n])"
    by (rule sum_list_distinct_conv_sum_set[symmetric]) simp
  then have S: "(\<Sum>v<n. length (?adj ! v)) = sum_list (map length ?adj)"
    by (simp add: lessThan_atLeast0 Ml)
  have "(\<Sum>v<n. length (?adj ! v)) = (\<Sum>v<n. length (filter (\<lambda>a. fst a = v) A))"
    by (intro sum.cong) (simp_all add: I)
  also have "\<dots> = length A" by (rule bucket_count) (erule E(1))
  finally show "sum_list (map length ?adj) = length A" unfolding S .
qed

lemma wpub_dfs_public_simr:
  fixes A :: "arc list"
  assumes V: "valid_unbounded_input n A src"
    and W: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)"
  shows "simr (wpub_dfs_result (wpub_adj n A)) Kpd
    (tdfs (wpub_adj n A) n src) (wpub_dfs TYPE('l) n src (map Some (wpub_adj n A)))"
  by (rule wpub_dfs_simr[OF wpub_adj_valid(1)[OF V] wpub_adj_valid(2)[OF V, symmetric] wpub_input_ends(1)[OF V] _ W])
    (simp only: wpub_adj_valid(3)[OF V] order_refl)

lemmas wpub_dfs_public_llvm =
  llvm_costed_refinement[OF wpub_dfs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_dfs_public_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  wpd_grow_ok wpd_step_ok wpd_runs wpd_push_spec wpd_open_spec wpd_step_spec
  wpd_loop_simr wpub_dfs_simr wpub_dfs_llvm wpub_dfs_public_simr wpub_dfs_public_llvm wfR2_Kpd

end
