section \<open>Counting lists and their entries\<close>
theory Split_Rows
  imports Split_Mass
begin

lemma wnode_full_tables:
  assumes "wnode_full (ks,t,bi,os,w,bo)"
  shows "ks = map (Some \<circ> the) ks" "os = map (Some \<circ> the) os"
proof -
  have M: "xs = map (Some \<circ> the) xs" if "None \<notin> set xs" for xs :: "'a option list"
  proof (rule sym, rule map_idI)
    fix x :: "'a option" assume X: "x \<in> set xs"
    have N: "x \<noteq> None"
    proof
      assume "x = None"
      then have "None \<in> set xs" using X by simp
      with that show False by contradiction
    qed
    show "(Some \<circ> the) x = x" using N by (cases x) simp_all
  qed
  show "ks = map (Some \<circ> the) ks" "os = map (Some \<circ> the) os"
    using assms unfolding wnode_full_def prod.case by (blast intro: M)+
qed

lemma sorted_set_list: "sorted_wrt (<) Ps \<Longrightarrow> sorted_list_of_set (set Ps) = Ps"
  by (simp add: sorted_list_of_set_sort_remdups strict_sorted_iff distinct_remdups_id sorted_sort_id)

lemma layout_cases:
  assumes "sized_node Ps tree x"
  obtains ks t bi os v bo where "x = (length ks,length os,ks,t,bi,os,v,bo)"
    "wnode_full (ks,t,bi,os,v,bo)" "nsorted (wnab Ps (ks,t,bi,os,v,bo))"
    "nabs (wnab Ps (ks,t,bi,os,v,bo)) = tree"
proof -
  obtain nk no nd where x: "x = (nk,no,nd)" by (cases x)
  obtain ks t bi os v bo where nd: "nd = (ks,t,bi,os,v,bo)" by (cases nd)
  note h = assms[unfolded x nd sized_node_def prod.case]
  have l: "nk=length ks" "no=length os" using h by (auto simp: nabs_def wnab_def)
  show thesis using h x nd l by (intro that[of ks os t bi v bo]) auto
qed

abbreviation "sized_layout \<equiv> sized_node"

context band_csr
begin

lemma local_lengths:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and inv: "call_inv E c P d"
  shows "length (local_kids P) \<le> 4*G.vol P" "length (local_outer_sets P) \<le> 7*G.vol P"
  using local_row_limit[OF P(1) inv] G.vol_pos[OF P] by arith+

lemma local_clip_limit:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and inv: "call_inv E c P d"
    and rows: "map (\<lambda>x. set (snd x)) os = local_outer_sets P"
    and sort: "\<And>x. x \<in> set os \<Longrightarrow> sorted_wrt (<) (snd x)"
    and xs: "sorted_wrt (<) xs" "set xs \<subseteq> P"
  shows "6 * length xs + clip_charge os + 2 \<le> 49 * G.vol P"
proof -
  have row: "length (snd x) \<le> G.vol (set (snd x))" if x: "x \<in> set os" for x
  proof -
    have m: "set (snd x) \<in> set (local_outer_sets P)" unfolding rows[symmetric] by (rule set_map[THEN equalityD2, THEN subsetD], rule imageI[OF x])
    have d: "distinct (snd x)" using sort[OF x] by (simp add: strict_sorted_iff)
    show ?thesis by (rule thin_capacity[OF d refl subset_trans[OF local_containment[OF m] P(1)]])
  qed
  have s: "sum_list (map (\<lambda>x. length (snd x)) os) \<le> sum_list (map G.vol (local_outer_sets P))"
    unfolding rows[symmetric] map_map comp_def by (rule sum_list_mono, rule row)
  have l: "length os \<le> 7 * G.vol P" using local_lengths(2)[OF P inv] arg_cong[OF rows, of length] by simp
  have count: "clip_charge os = sum_list (map (\<lambda>x. length (snd x)) os) + 5 * length os + 1"
    by (induction os) simp_all
  have d: "distinct xs" using xs(1) by (simp add: strict_sorted_iff)
  have x: "length xs \<le> G.vol P" using thin_capacity[OF d refl subset_trans[OF xs(2) P(1)]] G.vol_mono[OF xs(2) P(1)] by linarith
  show ?thesis using order_trans[OF s conjunct1[OF local_row_limit[OF P(1) inv]]] x l G.vol_pos[OF P]
    by (simp only: count distrib_right; linarith)
qed

end

end
