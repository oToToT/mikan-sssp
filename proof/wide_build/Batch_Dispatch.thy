section \<open>Which slot receives the solution of the inner node?\<close>
theory Batch_Dispatch
  imports Wide_Tables_W
begin

context nested_word_ram
begin

abbreviation "wide_index ts \<equiv> length (cuts_in True ts)"
abbreviation "rest_set X \<equiv> grid_rest X Gr.en"
abbreviation "wide_kids X \<equiv> node_kids (grid_wide X Gr.en)"

definition dispatch_index where
  "dispatch_index X i \<longleftrightarrow> (\<exists>ls rs. length ls = i \<and>
    wide_kids X = ls @ (rest_set X,d) # rs \<and> (\<forall>z\<in>set (ls@rs). fst z \<noteq> rest_set X))"

lemma grouped_other:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^Gr.en"
    and order: "wide_order (cut_width False) X (path_plan (grid_cuts X Gr.en) X d) d (rest_set X) ls rs"
  shows "rest_set X \<notin> set (group_pads ls @ rev (group_pads rs))"
proof -
  let ?U = "rest_set X" and ?cs = "grid_cuts X Gr.en"
  let ?f = "\<lambda>K. if K = ?U then 1::nat else 0"
  note path = grid_output(1)[OF X inv M e]
  have other: "K \<noteq> ?U" if "K \<in> set (path_pads ?cs X)" for K
    using bspec[OF conjunct1[OF grid_path_payments[OF X M subset_refl path]] that] by blast
  have zero: "sum_list (map ?f (path_pads ?cs X)) = 0" using other by (simp add: sum_list_eq_0_iff)
  have kids: "deep_children X (path_plan ?cs X d) = map (\<lambda>K. (K,d)) (group_pads ls @ ?U # rev (group_pads rs))"
    using order unfolding wide_order_def by blast
  have sum: "sum_list (map ?f (group_pads ls)) + sum_list (map ?f (rev (group_pads rs))) = 0"
    using wide_pad_sum[where select=read_cut and cs="?cs" and A=X and d=d and f="?f",
      unfolded kids zero cut_path_result(2)[OF path]]
    by (simp only: map_map o_def prod.case map_append sum_list_append list.map sum_list.Cons if_True; simp)
  let ?ps = "group_pads ls @ rev (group_pads rs)"
  have all: "\<forall>n\<in>set (map ?f ?ps). n = 0"
    using sum by (simp only: sum_list_eq_0_iff[symmetric] map_append sum_list_append)
  show ?thesis
  proof
    assume mem: "?U \<in> set ?ps"
    have "?f ?U \<in> set (map ?f ?ps)" unfolding set_map by (rule imageI[OF mem])
    then show False using all by auto
  qed
qed

theorem wide_dispatch:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^Gr.en"
    and hist: "stored_history X (grid_cuts X Gr.en) ts (rest_set X)"
  shows "dispatch_index X (wide_index ts)"
proof -
  let ?ls = "directed_cuts False True ts" and ?rs = "directed_cuts False False ts"
  let ?f = "\<lambda>K. (K,d)"
  note ord = stored_order[where mid=False, OF hist]
  have kids: "wide_kids X = map ?f (group_pads ?ls @ rest_set X # rev (group_pads ?rs))"
    using ord unfolding grid_wide_def deep_band_node_def band_node.sel wide_order_def by blast
  have paired: "\<forall>z\<in>set (map ?f as1 @ map ?f as2). fst z \<noteq> rest_set X"
    if "rest_set X \<notin> set (as1 @ as2)" for as1 as2 using that by auto
  show ?thesis unfolding dispatch_index_def
    apply (rule exI[of _ "map ?f (group_pads ?ls)"], rule exI[of _ "map ?f (rev (group_pads ?rs))"], intro conjI)
    apply simp
    apply (simp only: kids map_append list.map)
    by (rule paired[OF grouped_other[OF X inv M e ord]])
qed

theorem skip_wide_slot:
  assumes idx: "dispatch_index X i"
  shows "i < length (wide_kids X)" "wide_kids X ! i = (rest_set X,d)"
    "grid_requests X Gr.en = grid_inner_requests X Gr.en @
       take i (wide_kids X) @ drop (Suc i) (wide_kids X)"
proof -
  obtain ls rs where i: "length ls = i" and ks: "wide_kids X = ls @ (rest_set X,d) # rs"
    and excl: "\<forall>z\<in>set (ls@rs). fst z \<noteq> rest_set X" using idx unfolding dispatch_index_def by blast
  have U: "node_domain (grid_inner X Gr.en) = rest_set X"
    by (cases "grid_end X Gr.en")
      (simp_all add: grid_inner_def cap_node_def Wide.thin_node_def deep_band_node_def)
  show "i < length (wide_kids X)" "wide_kids X ! i = (rest_set X,d)" by (simp_all add: ks i[symmetric])
  have f: "filter (\<lambda>z. fst z \<noteq> rest_set X) ls = ls" "filter (\<lambda>z. fst z \<noteq> rest_set X) rs = rs"
    by (rule filter_True, use excl in auto)+
  show "grid_requests X Gr.en = grid_inner_requests X Gr.en @ take i (wide_kids X) @ drop (Suc i) (wide_kids X)"
    apply (subst grid_shape_def)
    apply (subst deep_requests.simps(2))
    unfolding ks U i[symmetric] by (simp add: f)
qed

end

end
