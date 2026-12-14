section \<open>Volume bounds for actual target rows\<close>
theory Layer_Size
  imports Layer_Chain
begin

abbreviation "child_volume vol ks \<equiv> sum_list (map (vol \<circ> fst) ks)"
abbreviation "exact_volume vol os \<equiv> sum_list (map (vol \<circ> snd) os)"
abbreviation "bottom_volume vol ks U \<equiv> sum_list (map (\<lambda>(K,e). vol (K \<inter> U)) ks)"

locale layer_measure = layer_model N st to eid cst E c X d Q ks t bi srcs
   for N st to eid cst E c X d Q ks t bi srcs +
  fixes vol :: "nat set \<Rightarrow> nat"
  assumes measured: "\<And>A. A \<subseteq> Q \<Longrightarrow> row_size (sorted_list_of_set A) \<le> vol A"
begin

lemma listing: "A \<subseteq> Q \<Longrightarrow> length (sorted_list_of_set A) \<le> vol A"
  by (drule measured) arith

lemma child_in: "z\<in>set ks \<Longrightarrow> fst z \<subseteq> Q"
proof -
  assume z: "z \<in> set ks"
  have U: "\<Union>(set ls) = P" if "padded_refinement E c t P ls" for P ls
    using that by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
  show ?thesis unfolding U[OF cover(1), symmetric] by (rule Union_upper, unfold set_map, rule imageI[OF z])
qed

lemma srcs_list:
  "map fst srcs = map (sorted_list_of_set \<circ> fst) ks"
proof (rule nth_equalityI)
  show "length (map fst srcs) = length (map (sorted_list_of_set \<circ> fst) ks)" by (simp add: source_count)
  fix i assume "i<length (map fst srcs)"
  then have s: "i<length srcs" "i<length ks" by (simp_all add: source_count)
  have "sorted_list_of_set (set (fst (srcs!i))) = fst (srcs!i)"
    using source_order[OF nth_mem[OF s(1)]]
    by (simp add: sorted_list_of_set_sort_remdups strict_sorted_iff distinct_remdups_id sorted_sort_id)
  then show "map fst srcs ! i = map (sorted_list_of_set \<circ> fst) ks ! i"
    by (simp add: s source_nth)
qed

lemma child_cost:
  "source_items srcs \<le> child_volume vol ks"
  unfolding map_map[symmetric, of length fst] unfolding srcs_list map_map
  by (rule sum_list_mono, unfold comp_def, rule listing, rule child_in, assumption)

lemma outer_cost:
  assumes sub: "\<forall>z\<in>set os. snd z \<subseteq> Q"
  shows "target_work (sorted_rows os) \<le> exact_volume vol os"
    "target_items (sorted_rows os) \<le> exact_volume vol os"
  unfolding map_map comp_def snd_conv
  by (rule sum_list_mono, rule measured, rule bspec[OF sub], assumption,
      rule sum_list_mono, rule listing, rule bspec[OF sub], assumption)

lemma inner_cost:
  assumes sub: "\<forall>z\<in>set os. snd z \<subseteq> Q"
  shows "target_work (inner_targets srcs (sorted_rows os)) \<le> bottom_volume vol ks (band_union os)"
proof -
  let ?U = "band_union os"
  let ?a = "\<lambda>z. active_band (fst z) (sorted_rows os)"
  have f: "\<forall>z\<in>set os. finite (snd z)" using sub finite_layer by blast
  have E: "map snd (inner_targets srcs (sorted_rows os)) =
           map (\<lambda>z. sorted_list_of_set (fst z \<inter> ?U)) ks"
  proof (rule nth_equalityI)
    show "length (map snd (inner_targets srcs (sorted_rows os))) =
      length (map (\<lambda>z. sorted_list_of_set (fst z \<inter> ?U)) ks)" by (simp add: source_count)
    fix i assume "i<length (map snd (inner_targets srcs (sorted_rows os)))"
    then have s: "i<length srcs" "i<length ks" by (simp_all add: source_count)
    note E = sorted_band_filter[OF source_order[OF nth_mem[OF s(1)]] f]
    show "map snd (inner_targets srcs (sorted_rows os)) ! i =
         map (\<lambda>z. sorted_list_of_set (fst z \<inter> ?U)) ks ! i"
      by (simp add: s E source_nth)
  qed
  have W: "target_work ts = sum_list (map (\<lambda>vs. row_size vs) (map snd ts))" for ts :: "(nat \<times> nat list) list"
    by (simp only: map_map comp_def)
  show ?thesis unfolding W unfolding E unfolding map_map comp_def case_prod_unfold
    by (rule sum_list_mono, rule measured) (use child_in in blast)
qed

end
end
