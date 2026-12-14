section \<open>Lengths, time and space in a single schedule\<close>
theory Schedule_Sizes
  imports Node_Schedule
begin

lemma front_lower:
  "vol (node_domain nd) + exact_volume vol (node_outer nd) \<le> frontier_bill vol nd ls"
  unfolding frontier_bill_def layers_bill.simps by simp

lemma merge_units_lower:
  "vol (node_domain nd) + exact_volume vol (node_outer nd) +
    child_volume vol (node_kids nd) + length (node_kids nd) + length (node_outer nd) + 1 +
    length (secondary_rows extra) + exact_volume vol (secondary_rows extra)
   \<le> merge_units vol nd extra"
  using front_lower[of vol nd "scheduled_layers nd extra"] unfolding merge_units_def by linarith

context node_schedule
begin

lemma sizes:
  "1 \<le> units" "length (node_kids nd) \<le> units" "length (node_outer nd) \<le> units"
  "length (secondary_rows extra) \<le> units" "child_volume vol (node_kids nd) \<le> units"
  "exact_volume vol (node_outer nd) \<le> units" "exact_volume vol (secondary_rows extra) \<le> units"
  "vol (node_domain nd) \<le> units"
  using merge_units_lower[of vol nd extra] by linarith+

lemma kids_length:
  "source_items (ordered_kids (node_kids nd)) \<le> units"
proof -
  have "source_items (ordered_kids (node_kids nd)) \<le> child_volume vol (node_kids nd)"
    unfolding map_map comp_def case_prod_unfold fst_conv
    by (rule sum_list_mono, rule order_trans[OF le_add1 sized], rule child_inside, assumption)
  then show ?thesis by (rule order_trans[OF _ sizes(5)])
qed

lemma targets_length:
  assumes sub: "\<forall>z\<in>set os. snd z \<subseteq> node_domain nd"
  shows "target_items (sorted_rows os) \<le> exact_volume vol os"
  unfolding map_map comp_def snd_conv
  by (rule sum_list_mono, rule order_trans[OF le_add1 sized], rule bspec[OF sub], assumption)

lemma rows_length:
  "target_items (sorted_rows (node_outer nd)) \<le> units"
  "target_items (sorted_rows (secondary_rows extra)) \<le> units"
  by (rule order_trans[OF targets_length[OF layer_sets_sub(1)[OF fields(4)]] sizes(6)],
      rule order_trans[OF targets_length[OF fields(5)] sizes(7)])

lemma short_price_bound:
  assumes success: passed and regular: "extra=None"
  shows "one_price (sorted_list_of_set (node_domain nd)) table (inner_limit nd)
    (sorted_rows (node_outer nd)) (outer_limit nd) \<le> 2048 * units"
proof -
  interpret M: layer_measure N st to eid cst E c X d "node_domain nd" "node_kids nd"
     "pad_width nd" "inner_limit nd" table vol by (rule prepared[OF success])
  note ok = fields(4)[unfolded regular scheduled_layers.simps]
  note C = M.price_one[OF ok subset_refl]
  show ?thesis unfolding regular merge_units_def frontier_bill_def scheduled_layers.simps
       secondary_rows.simps layers_bill.simps
    using C by (simp only: list.map sum_list_simps list.size add_0_right; linarith)
qed

lemma long_price_bound:
  assumes success: passed and more: "extra=Some (xs,h,bm)"
  shows "pair_price (sorted_list_of_set (node_domain nd)) table (inner_limit nd)
    (sorted_rows (node_outer nd)) (outer_limit nd) (sorted_rows xs) bm \<le> 2048 * units"
proof -
  interpret M: layer_measure N st to eid cst E c X d "node_domain nd" "node_kids nd"
     "pad_width nd" "inner_limit nd" table vol by (rule prepared[OF success])
  note ok = fields(4)[unfolded more scheduled_layers.simps]
  note g = fields(5)[unfolded more secondary_rows.simps]
  note C = M.price_two[OF ok g refl]
  show ?thesis unfolding more merge_units_def frontier_bill_def scheduled_layers.simps
       secondary_rows.simps layers_bill.simps by (rule C)
qed

lemma fit_units:
  assumes room: "word_limit B (2048*units)" "2*B+1 < max_snat LENGTH('l::len2)"
  shows "units < max_snat LENGTH('l)"
  using room by linarith

lemma row_fits:
  assumes len: "sum_list (map (length \<circ> f) xs) \<le> units"
    and fit: "units < U" and row: "z \<in> set xs"
  shows "length (f z) < U"
proof -
  have "(length \<circ> f) z \<le> sum_list (map (length \<circ> f) xs)" using row
    by (induction xs) auto
  then show ?thesis using fit len by (simp only: comp_def; linarith)
qed

end
end
