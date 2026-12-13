section \<open>From child answers to a schedule of merges\<close>
theory Node_Schedule
  imports "Mikan_Child_Loop.Node_Table"
begin

fun secondary_rows :: "merge_layer option \<Rightarrow> layer_sets" where
  "secondary_rows None = []"
| "secondary_rows (Some (xs,h,bm)) = xs"

fun scheduled_layers :: "band_node \<Rightarrow> merge_layer option \<Rightarrow> merge_layer list" where
  "scheduled_layers nd None = []"
| "scheduled_layers nd (Some (xs,h,bm)) =
    [(trim_rows (band_union (node_outer nd)) xs,h,bm)]"

abbreviation "scheduled_rows nd extra \<equiv> all_layers nd (scheduled_layers nd extra)"
abbreviation "kid_values S ks \<equiv> kid_answers S (ordered_kids ks)"
abbreviation "kid_labels S ks \<equiv> wbsk_children (ordered_kids ks) (kid_values S ks)"

definition merge_units where
  "merge_units vol nd extra =
     frontier_bill vol nd (scheduled_layers nd extra) +
     side_charge vol (node_kids nd) (node_outer nd) +
     length (secondary_rows extra) + exact_volume vol (secondary_rows extra)"

definition admissible_schedule where
  "admissible_schedule E c d nd extra \<longleftrightarrow> band_lawful E c d nd \<and>
      layers_ok E c d (node_kids nd) (band_union (node_outer nd)) (scheduled_layers nd extra) \<and>
      (\<forall>z\<in>set (secondary_rows extra). snd z \<subseteq> node_domain nd)"

lemma regular_schedule[simp]:
  "admissible_schedule E c d nd None \<longleftrightarrow> band_lawful E c d nd"
  by (simp add: admissible_schedule_def)

lemma regular_units:
  "merge_units vol nd None = merge_bill vol nd + side_charge vol (node_kids nd) (node_outer nd)"
  by (simp add: merge_units_def)

lemma returned_table:
  assumes success: "NegCycle \<notin> set rs"
  shows "map the (map done_labels rs) = map ret_of rs"
proof -
  have E: "q \<noteq> NegCycle \<Longrightarrow> the (done_labels q) = ret_of q" for q by (cases q) simp_all
  show ?thesis using success by (induction rs) (auto simp: E)
qed

lemma failed_table: "None \<in> set (map done_labels rs) \<longleftrightarrow> NegCycle \<in> set rs"
proof -
  have E: "None = done_labels q \<longleftrightarrow> NegCycle = q" for q by (cases q) simp_all
  show ?thesis by (induction rs) (simp_all add: E)
qed

context signed_rows
begin

abbreviation "schedule_answer S nd extra \<equiv>
  execute_layers sorted_list_of_set combine S (node_domain nd) (node_kids nd) (inner_limit nd)
    (scheduled_rows nd extra)"

lemma regular_answer:
  "schedule_answer S nd None = execute_band sorted_list_of_set combine S nd"
  by (cases nd) (simp only: band_node.sel scheduled_layers.simps
     execute_band.simps execute_layers_def merge_layers.simps Let_def)

end

locale node_schedule = signed_rows N st to eid cst E c for N st to eid cst E c +
  fixes X d nd extra S vol
  assumes parent: "node_domain nd \<subseteq> X" "X \<subseteq> {..<N}" "call_inv E c X d" "1 \<le> d"
    and plan: "admissible_schedule E c d nd extra"
    and answers: "\<And>K e. (K,e)\<in>set (node_kids nd) \<Longrightarrow>
      region_answer E c K (sorted_list_of_set K) (S K e)"
    and sized: "\<And>A. A \<subseteq> node_domain nd \<Longrightarrow> row_size (sorted_list_of_set A) \<le> vol A"
begin

abbreviation "table \<equiv> kid_labels S (node_kids nd)"
abbreviation "passed \<equiv> NegCycle \<notin> set (kid_values S (node_kids nd))"
abbreviation "units \<equiv> merge_units vol nd extra"

lemma fields:
  "padded_refinement E c (pad_width nd) (node_domain nd) (map fst (node_kids nd))"
  "1 \<le> pad_width nd" "2*d \<le> Suc (inner_limit nd) * pad_width nd"
  "layers_ok E c d (node_kids nd) (node_domain nd) (scheduled_rows nd extra)"
  "\<forall>z\<in>set (secondary_rows extra). snd z \<subseteq> node_domain nd"
  apply (atomize (full))
  using plan by (cases nd) (auto simp: admissible_schedule_def band_lawful_def)

lemma child_inside:
  "z \<in> set (node_kids nd) \<Longrightarrow> fst z \<subseteq> node_domain nd"
  using adaptive_padded_union[OF fields(1)] by (auto; blast)

lemma fin: "P \<subseteq> node_domain nd \<Longrightarrow> finite P"
  by (rule finite_subset[of _ "{..<N}"]) (use parent in auto)

lemma kids_finite: "z \<in> set (node_kids nd) \<Longrightarrow> finite (fst z)"
  by (rule fin, rule child_inside)

lemma logical_answers:
  "kid_values S (node_kids nd) = map (\<lambda>z. S (fst z) (snd z)) (node_kids nd)"
  unfolding kid_answers_def map_map comp_def case_prod_unfold fst_conv snd_conv
  by (rule map_cong[OF refl]) (simp add: kids_finite)

lemma execution:
  "schedule_answer S nd extra =
   (if passed then merge_layers sorted_list_of_set combine table (inner_limit nd)
      (node_domain nd) (scheduled_rows nd extra) else NegCycle)"
proof -
  let ?ks = "node_kids nd"
  let ?rs = "kid_values S ?ks"
  have A: "map (\<lambda>(K,e). done_labels (S K e)) ?ks = map done_labels ?rs"
    unfolding logical_answers by (simp only: map_map case_prod_unfold comp_def)
  have B: "map fst (ordered_kids ?ks) = map (sorted_list_of_set \<circ> fst) ?ks"
    by (simp only: map_map case_prod_unfold comp_def fst_conv)
  show ?thesis unfolding execute_layers_def Let_def A failed_table wbsk_children_def B
    by (cases passed) (simp_all only: returned_table if_True if_False not_True_eq_False not_False_eq_True not_not)
qed

lemma dimensions: "length table = length (node_kids nd)"
  by (simp add: wbsk_children_def kid_answers_def)

lemma entries:
  assumes i: "i<length (node_kids nd)"
  shows "table ! i = (sorted_list_of_set (fst (node_kids nd ! i)),
     ret_of (S (fst (node_kids nd ! i)) (snd (node_kids nd ! i))))"
  unfolding wbsk_children_def logical_answers by (simp add: i case_prod_unfold)

lemma assigned: "assigned_rows (node_kids nd) table"
  unfolding assigned_rows_def dimensions
  by (intro conjI allI impI refl) (simp_all add: entries kids_finite)

lemma source_good:
  assumes success: passed
  shows "\<forall>z\<in>set table. source_ok z"
proof -
  have a: "source_ok (table!i)" if i: "i<length (node_kids nd)" for i
  proof -
    let ?z = "node_kids nd ! i"
    let ?r = "S (fst ?z) (snd ?z)"
    note mem = nth_mem[OF i]
    note F = kids_finite[OF mem]
    have occurs: "?r \<in> set (kid_values S (node_kids nd))"
      unfolding logical_answers set_map by (rule imageI[OF mem])
    have S: "?r \<noteq> NegCycle" using success occurs by metis
    have A: "region_answer E c (fst ?z) (sorted_list_of_set (fst ?z)) ?r"
      by (rule answers) (simp add: mem)
    have U: "set (sorted_list_of_set (fst ?z)) \<subseteq> {..<N}"
      using child_inside[OF mem] parent(1,2) F by auto
    show ?thesis unfolding entries[OF i] by (rule source_of_labels[OF _ U])
      (use A S F in \<open>cases ?r, simp_all add: region_answer_def\<close>)
  qed
  show ?thesis using a by (metis in_set_conv_nth dimensions)
qed

lemma prepared:
  assumes success: passed
  shows "layer_measure N st to eid cst E c X d (node_domain nd) (node_kids nd)
      (pad_width nd) (inner_limit nd) table vol"
  by (unfold_locales, rule fields(1), rule fields(2), rule fields(3), rule parent(1),
      rule parent(2), rule parent(3), rule parent(4), rule assigned, rule source_good[OF success],
      rule sized, assumption)

end
end
