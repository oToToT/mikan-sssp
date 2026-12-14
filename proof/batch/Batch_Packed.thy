section \<open>Decoding the two arrays of a wide node\<close>
theory Batch_Packed
  imports Batch_Order
begin

lemma all_sorted_images:
  fixes As :: "nat set list"
  shows "\<forall>vs\<in>set (map sorted_list_of_set As). sorted_wrt (<) vs"
    "\<forall>z\<in>set (map (\<lambda>A. (sorted_list_of_set A,d)) As). sorted_wrt (<) (fst z)"
  by (simp_all add: strict_sorted_iff)

context nested_word_ram
begin

abbreviation "batch_assembly mid X cs \<equiv>
   deep_band_node X (path_plan cs X d) (Suc (D div grid_k Gr.en)) (cut_width mid)
      (128*grid_k Gr.en) (512*peel_blocks Gr.en mid)"

abbreviation "packed_batch mid ts U \<equiv>
   layout_arrays d (directed_cuts mid True ts) (directed_cuts mid False ts) U"

abbreviation "supply_limits mid ntot slots \<equiv>
  (ntot+1,2 * ntot+1,fst slots,Suc (D div grid_k Gr.en),128*grid_k Gr.en,
     snd slots,cut_width mid,512*peel_blocks Gr.en mid)"

lemma decode_wide:
  assumes X: "X \<subseteq> V" and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and order: "wide_order (cut_width mid) X (path_plan cs X d) d U ls rs"
  shows "sized_layout Ps (batch_assembly mid X cs)
      (supply_limits mid (length ls + length rs) (layout_arrays d ls rs U))"
proof -
  let ?tr = "path_plan cs X d"
  let ?w = "cut_width mid"
  let ?ks = "wide_children_array ls rs U d"
  let ?vs = "wide_outer_values ls rs U"
  let ?os = "wide_outer_array ls rs U"
  let ?pads = "wide_mid (group_pads ls) U (group_pads rs)"
  let ?xs = "wide_mid (wide_pairs ls) U (wide_pairs rs)"
  have kids: "deep_children X ?tr = map (\<lambda>K. (K,d)) ?pads"
    and outer: "pieces ?w (deep_exact X ?tr) = ?xs"
    using order unfolding wide_order_def by blast+
  have fin: "finite K" if "K \<in> set ?pads" for K
  proof -
    have z: "(K,d) \<in> set (deep_children X ?tr)" unfolding kids using that by force
    have sub: "K \<subseteq> X" using deep_child_within[OF z] by simp
    show ?thesis by (rule G.finite_sub[OF subset_trans[OF sub X]])
  qed
  have ef: "finite K" if "K \<in> set ?xs" for K
  proof -
    have front: "K \<in> set (pieces ?w (deep_exact X ?tr))" unfolding outer by (rule that)
    obtain i where i: "i < length (pieces ?w (deep_exact X ?tr))" "K = pieces ?w (deep_exact X ?tr)!i"
      using front[unfolded in_set_conv_nth] by blast
    have sub: "K \<subseteq> X" using pieces_sub[OF i(1)] unfolding i(2) deep_exact_verts .
    show ?thesis by (rule G.finite_sub[OF subset_trans[OF sub X]])
  qed
  have eq: "map (\<lambda>(vs,e). (set vs,e)) ?ks = deep_children X ?tr"
    unfolding kids map_map by (rule map_cong[OF refl]) (simp add: fin)
  have sets: "map set ?vs = ?xs" unfolding map_map by (rule map_idI) (simp add: ef)
  have no: "length ?vs \<le> 2 * Suc (length ls + length rs)" by (simp add: wide_array_sizes)
  have out: "map outer_decode (map Some ?os) = tagged_pieces ?w (deep_exact X ?tr)"
    by (subst wnumber_result[OF no], subst sets, subst outer[symmetric], rule number_cores_exact)
  have sr: "\<forall>z\<in>set ?os. sorted_wrt (<) (snd z)"
  proof -
    have "\<forall>vs\<in>set ?vs. sorted_wrt (<) vs" by (rule all_sorted_images(1))
    then have "\<forall>vs\<in>set (map snd ?os). sorted_wrt (<) vs" unfolding core_values .
    then show ?thesis by (simp only: set_map; blast intro: imageI)
  qed
  let ?nd = "(map Some ?ks,Suc (D div grid_k Gr.en),128*grid_k Gr.en,
     map Some ?os,?w,512*peel_blocks Gr.en mid)"
  have abs: "nabs (wnab Ps ?nd) = batch_assembly mid X cs"
    unfolding nabs_def wnab_def deep_band_node_def prod.case rnode.case
    using eq out by (simp add: outer_decode_def comp_def ps(2))
  have sr': "nsorted (wnab Ps ?nd)" using sr ps(1) all_sorted_images(2)[of d "?pads"] by (simp add: nsorted_def wnab_def)
  have full: "wnode_full ?nd" by (auto simp: wnode_full_def)
  have len: "length (node_kids (batch_assembly mid X cs)) = length ls + length rs+1"
    "length (node_outer (batch_assembly mid X cs)) = 2*(length ls + length rs)+1"
    unfolding abs[symmetric] nabs_def wnab_def prod.case rnode.case by (simp_all add: wide_array_sizes)
  show ?thesis by (simp only: sized_node_def prod.case fst_conv snd_conv sr' full len abs simp_thms)
qed

lemma wide_assembly:
  "batch_assembly False X (grid_cuts X Gr.en) = grid_wide X Gr.en"
  unfolding grid_wide_def cut_width_eq by (simp only: L_band if_False)

theorem packed_batch_node:
  assumes X: "X \<subseteq> V" and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and hist: "stored_history X (grid_cuts X Gr.en) ts U"
  shows "sized_layout Ps (batch_assembly mid X (grid_cuts X Gr.en)) (supply_limits mid (length ts) (packed_batch mid ts U))"
  using decode_wide[OF X ps stored_order[OF hist]] unfolding cut_split_length .

end

end
