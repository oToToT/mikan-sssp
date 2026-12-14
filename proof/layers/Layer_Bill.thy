section \<open>Paying for all passes over the source table\<close>
theory Layer_Bill
  imports Layer_Size
begin

abbreviation "upper_bill vol P os bo \<equiv> Suc bo * (vol P + exact_volume vol os)"
abbreviation "lower_bill vol ks bi U \<equiv> Suc bi * (vol U + bottom_volume vol ks U)"
abbreviation "side_charge vol ks os \<equiv> child_volume vol ks + length ks + length os + 1"

context layer_measure
begin

lemma price_ascending:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "ascend_price (sorted_list_of_set P) srcs (sorted_rows os) bo
       (active_band (sorted_list_of_set P) (sorted_rows os))
     \<le> 512 * (upper_bill vol P os bo + side_charge vol ks os)"
proof -
  have sub: "\<forall>z\<in>set os. snd z \<subseteq> Q" using layer_sets_sub(1)[OF ok] p by blast
  have m: "Suc bo * (row_size (sorted_list_of_set P) + target_work (sorted_rows os)) \<le>
     upper_bill vol P os bo" by (rule mult_le_mono2, rule add_mono[OF measured[OF p] outer_cost(1)[OF sub]])
  have r: "vol P + exact_volume vol os \<le> upper_bill vol P os bo" by simp
  have l: "length (active_band (sorted_list_of_set P) (sorted_rows os)) \<le> vol P"
    by (rule order_trans[OF length_filter_le listing[OF p]])
  show ?thesis using m r l child_cost
    by (simp only: length_map source_count distrib_left mult_Suc_right; linarith)
qed

lemma price_bottom:
  assumes ok: "layers_ok E c d ks P ((os,w,bo)#ls)" and p: "P \<subseteq> Q"
  shows "base_price (sorted_list_of_set P) srcs (sorted_rows os) bi
     \<le> 512 * (lower_bill vol ks bi (band_union os) + side_charge vol ks os) +
        8 * upper_bill vol P os bo"
proof -
  let ?os = "sorted_rows os"
  let ?U = "active_band (sorted_list_of_set P) ?os"
  have sub: "\<forall>z\<in>set os. snd z \<subseteq> Q" using layer_sets_sub(1)[OF ok] p by blast
  have h: "row_size ?U \<le> vol (band_union os)"
    unfolding union_active[OF ok p] by (rule measured[OF layer_sub(1)[OF ok p]])
  have m: "Suc bi * (row_size ?U + target_work (inner_targets srcs ?os)) \<le>
     lower_bill vol ks bi (band_union os)" by (rule mult_le_mono2, rule add_mono[OF h inner_cost[OF sub]])
  have r: "vol P + exact_volume vol os \<le> upper_bill vol P os bo" by simp
  have c: "length (inner_targets srcs ?os) = length srcs" by simp
  show ?thesis using m r listing[OF p] outer_cost(2)[OF sub] child_cost
    by (simp only: c length_map length_upt diff_zero source_count distrib_left; linarith)
qed

lemma price_one:
  assumes ok: "layers_ok E c d ks P [(os,w,bo)]" and p: "P \<subseteq> Q"
  shows "one_price (sorted_list_of_set P) srcs bi (sorted_rows os) bo \<le>
    1024 * ((lower_bill vol ks bi (band_union os) + upper_bill vol P os bo) + side_charge vol ks os)"
  using price_bottom[OF ok p] price_ascending[OF ok p] by (simp only: distrib_left; linarith)

lemma price_two:
  assumes ok: "layers_ok E c d ks Q [(os,w,bo),(ms,h,bm)]"
    and full: "\<forall>z\<in>set xs. snd z \<subseteq> Q" and clip: "trim_rows (band_union os) xs = ms"
  shows "long_price os bo xs bm \<le>
    2048 * ((lower_bill vol ks bi (band_union ms) + upper_bill vol (band_union os) ms bm +
      upper_bill vol Q os bo) + side_charge vol ks os + length xs + exact_volume vol xs)"
proof -
  note sub = layer_sub[OF ok subset_refl]
  have gs: "\<forall>z\<in>set xs. finite (snd z)" using full finite_layer by blast
  note U = union_active[OF ok subset_refl]
  note mid = sorted_band_rows[OF sub(2) gs, unfolded clip]
  have mok: "layers_ok E c d ks (band_union os) [(ms,h,bm)]" using ok unfolding layers_ok.simps by blast
  have len: "length ms = length xs" using clip[symmetric] by simp
  have r: "vol Q + exact_volume vol os \<le> upper_bill vol Q os bo" by simp
  have down: "descend_price (sorted_list_of_set Q) (sorted_rows os) (sorted_rows xs) \<le>
    32 * (upper_bill vol Q os bo + length os + length xs + 1 + exact_volume vol xs)"
    using r listing[OF subset_refl] outer_cost(2)[OF layer_sets_sub(1)[OF ok]] outer_cost(2)[OF full]
    by (simp only: length_map distrib_left; linarith)
  show ?thesis unfolding U mid
    using down price_one[OF mok sub(1)] price_ascending[OF ok subset_refl, unfolded U]
    by (simp only: len distrib_left; linarith)
qed

end
end
