section \<open>Charging the row and slot counts of the merge schedules\<close>
theory Schedule_Cost
  imports "Mikan_Node_Dispatch.Dispatch_W"
begin

abbreviation "upper_layer nd \<equiv> (node_outer nd,band_width nd,outer_limit nd)"
abbreviation "store_middle nd \<equiv> Some (upper_layer nd)"

lemma schedule_slots:
  "Suc (length (layer_pieces P tree w)) = 2 * length (deep_children Q tree)"
  proof (induction tree arbitrary: P Q)
  case (Deep_Cut h r out p lo hi)
  note a = Deep_Cut.IH(1)[of "{v\<in>P. h v \<le> r}" "low_pad Q h r out p"]
  note b = Deep_Cut.IH(2)[of "{v\<in>P. r < h v}" "high_pad Q h r out p"]
  show ?case unfolding deep_exact.simps tagged_pieces.simps deep_children.simps
    length_append length_Cons length_map by (simp only: distrib_left a[symmetric] b[symmetric] add_Suc add_Suc_right)
qed simp

lemma schedule_path_slots:
  "length (deep_children Q (path_plan cs P d)) = Suc (length cs)"
  by (induction cs arbitrary: P Q) (auto split: prod.splits if_splits)

lemma schedule_leaves:
  "length (leaves (deep_exact P tree)) = length (leaves (deep_exact Q tree))"
  by (induction tree arbitrary: P Q) (auto intro: arg_cong2[where f="(+)" ])

lemma schedule_restrict:
  "layer_pieces (X \<inter> U) tree w = trim_rows U (layer_pieces X tree w)"
proof (induction tree arbitrary: X)
  case (Deep_Cut h r out p lo hi)
  have lo: "{v\<in>X \<inter> U. h v \<le> r} = {v\<in>X. h v \<le> r} \<inter> U" by blast
  have hi: "{v\<in>X \<inter> U. r < h v} = {v\<in>X. r < h v} \<inter> U" by blast
  have a: "band w h r (A \<inter> U \<union> B \<inter> U) = band w h r (A \<union> B) \<inter> U" for A B by (auto simp: band_def)
  have b: "length (leaves (deep_exact ({v\<in>X. h v \<le> r} \<inter> U) lo)) =
      length (leaves (deep_exact {v\<in>X. h v \<le> r} lo))" by (rule schedule_leaves)
  show ?case by (simp only: deep_exact.simps tagged_pieces.simps map_append list.map
       lo hi Deep_Cut.IH deep_exact_verts a b map_map comp_def map_prod_def case_prod_unfold prod.sel id_apply)
qed simp

lemma schedule_subset:
  "\<forall>z\<in>set (layer_pieces X tree w). snd z \<subseteq> X"
  using pieces_union[of w "deep_exact X tree"] unfolding tagged_pieces_sets[symmetric] deep_exact_verts
  by fastforce

context nested_word_ram
begin

lemma schedule_volume:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and ks: "B.kids_ok X ks"
  shows "child_volume G.vol ks \<le> 2 * G.vol X"
proof -
  have L: "0 < real L" and d: "1 \<le> d" using G.L_pos diam by simp_all
  let ?phi = "\<lambda>(K,e). Phi L (G.vol K) (real e)"
  have le: "real (G.vol (fst z)) \<le> ?phi z" if z: "z\<in>set ks" for z
  proof -
    have "1 \<le> snd z" using bspec[OF conjunct1[OF ks] z] by (cases z) auto
    then show ?thesis unfolding case_prod_unfold by (intro Phi_ge[OF L G.nat_real_cases]) simp
  qed
  have child: "real (child_volume G.vol ks) \<le> sum_list (map ?phi ks)"
    unfolding real_sum_list map_map comp_def by (rule sum_list_mono[OF le])
  have m: "1 \<le> real (G.vol X)" using G.vol_pos[OF X] by simp
  have cap: "density L (G.vol X) d \<le> 143/128"
    by (rule density_bounds(2)[OF L m G.log_vol_le[OF X] _ G.log_d_le[OF d diam(2)]]) (use d in simp)
  have upper: "Phi L (G.vol X) d \<le> (143/128)*real (G.vol X)"
    using mult_right_mono[OF cap, of "real (G.vol X)"] by (simp only: density_def Phi_def mult_ac; simp)
  show ?thesis using child upper conjunct2[OF conjunct2[OF ks]] by linarith
qed

lemma cap_counts:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "length (node_kids (cap_node X depth R)) \<le> 4 * G.vol R + 1"
    "length (node_outer (cap_node X depth R)) \<le> 8 * G.vol R + 1"
proof -
  note count = cap_child_count[where depth_bits=depth, OF X inv R]
  have n: "length (grid_kids X depth R) \<le> 4 * G.vol R + 1"
    using count unfolding vacant_def by (cases "R={}"; simp; arith)
  show "length (node_kids (cap_node X depth R)) \<le> 4 * G.vol R + 1"
    unfolding cap_node_def deep_band_node_def band_node.sel by (rule n)
  show "length (node_outer (cap_node X depth R)) \<le> 8 * G.vol R + 1"
    unfolding cap_node_def deep_band_node_def band_node.sel
    using schedule_slots[where P=R and Q=R and tree="grid_plan X depth R" and w=cap_peel] n by linarith
qed

end

context nested_word_ram
begin

abbreviation "wide_extra X \<equiv> store_middle (full_middle X)"
abbreviation "inner_extra X \<equiv> map_option (\<lambda>S. upper_layer (narrow_node (rest_set X) S)) (grid_end X Gr.en)"
abbreviation "inner_units X \<equiv> merge_units G.vol (grid_inner X Gr.en) (inner_extra X)"
abbreviation "wide_units X \<equiv> merge_units G.vol (grid_wide X Gr.en) (wide_extra X)"
abbreviation "short_units X \<equiv> merge_units G.vol (small_node X) None"

lemma middle_assembly:
  "full_middle X = deep_band_node X (grid_plan_wide X Gr.en)
    (Suc (D div grid_k Gr.en)) (grid_mid_width Gr.en)
      (128*grid_k Gr.en) (512*grid_mid_count Gr.en)"
  unfolding cut_width_eq by (simp only: L_band if_True)

lemma schedule_middle:
  "scheduled_layers (grid_wide X Gr.en) (wide_extra X) = [grid_middle X Gr.en]"
proof -
  let ?U = "band_union (node_outer (grid_wide X Gr.en))"
  have sub: "?U \<subseteq> X" unfolding grid_wide_def deep_band_node_def band_node.sel by (rule layer_pieces_sub)
  have eq: "trim_rows ?U (layer_pieces X plan w) = layer_pieces ?U plan w" for plan w
    using schedule_restrict[where X=X and U="?U" and tree=plan and w=w] sub by (simp add: Int_absorb1)
  show ?thesis unfolding middle_assembly
    unfolding deep_band_node_def band_node.sel scheduled_layers.simps
      middle_layer_def deep_layer_def eq by simp
qed

lemma schedule_residual:
  "scheduled_layers (grid_inner X Gr.en) (inner_extra X) = grid_residual_layers X Gr.en"
proof (cases "grid_end X Gr.en")
  case None then show ?thesis by (simp add: grid_residual_layers_def)
next
  case (Some T)
  let ?U = "band_union (node_outer (grid_inner X Gr.en))"
  have sub: "?U \<subseteq> rest_set X" unfolding grid_inner_def Some option.case
    Wide.thin_node_def deep_band_node_def band_node.sel by (rule layer_pieces_sub)
  have eq: "trim_rows ?U (layer_pieces (rest_set X) plan w) = layer_pieces ?U plan w" for plan w
    using schedule_restrict[where X="rest_set X" and U="?U" and tree=plan and w=w] sub by (simp add: Int_absorb1)
  show ?thesis unfolding grid_residual_layers_def Some option.case option.map
    unfolding deep_band_node_def band_node.sel scheduled_layers.simps
      middle_layer_def deep_layer_def eq by simp
qed

lemma inner_admissible:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "admissible_schedule E c d (grid_inner X Gr.en) (inner_extra X)"
proof -
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  note plan = grid_inner_post[OF X inv M e]
  show ?thesis unfolding admissible_schedule_def schedule_residual
    apply (intro conjI plan(2) grid_residual_lawful[OF X inv M e])
    unfolding plan(1)
    by (cases "grid_end X Gr.en") (simp_all add: deep_band_node_def schedule_subset)
qed

lemma wide_admissible:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "admissible_schedule E c d (grid_wide X Gr.en) (wide_extra X)"
proof -
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  show ?thesis unfolding admissible_schedule_def schedule_middle
    apply (intro conjI grid_wide_lawful[OF X inv M e] grid_middle_lawful[OF X inv M e])
    unfolding secondary_rows.simps middle_assembly grid_wide_def deep_band_node_def band_node.sel
    by (rule schedule_subset)
qed

lemma pieces_narrow:
  fixes u ww :: nat
  assumes ww: "u \<le> ww" and sub: "verts tr \<subseteq> V"
  shows "sum_list (map G.vol (pieces u tr)) \<le> sum_list (map G.vol (pieces ww tr))"
using sub
proof (induction tr)
  case (Cut h r lo hi)
  have le: "G.vol (band u h r (verts lo \<union> verts hi)) \<le> G.vol (band ww h r (verts lo \<union> verts hi))"
    using ww Cut.prems by (intro G.vol_mono) (auto simp: band_def)
  show ?case unfolding pieces.simps map_append list.map sum_list_append sum_list.Cons
    by (intro add_mono Cut.IH le) (use Cut.prems in auto)
qed simp

lemma middle_volume:
  assumes X: "X \<subseteq> V"
  shows "exact_volume G.vol (node_outer (full_middle X)) \<le>
       frontier_bill G.vol (grid_wide X Gr.en) [grid_middle X Gr.en]"
proof -
  let ?N = "grid_wide X Gr.en"
  have g: "grid_count Gr.en \<le> grid_mid_count Gr.en"
    using mult_le_mono1[OF grid_counts_pos(2)[unfolded Suc_le_eq[symmetric]], of "grid_count Gr.en"] by simp
  have w: "grid_mid_width Gr.en \<le> D div (4 * grid_count Gr.en)"
    by (rule div_le_mono2) (rule mult_le_mono2[OF g] | simp add: capped_count_def)+
  have sub: "verts (deep_exact X (grid_plan_wide X Gr.en)) \<subseteq> V" using X by simp
  have "exact_volume G.vol (node_outer (full_middle X)) \<le> exact_volume G.vol (node_outer ?N)"
    unfolding middle_assembly grid_wide_def
    unfolding deep_band_node_def band_node.sel
      map_map[symmetric] tagged_pieces_sets by (rule pieces_narrow[OF w sub])
  also have "\<dots> \<le> frontier_bill G.vol ?N [grid_middle X Gr.en]"
    unfolding frontier_bill_def layers_bill.simps by simp
  finally show ?thesis .
qed

lemma residual_volume:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "exact_volume G.vol (secondary_rows (inner_extra X)) \<le> grid_inner_bill X Gr.en"
    "length (secondary_rows (inner_extra X)) \<le> 5 * G.vol X"
proof -
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  have sub: "verts (deep_exact (rest_set X) plan) \<subseteq> V" for plan
    using subset_trans[OF grid_wide_plan(2)[OF X inv M e] X] by simp
  show "exact_volume G.vol (secondary_rows (inner_extra X)) \<le> grid_inner_bill X Gr.en"
  proof (cases "grid_end X Gr.en")
    case None then show ?thesis by simp
  next
    case (Some T)
    have "exact_volume G.vol (secondary_rows (inner_extra X)) \<le> exact_volume G.vol (node_outer (grid_inner X Gr.en))"
      unfolding grid_inner_def Some option.case option.map Wide.thin_node_def deep_band_node_def
        band_node.sel secondary_rows.simps map_map[symmetric] tagged_pieces_sets
      by (rule pieces_narrow[OF pair_width(2) sub])
    also have "\<dots> \<le> grid_inner_bill X Gr.en" unfolding frontier_bill_def layers_bill.simps by simp
    finally show ?thesis .
  qed
  show "length (secondary_rows (inner_extra X)) \<le> 5 * G.vol X"
    using M by (cases "grid_end X Gr.en") (simp_all add: Wide.thin_plan_def deep_band_node_def)
qed

lemma wide_lengths:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "length (wide_kids X) \<le> G.vol X + 1"
   "length (node_outer (grid_wide X Gr.en)) \<le> 2*G.vol X + 1"
   "length (node_outer (full_middle X)) \<le> 2*G.vol X + 1"
proof -
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  have cuts: "length (grid_cuts X Gr.en) \<le> G.vol X"
    using grid_path_length[OF grid_output(1)[OF X inv M e] X] by arith
  show "length (wide_kids X) \<le> G.vol X + 1"
    unfolding grid_wide_def deep_band_node_def band_node.sel schedule_path_slots using cuts by simp
  have slots: "length (layer_pieces X (grid_plan_wide X Gr.en) w) \<le> 2*G.vol X + 1" for w
    using schedule_slots[where tree="grid_plan_wide X Gr.en" and P=X and Q=X and w=w,
             unfolded schedule_path_slots] cuts by arith
  show "length (node_outer (grid_wide X Gr.en)) \<le> 2*G.vol X + 1"
   "length (node_outer (full_middle X)) \<le> 2*G.vol X + 1"
    unfolding grid_wide_def middle_assembly deep_band_node_def band_node.sel by (rule slots)+
qed

end

context nested_word_ram
begin

lemma schedule_ordinary:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "short_units X \<le> merge_bill G.vol (small_node X) + 17*G.vol X"
    "length (node_kids (small_node X)) \<le> 5*G.vol X"
proof -
  have ne: "X \<noteq> {}" using M by (auto simp: G.vol_def)
  note vol = schedule_volume[OF X ne small_kids[OF X inv]]
  note slots = cap_counts[OF X inv subset_refl, where depth=1]
  show "short_units X \<le> merge_bill G.vol (small_node X) + 17*G.vol X"
    unfolding regular_units using slots vol M by linarith
  show "length (node_kids (small_node X)) \<le> 5*G.vol X" using slots(1) M by linarith
qed

lemma inner_counts:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "length (grid_inner_requests X Gr.en) \<le> 5*G.vol X"
    "length (node_outer (grid_inner X Gr.en)) \<le> 9*G.vol X"
proof -
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  note sub = grid_wide_plan(2)[OF X inv M e]
  note v = G.vol_mono[OF sub X]
  note slots = cap_counts[OF X inv sub, where depth=Gr.tn]
  have thin: "length (node_kids (Wide.thin_node P T)) = 3"
    "length (node_outer (Wide.thin_node P T)) = 5" for P T
    by (simp_all add: Wide.thin_node_def Wide.thin_plan_def deep_band_node_def)
  show "length (grid_inner_requests X Gr.en) \<le> 5*G.vol X"
    "length (node_outer (grid_inner X Gr.en)) \<le> 9*G.vol X"
    using slots M v unfolding grid_inner_def
    by (cases "grid_end X Gr.en"; simp only: option.case thin; linarith)+
qed

lemma schedule_requests:
  "grid_requests X Gr.en =
    grid_inner_requests X Gr.en @ outside (rest_set X) (wide_kids X)"
proof -
  have U: "node_domain (grid_inner X Gr.en) = rest_set X"
    by (cases "grid_end X Gr.en")
      (simp_all add: grid_inner_def cap_node_def Wide.thin_node_def deep_band_node_def)
  show ?thesis by (simp only: grid_shape_def deep_requests.simps U)
qed

lemma schedule_grid_volume:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "child_volume G.vol (grid_inner_requests X Gr.en) +
          child_volume G.vol (wide_kids X) \<le> 3 * G.vol X"
proof -
  let ?cs = "grid_cuts X Gr.en"
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  have ne: "X \<noteq> {}" using M by (auto simp: G.vol_def)
  note path = grid_output(1)[OF X inv M e]
  note v = G.vol_mono[OF grid_wide_plan(2)[OF X inv M e] X]
  note sum = schedule_volume[OF X ne grid_kids_ok[OF X inv M e]]
  have wide: "child_volume G.vol (wide_kids X) =
        G.vol (rest_set X) + (\<Sum>K\<leftarrow>grid_pads X Gr.en. G.vol K)"
    using wide_pad_sum[where select=read_cut and cs="?cs" and A=X and d=d and f=G.vol]
    unfolding cut_path_result(2)[OF path] grid_wide_def deep_band_node_def band_node.sel
    by (simp only: case_prod_unfold comp_def)
  have top: "child_volume G.vol (grid_requests X Gr.en) =
      child_volume G.vol (grid_inner_requests X Gr.en) + (\<Sum>K\<leftarrow>grid_pads X Gr.en. G.vol K)"
    using grid_request_sum[OF X inv M e, where f="\<lambda>K k. G.vol K"]
    by (simp only: case_prod_unfold comp_def)
  show ?thesis unfolding wide using v sum[unfolded top] by linarith
qed

lemma schedule_grid:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "inner_units X + wide_units X \<le> 2 * grid_merges X Gr.en + 32 * G.vol X"
    "length (grid_requests X Gr.en) \<le> 7 * G.vol X"
proof -
  note inner = inner_counts[OF X inv M]
  note wide = wide_lengths[OF X inv M]
  note copy = middle_volume[OF X]
  note vol = schedule_grid_volume[OF X inv M]
  note narrow = residual_volume[OF X inv M]
  have i: "inner_units X = grid_inner_bill X Gr.en +
    side_charge G.vol (grid_inner_requests X Gr.en) (node_outer (grid_inner X Gr.en)) +
    length (secondary_rows (inner_extra X)) + exact_volume G.vol (secondary_rows (inner_extra X))"
    unfolding merge_units_def schedule_residual by (rule refl)
  have j: "wide_units X = frontier_bill G.vol (grid_wide X Gr.en) [grid_middle X Gr.en] +
    side_charge G.vol (wide_kids X) (node_outer (grid_wide X Gr.en)) +
    length (node_outer (full_middle X)) + exact_volume G.vol (node_outer (full_middle X))"
    unfolding merge_units_def schedule_middle secondary_rows.simps by (rule refl)
  show "inner_units X + wide_units X \<le> 2 * grid_merges X Gr.en + 32 * G.vol X"
    unfolding i j distrib_left using inner wide M vol copy narrow by linarith
  show "length (grid_requests X Gr.en) \<le> 7 * G.vol X"
    unfolding schedule_requests length_append using inner(1) wide(1) M
      length_filter_le[where P="\<lambda>z. fst z \<noteq> rest_set X" and xs="wide_kids X"] by linarith
qed

end

end
