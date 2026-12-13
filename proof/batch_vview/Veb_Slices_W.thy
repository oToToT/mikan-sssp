section \<open>Reading slices from the two-grid search\<close>
theory Veb_Slices_W
  imports "Mikan_Batch_Vdouble.Veb_Recover_W" "Mikan_Batch_Gridheavy.Thin_Records"
begin

lemma vlight_range:
  assumes picked: "capped_pick L M G s test n = Some (Light_Cut k i)"
  shows "G \<le> i" "i+G \<le> 4*G*n"
proof -
  obtain u where h: "block_of (Light_Cut k i) = u"
    and heavy: "test (s (4*G*Suc u)) \<longrightarrow> Light_Cut k i = Heavy_Block u"
    and cut: "\<not> test (s (4*G*Suc u)) \<longrightarrow>
      (\<exists>l. List.find (band_cut_test L M G s) [4*G*u+G..<4*G*u+3*G] = Some l \<and>
      Light_Cut k i = Light_Cut u l)"
    by (rule batch_pick_parts[OF picked]) blast
  have "List.find (band_cut_test L M G s) [4*G*u+G..<4*G*u+3*G] = Some i"
    using heavy cut by auto
  then have pos: "4*G*u+G \<le> i" "i < 4*G*u+3*G" by (auto simp: find_Some_iff)
  have "i+G \<le> block_end G (Light_Cut k i)" unfolding block_end_def h mult_Suc_right using pos by arith
  then show "i+G \<le> 4*G*n" by (rule order_trans[OF _ batch_end_le[OF picked]])
  show "G \<le> i" using pos by arith
qed

context vseed_rows
begin

abbreviation "peel_width \<equiv> D*Gr.G1 div S.den"

lemma heavy_thin_trace:
  assumes p: "recovered m stamp s" and heavy: "win = None"
  shows "thin_trace U seed_ids out (visible s out)"
proof -
  obtain h where tr: "S.cert out h (map hrec (snd (vkept s out)))" using p unfolding recovered_def by blast
  show ?thesis unfolding thin_trace_def
    apply (intro conjI)
      apply (use tr[unfolded seed_trace_def] in blast)
     apply (use tr[unfolded seed_trace_def] in blast)
    by (intro allI impI, rule heavy_visible[OF p heavy], assumption)
qed

lemma light_cut:
  assumes chosen: "win = Some out" and ch: "S.choice out = Light_Cut l i" and cut: "full = Some z"
  shows "z = S.A.as_cut out (S.radius i) (S.radius (Suc i))"
proof -
  have s: "vside out = Some (z,charge)" using selected_side[unfolded chosen option.case cut] by blast
  note d = S.direction[where out=out, unfolded direction_eq ch band_choice.case]
  show ?thesis using trans[OF s[symmetric] d] by (simp only: option.inject prod.inject; blast)
qed

lemma light_grid:
  assumes ch: "S.choice out = Light_Cut l i"
  shows "peel_width \<le> S.radius i" "S.radius i + peel_width \<le> S.radius (i+Gr.G1)"
    "S.radius (Suc i) \<le> S.radius (i+Gr.G1)" "S.radius (i+Gr.G1) \<le> D"
    "i+1 \<le> S.den"
proof -
  note bounds = vlight_range[OF S.picked[where out=out, unfolded ch]]
  have pos: "1 \<le> Gr.G1" by simp
  show "peel_width \<le> S.radius i" using grid_mono[OF bounds(1), of D S.den] unfolding grid_def .
  show "S.radius i + peel_width \<le> S.radius (i+Gr.G1)" by (rule grid_step)
  show "S.radius (Suc i) \<le> S.radius (i+Gr.G1)" by (rule grid_mono) (use pos in arith)
  show "S.radius (i+Gr.G1) \<le> D" by (rule grid_cap[OF bounds(2)])
  show "i+1 \<le> S.den" by (rule order_trans[OF add_le_mono[OF order_refl pos] bounds(2)])
qed

lemma light_slices:
  assumes p: "recovered m stamp s" and chosen: "win = Some out" and ch: "S.choice out = Light_Cut l i"
    and cut: "full = Some z"
  defines "ps \<equiv> visible s out"
  shows "rabs ps (batch_slices ps (S.radius i) (S.radius (Suc i)) peel_width) =
    Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U peel_width z)"
proof -
  let ?r = "S.radius i" and ?q = "S.radius (Suc i)"
  note eq = light_cut[OF chosen ch cut]
  note a = light_grid[OF ch]
  have le: "?r \<le> ?q" by (rule grid_mono) simp
  have top: "?q \<le> 2*D" "?r+peel_width \<le> 2*D" using a(2-4) by arith+
  have core: "prefix_ball ps ?r = S.A.ball out ?r" and pad: "prefix_ball ps ?q = S.A.ball out ?q"
    unfolding ps_def by (rule light_visible[OF p chosen ch]; use a(2,3) in arith)+
  have peel: "prefix_band ps ?r peel_width = band peel_width (S.A.height out) (S.A.level out ?r) U"
    unfolding prefix_band_def S.A.band_level[OF top(2), symmetric] ps_def if_P[OF a(1)]
    by (intro arg_cong2[where f="(-)"] light_visible[OF p chosen ch] a(2)) (use a(2) in arith)
  note split = S.A.wide_ball_children[where out=out, OF subset_refl le top(1)]
  show ?thesis unfolding slice_sets[OF a(1)] pad peel core eq S.A.as_cut_def after_wide_cut.simps
      batch_pad.simps batch_band.simps split
    using split S.A.ball_sub[of out ?r] S.A.ball_sub[of out ?q] by (cases out rule: bool.exhaust; auto)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vseed_rows.heavy_thin_trace vseed_rows.light_slices})
  then () else error "Unexpected oracle in Veb_Slices_W"
\<close>

end
