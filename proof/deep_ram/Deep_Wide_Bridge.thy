section \<open>The wide scan in the original distance coordinates\<close>
theory Deep_Wide_Bridge
  imports Deep_Reader Deep_Rebase Deep_Choice
begin

lemma rabs_rebased: "rabs (rebased a ps) x = rabs ps x"
proof -
  have same: "map snd (take i (rebased a ps)) = map snd (take i ps)" for i
    by (simp only: take_map[symmetric] rebased_snd)
  show ?thesis by (cases x) (simp_all only: rabs_def rside.case same)
qed

context rreader
begin

text \<open>The accepted index is at least G. Thus its translated radius
  is at least the peel width, and the lower boundary still corresponds
  to a prefix in the translated list. Agreement through the last grid
  point suffices to identify the chosen index.\<close>

lemma wide_original_radii:
  assumes records: "ps = rebased (6*D) active" and total: "vol_pts mass active \<le> T"
    and count: "n = wide_blocks L G e" and grid: "S = 4*G*n" and width: "w = D div (4*n)"
    and pos: "0 < L" "0 < G" "0 < T"
    and agree: "\<And>r. r \<le> 7*D \<Longrightarrow> prefix_weight mass active r = m r"
    and start: "T < 2^(2^e) * m (6*D)" and cap: "4 * m (7*D) \<le> T"
  obtains i where "choose_wide L T G (\<lambda>j. m (wide_radius D S j)) e = Some i"
    "G \<le> i" "i + G \<le> S"
    "rabs active (tval rwide_read) = Side_Light (prefix_ball active (wide_radius D S i))
       (prefix_ball active (wide_radius D S (Suc i))) (prefix_band active (wide_radius D S i) w)"
proof -
  have mass: "vol_pts mass ps \<le> T" using records total by simp
  have pS: "0 < S" using grid count pos(2) by (simp add: wide_blocks_def)
  have last: "wide_radius D S S = 7*D" using pS by (simp add: wide_radius_def)
  have eq: "wt j = m (wide_radius D S j)" if j: "j \<le> S" for j
  proof -
    have le: "wide_radius D S j \<le> 7*D" by (rule order.trans[OF wide_radius_mono[OF j] last[THEN eq_refl]])
    show ?thesis using agree[OF le] by (simp only: records rebased_prefix wide_radius_def)
  qed
  have left: "T < 2^(2^e) * wt 0" using start eq[OF zero_le] by (simp add: wide_radius_def)
  have right: "4*wt (4*G*n) \<le> T" unfolding grid[symmetric] eq[OF order_refl] last by (rule cap)
  obtain i where pick: "choose_wide L T G wt e = Some i" and i: "G \<le> i" "i+G \<le> 4*G*n"
    and read: "rabs ps (tval rwide_read) =
        Side_Light (prefix_ball ps (rad i)) (prefix_ball ps (rad (Suc i))) (prefix_band ps (rad i) w)"
    by (rule rwide_read_hit[OF mass count pos left right])
  have same: "choose_wide L T G wt e = choose_wide L T G (\<lambda>j. m (wide_radius D S j)) e"
    by (rule choose_wide_cong, rule eq) (simp add: grid count)
  have prod: "S = (4*n)*G" unfolding grid by (simp add: mult_ac)
  have w: "w \<le> rad i"
  proof -
    have "w = rad G" unfolding width prod using pos(2) by simp
    then show ?thesis using rad_mono[OF i(1)] by simp
  qed
  show ?thesis
    apply (rule that[OF pick[unfolded same] i(1) i(2)[folded grid]])
    using read by (simp only: records rabs_rebased rebased_prefix rebased_band[OF w] wide_radius_def)
qed

end

context band_ram
begin

text \<open>The wide grid uses strictly fewer blocks than the band grid.
  One spare block pays for the larger peel width even when the
  division rounds the old width down to zero.\<close>

lemma wide_reader_bounds:
  assumes C: "bconst B" and b: "6 \<le> b" and T: "0 < T" "T \<le> Tm"
  defines "n \<equiv> wide_blocks L B.bG (deep_exponent b)"
  shows "n < B.bN" "n \<le> B" "4*B.bG*Suc n \<le> B"
    "D * (4*B.bG*Suc n) + D div (4*n) \<le> B" "8*(T+1) \<le> B"
proof -
  let ?e = "deep_exponent b"
  have e: "?e < 7*b" using deep_exponent_range(2)[OF b] choice_word_bounds(2)[OF b] b by arith
  have pow: "(2::nat)^?e < 2^(7*b)" using e by simp
  have factor: "Suc ?e * (12*L div B.bG) \<le> 7*b * (12*L div B.bG)"
    by (rule mult_le_mono1) (use e in simp)
  show n: "n < B.bN" unfolding n_def wide_blocks_def B.bN_def band_blocks_def using pow factor by arith
  have den: "4*B.bG*Suc B.bN \<le> B" "D * (4*B.bG*Suc B.bN) + B.lw \<le> B"
    using C unfolding bconst_def by blast+
  have less: "4*B.bG*Suc n \<le> 4*B.bG*B.bN"
    by (rule mult_le_mono2) (use n in simp)
  have room: "4*B.bG*Suc n + 1 \<le> 4*B.bG*Suc B.bN"
    using less B.params_pos(1) by (simp only: mult_Suc_right; arith)
  show grid: "4*B.bG*Suc n \<le> B" using room den(1) by arith
  have "1*Suc n \<le> 4*B.bG*Suc n" by (rule mult_le_mono1) (use B.params_pos(1) in simp)
  then show "n \<le> B" using grid by simp
  show "D * (4*B.bG*Suc n) + D div (4*n) \<le> B"
  proof -
    have "D * (4*B.bG*Suc n) + D div (4*n) \<le> D * (4*B.bG*Suc n + 1)"
      by (simp only: distrib_left mult_1_right; intro add_left_mono div_le_dividend)
    also have "\<dots> \<le> D * (4*B.bG*Suc B.bN)" by (rule mult_le_mono2[OF room])
    also have "\<dots> \<le> B" using den(2) by arith
    finally show ?thesis .
  qed
  have "4*(T+1)*2 \<le> 4*(T+1)*(T+1)" by (rule mult_le_mono2) (use T(1) in simp)
  also have "\<dots> \<le> B" by (rule bconst_T[OF C T(2)])
  finally show "8*(T+1) \<le> B" by simp
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms rreader.wide_original_radii band_ram.wide_reader_bounds})
  then () else error "Unexpected oracle in the wide scan"
\<close>

end
