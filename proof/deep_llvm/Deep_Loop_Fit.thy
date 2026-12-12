section \<open>Word sizes for the retry loops on the compact graph\<close>
theory Deep_Loop_Fit
  imports Deep_Loop_Total
begin

text \<open>For a visited scale, the deep correction uses the same
  capped edge weights, tables and radix parameters as the band
  correction. This statement is about their values, irrespective
  of the choice of feasible potentials at earlier scales.\<close>

context band_scaling_ram
begin

lemma loop_round_parameters:
  assumes visit: "c \<in> set deep_scales" and B: "Bsc \<le> B"
    and range: "B < max_snat LENGTH('l::len2)"
  shows "band_word_ram N st to eid ef et r k kw lt c (costs c) ms vo bL bb btab Tm"
    "band_word_ram.BC N to r k kw (costs c) bL bb Tm B"
    "band_word_ram.SHw r k \<le> 1270 * Suc (floor_sqrt bandL)"
    "2^r < max_snat LENGTH('l)"
    "length ms = N"
    "6 \<le> bandb \<Longrightarrow> ntsum loop_epochs (deep_calls c (Suc (volume+4*N)) V (4*N)) \<le> B"
proof -
  note ok = deep_visited(1)[OF visit]
  obtain j q where capped: "c = Sb.capped j q" using deep_visited(2)[OF visit] by blast
  have mc: "mag (costs c) \<le> 4*N + 4"
    using wscale_round_capped_mag[OF ok[unfolded capped]] by (simp only: capped)
  have bc: "Bc \<le> B" "Tb \<le> B" using B unfolding Bsc_def by arith+
  note BW = wscale_round_band_word[OF ok]
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm by (rule BW)
  show "band_word_ram N st to eid ef et r k kw lt c (costs c) ms vo bL bb btab Tm" by (rule BW)
  show "Bw.BC B" "Bw.SHw \<le> 1270 * Suc (floor_sqrt bandL)"
    by (rule wscale_round_band_bounds(1,2)[OF ok mc bc])+
  have rk: "Suc RK.K \<le> B" using bc(1) unfolding Bc_def by arith
  show "2^r < max_snat LENGTH('l)" by (rule Bw.wscale_radix_fit(2)[OF le_less_trans[OF rk range]])
  show "length ms = N" by (simp add: ms[symmetric] masses_def)
  have part: "u \<le> 16 * (u+x) + y + 9" for u x y :: nat by (simp only: distrib_left; presburger)
  have cap: "Ab \<le> B" by (rule order_trans[OF part bc(2)[unfolded Tb_def]])
  show "6 \<le> bandb \<Longrightarrow> ntsum loop_epochs (deep_calls c (Suc (volume+4*N)) V (4*N)) \<le> B"
    by (rule order_trans[OF loop_epoch_bound[OF Bw.low] cap], assumption)
qed

lemma loop_call_context:
  assumes visit: "c \<in> set deep_scales"
    and at: "s \<in> Recursion_Cost.subtrees (deep_calls c (Suc (volume+4*N)) V (4*N))" and ne: "children s \<noteq> []"
  shows "deep_word_call N st to eid ef et r k kw lt c (costs c) ms vo bL bb btab Tm (piece s) (dpar s)"
proof -
  note BW = wscale_round_band_word[OF deep_visited(1)[OF visit]]
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm by (rule BW)
  have four: "1 \<le> 4*N" and Vn: "V \<noteq> {}" using npos by auto
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  note ok = deep_calls_ok[OF Bw.low subset_refl four inv Vn at]
  show ?thesis
    by (rule deep_word_call.intro[OF BW], rule deep_word_call_axioms.intro)
       (use ok ne in blast)+
qed

end

lemma loop_cube_fit:
  assumes W: "196 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "(4*wpub_budget n A+8)*(4*wpub_budget n A+8)*(4*wpub_budget n A+8) < max_snat LENGTH('l)"
proof -
  let ?x = "wpub_size n A" and ?B = "wpub_budget n A" and ?b = "bits (wpub_size n A)"
  have x1: "1 \<le> ?x" by simp
  have hx: "512*1 \<le> 512 * ?x" by (rule mult_le_mono2[OF x1])
  have "2 \<le> (512*1::nat)" by simp
  then have big: "2 \<le> ?B" by (rule le_trans[OF _ le_trans[OF hx wpub_budget_linear]])
  have D: "4*?B + 8 \<le> 8*?B"
  proof -
    have "4*?B + 8 \<le> 4*?B + 4*?B"
      by (rule add_left_mono) (use mult_le_mono2[OF big, of 4] in simp)
    also have "\<dots> = 8*?B" by (simp only: add_mult_distrib[symmetric]) simp
    finally show ?thesis .
  qed
  have X: "?x < (2::nat)^?b" by (rule less_two_power_bits)
  have b: "?x ^ 12 < ((2::nat)^?b) ^ 12" by (rule power_strict_mono[OF X]) simp_all
  have "(4*?B+8)*(4*?B+8)*(4*?B+8) \<le> (8*?B)*(8*?B)*(8*?B)" by (intro mult_le_mono D)
  also have "\<dots> = (8 * ?B)^3" by (simp add: power3_eq_cube)
  also have "\<dots> = (2^65 * ?x^4)^3" by (simp only: mult.assoc[symmetric]) simp
  also have "\<dots> = (2::nat)^195 * ?x^12" by (simp only: power_mult_distrib power_mult[symmetric]) simp
  also have "\<dots> < 2^195 * (2^?b)^12" by (rule mult_strict_left_mono[OF b]) simp
  also have "\<dots> = 2^(195+12*?b)" by (simp only: power_mult[symmetric] power_add[symmetric] mult.commute)
  also have "\<dots> \<le> max_snat LENGTH('l)"
    unfolding max_snat_def by (rule power_increasing) (use W in presburger, simp)
  finally show ?thesis .
qed

context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw
    "level_table rr (2 ^ rkw)" "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol
    "band_levels rvol" "band_bits rvol" S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

theorem loop_input_fit:
  assumes visit: "c \<in> set S.deep_scales" and W: "196 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "band_word_ram.BC rN rto rr rr rkw (S.costs c) (band_levels rvol) (band_bits rvol) rvol (wpub_budget n A)"
    "band_word_ram.SHw rr rr \<le> 1270 * Suc (floor_sqrt S.bandL)"
    "2^rr < max_snat LENGTH('l)" "rvol < length (btab_dp (Suc rvol))" "length S.masses = rN"
    "(4*wpub_budget n A+8)*(4*wpub_budget n A+8)*(4*wpub_budget n A+8) < max_snat LENGTH('l)"
    "6 \<le> S.bandb \<Longrightarrow> ntsum S.loop_epochs (S.deep_calls c (Suc (S.volume+4*rN)) S.V (4*rN)) \<le> wpub_budget n A"
proof -
  have bits: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l)" using W by arith
  note bound = R.loop_round_parameters[OF visit wpub_compact_linear_budgets(1)
      wpub_wide_linear[OF wpub_wide_from_bits[OF bits]]]
  show "band_word_ram.BC rN rto rr rr rkw (S.costs c) (band_levels rvol) (band_bits rvol) rvol (wpub_budget n A)"
    "band_word_ram.SHw rr rr \<le> 1270 * Suc (floor_sqrt S.bandL)"
    "2^rr < max_snat LENGTH('l)" "length S.masses = rN"
    by (rule bound(2-5))+
  show "rvol < length (btab_dp (Suc rvol))" using btab_dp[of "Suc rvol"] by simp
  show "(4*wpub_budget n A+8)*(4*wpub_budget n A+8)*(4*wpub_budget n A+8) < max_snat LENGTH('l)"
    by (rule loop_cube_fit[OF W])
  show "6 \<le> S.bandb \<Longrightarrow> ntsum S.loop_epochs (S.deep_calls c (Suc (S.volume+4*rN)) S.V (4*rN)) \<le> wpub_budget n A"
    by (rule bound(6), assumption)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_scaling_ram.loop_call_context unbounded_compaction.loop_input_fit})
  then () else error "Unexpected oracle in the word bounds for the retry loop"
\<close>

end
