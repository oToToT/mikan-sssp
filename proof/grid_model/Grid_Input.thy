section \<open>Summing the correction charges at the scales visited\<close>
theory Grid_Input
  imports Grid_Correction
begin

definition grid_bill where
  "grid_bill v = 3*(48000000+7*2^25)*real v*real (grid_rate (band_bits v) * band_levels v)"

context word_rows
begin

definition grid_scale_charge where
  "grid_scale_charge c = Recursion_Cost.tsum (grid_call_work c) (grid_calls c (Suc (volume+4*N)) V (4*N))"

theorem grid_scale_charge_bound:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "grid_scale_charge c \<le> grid_bill volume"
  unfolding grid_scale_charge_def grid_bill_def by (rule grid_correction_bill[OF low])

end

context staged_sssp
begin

interpretation Sgrid: word_scaling V H.G.E w W H.G.saved grid_tagged
proof
  show "finite V" by simp
  show "H.G.E \<subseteq> V\<times>V" using H.G.arcs by fastforce
  show "H.G.saved \<le> Suc (bits (card V))" using H.G.certified_bits(1) by simp
  show "0 < card V" using npos by simp
  show "0 < W" by (rule H.G.wpos)
  show "-int W \<le> w u v" if "(u,v) \<in> H.G.E" for u v using H.G.arcs[of u v "w u v"] that by simp
  show "\<And>c h t. grid_tagged c = (Some h,t) \<Longrightarrow> feasible H.G.E c V h" by (rule grid_sound)
  show "\<And>c. restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (grid_tagged c) \<noteq> None"
    by (rule grid_complete)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms grid_public_correct}) then ()
  else error "Two-grid correctness or scaling charges depend on an oracle"
\<close>

subsection \<open>Correction charges in the original input parameters\<close>

text \<open>The total charge uses the logarithm of the number of vertices
  even when the original edge list contains parallel edges. First bound
  the compact volume and then use its bit length to bound both grids.\<close>

text \<open>Use the full input size in the logarithms. The selected depth
is monotone despite both integer divisions and the factor b in its
denominator. This allows arbitrary shrinking during compaction.\<close>

lemma grid_rate_step:
  assumes a: "1 \<le> b"
  shows "grid_rate b \<le> grid_rate (Suc b)"
proof -
  interpret K: separate_grids b by (unfold_locales) (use a in simp)
  have "16*Suc b*2^(2*K.en) \<le> (256*(16*b))*K.tn^2"
    by (rule mult_le_mono) (use a in \<open>simp_all add: power_mult[symmetric] mult.commute[of 2 K.en]\<close>)
  also have "\<dots> \<le> 256*K.L"
    by (simp only: mult.assoc, rule mult_le_mono2) (use K.nested_balance(2) in \<open>simp only: mult.assoc\<close>)
  also have "\<dots> = ((2::nat)^Suc b)^8" by (simp add: power_mult_distrib)
  finally have "2*K.en \<le> deficit ((2^Suc b)^8) (16*Suc b)"
    by (rule deficit_ge[rotated]) simp
  then have le: "K.en \<le> nested_exponent (Suc b)" by (simp add: nested_exponent_def)
  show ?thesis unfolding grid_rate_def
    by (intro min.mono power_mono power_increasing mult_le_mono2 le) simp_all
qed

lemma grid_rate_mono:
  assumes a: "1 \<le> b" and le: "b \<le> c"
  shows "grid_rate b \<le> grid_rate c"
  using le
proof (induction c rule: dec_induct)
  case base show ?case by simp
next
  case (step c)
  have "1 \<le> c" using step a by arith
  show ?case by (rule order_trans[OF step.IH grid_rate_step[OF \<open>1 \<le> c\<close>]])
qed

definition grid_input_rate :: "nat \<Rightarrow> real" where
  "grid_input_rate n = 3*(48000000+7*2^25) * real (grid_rate (band_bits (4*(n*n))) * band_levels (4*(n*n)))"

lemma grid_volume_input:
  assumes n: "1 \<le> n" and vol: "v \<le> 3 * min m (n*n) + 1"
  shows "grid_bill v \<le> real (3 * min m (n*n) + 1) * grid_input_rate n"
proof -
  let ?u = "4 * (n*n)"
  have vu: "v \<le> ?u" using vol min.cobounded2[of m "n*n"] mult_mono[OF n n] by arith
  have b: "band_bits v \<le> band_bits ?u" unfolding band_bits_def
    by (simp only: Suc_le_mono, intro div_le_mono diff_le_mono bits_mono vu)
  have l: "band_levels v \<le> band_levels ?u" unfolding band_levels_def
    by (intro power_mono power_increasing b) simp_all
  have le: "grid_rate (band_bits v) * band_levels v \<le> grid_rate (band_bits ?u) * band_levels ?u"
    by (rule mult_le_mono[OF grid_rate_mono[OF band_levels_bound(2) b] l])
  have r: "3 * (48000000+7*2^25) * real v \<le>
           3 * (48000000+7*2^25) * real (3 * min m (n*n) + 1)"
    by (intro mult_left_mono) (use vol in simp_all)
  show ?thesis unfolding grid_bill_def grid_input_rate_def
    using mult_mono[OF r of_nat_mono[OF le]] by (simp only: mult_ac; simp)
qed

definition grid_log :: "real \<Rightarrow> real" where
  "grid_log x = max 1 (log 2 x)"

definition grid_order :: "nat \<Rightarrow> real" where
  "grid_order n = grid_log (real n) powr (3/2) / sqrt (grid_log (grid_log (real n)))"

lemma order_nonneg[simp]: "0 \<le> grid_order n"
  by (simp add: grid_order_def grid_log_def)

lemma double_log_le:
  assumes n: "0 < n" and nu: "n \<le> u"
  shows "grid_log (grid_log (real n)) \<le> 8*real (band_bits u)"
proof -
  let ?l = "grid_log (real n)"
  have pos: "0 < ?l" using n by (simp add: grid_log_def)
  have "log 2 (real n) \<le> log 2 ((2::real)^band_levels u)"
    by (rule iffD2[OF log_le_cancel_iff]) (use n of_nat_mono[OF order_trans[OF nu band_levels_bound(1)], where 'a=real] in auto)
  also have "\<dots> = real (band_levels u)" by (simp add: log_nat_power)
  finally have le: "?l \<le> (2::real)^(8*band_bits u)"
    unfolding grid_log_def band_levels_pow by simp
  have "log 2 ?l \<le> log 2 ((2::real)^(8*band_bits u))"
    by (rule iffD2[OF log_le_cancel_iff[OF _ pos _] le]) simp_all
  also have "\<dots> = 8*real (band_bits u)" by (simp add: log_nat_power)
  finally show ?thesis using band_levels_bound(2)[of u]
    by (simp only: grid_log_def max.bounded_iff; simp)
qed

lemma grid_input_rate_log:
  assumes n: "0 < n"
  shows "grid_input_rate n \<le> 2^52 * grid_order n"
proof -
  let ?u = "4*(n*n)" and ?k = "2 * bits n + 4" and ?l = "grid_log (real n)"
  let ?b = "band_bits ?u" and ?r = "sqrt (grid_log ?l)"
  interpret K: separate_grids ?b by (unfold_locales) (use band_levels_bound(2)[of ?u] in simp)
  have nu: "n \<le> ?u" using mult_le_mono2[of 1 n n] n by simp
  have b4: "bits 4 \<le> 3" by (rule bits_le_of_less) simp
  have "bits ?u \<le> bits 4 + (bits n + bits n)" using bits_mult[of 4 "n * n"] bits_mult[of n n] by linarith
  then have bits: "Suc (bits ?u) \<le> ?k" using b4 by linarith
  have l: "1 \<le> ?l" "log 2 (real n) \<le> ?l" by (simp_all add: grid_log_def)
  have k: "real ?k \<le> 8 * ?l" using bits_le_log_plus_one[OF n] l by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
  have x: "real K.L \<le> 2^11 * ?l"
    using of_nat_mono[OF order_trans[OF band_levels_le[of ?u] mult_le_mono2[OF bits]], where 'a=real] k
    by (simp only: band_levels_def of_nat_mult of_nat_numeral; simp; linarith)
  have y0: "real K.L \<le> (2^6)^2 * ?l" using x l by (simp; linarith)
  have y: "real K.G1 \<le> 2^6 * sqrt ?l"
    using real_sqrt_le_mono[OF y0]
    by (simp only: K.balances(2)[symmetric] of_nat_power real_sqrt_mult real_sqrt_abs abs_of_nonneg
         zero_le_power zero_le_numeral of_nat_0_le_iff)
  have p: "0 < ?r" by (simp add: grid_log_def)
  have r0: "grid_log ?l \<le> 4^2 * real ?b" using double_log_le[OF n nu] by (simp; linarith)
  have r: "?r \<le> 4*K.root_b" using real_sqrt_le_mono[OF r0] by (simp only: real_sqrt_mult real_sqrt_abs abs_of_nonneg zero_le_numeral)
  have h: "real K.unit_cost * ?r \<le> 16 * real K.G1"
  proof -
    have "real K.unit_cost * ?r \<le> (16*real K.tn)*(4*K.root_b)"
      by (rule mult_mono[OF _ r]) (use of_nat_mono[OF K.rate_bounds(3), where 'a=real] p in simp_all)
    also have "\<dots> = 16*(4*K.root_b*real K.tn)" by algebra
    also have "\<dots> \<le> 16 * real K.G1" by (rule mult_left_mono[OF K.nested_root(2)]) simp
    finally show ?thesis .
  qed
  have "grid_input_rate n * ?r =
         3*(48000000 + 7*2^25) * (real K.unit_cost * ?r) * real K.L"
    by (simp only: grid_input_rate_def band_levels_def of_nat_mult mult_ac)
  also have "\<dots> \<le> 2^31 * (16 * (2^6 * sqrt ?l)) * (2^11 * ?l)"
    by (rule mult_mono[OF mult_mono[OF _ order_trans[OF h mult_left_mono[OF y]]] x])
      (use p l in simp_all)
  also have "\<dots> = 2^52 * ?l powr (3/2)"
  proof -
    have half: "(3/2::real) = 1 + 1/2" by simp
    have nn: "0 \<le> ?l" using l by simp
    have "?l powr (3/2) = ?l * sqrt ?l"
      by (subst half) (simp only: powr_add powr_one[OF nn] powr_half_sqrt[OF nn])
    then show ?thesis by (simp add: algebra_simps)
  qed
  finally show ?thesis unfolding grid_order_def using p by (simp add: le_divide_eq)
qed

context unbounded_compaction
begin

interpretation Gs: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

end

end
