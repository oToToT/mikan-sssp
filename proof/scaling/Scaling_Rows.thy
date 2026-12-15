section \<open>Price bounds and word sizes for scaling on compact rows\<close>
theory Scaling_Rows
  imports "Mikan_Correction.Correction_Time" Scaling_Edges_W
begin
hide_const (open) Correctness.cost

lemma mag_add_le: "mag ((a::int) + b) \<le> mag a + mag b"
proof -
  have "nat \<bar>a + b\<bar> \<le> nat (\<bar>a\<bar> + \<bar>b\<bar>)" by (rule nat_mono[OF abs_triangle_ineq])
  then show ?thesis by (simp add: nat_add_distrib)
qed

lemma mag_diff_le: "mag ((a::int) - b) \<le> mag a + mag b"
proof -
  have "nat \<bar>a - b\<bar> \<le> nat (\<bar>a\<bar> + \<bar>b\<bar>)" by (rule nat_mono[OF abs_triangle_ineq4])
  then show ?thesis by (simp add: nat_add_distrib)
qed

lemma mag_pow2_int: "mag ((2::int) ^ n) = 2 ^ n"
  by (simp add: nat_power_eq)

lemma mag_mult_int: "mag ((x::int) * y) = mag x * mag y"
  by (simp add: abs_mult nat_mult_distrib)

lemma mag_div_int: "0 < (a::int) \<Longrightarrow> mag (x div a) \<le> mag x"
proof -
  assume a: "0 < a"
  show ?thesis
  proof (cases "0 \<le> x")
    case True
    have "0 \<le> x div a" using True a by (simp add: pos_imp_zdiv_nonneg_iff)
    moreover have "x div a \<le> x" using zdiv_mono2[of x 1 a] True a by simp
    ultimately show ?thesis using True by simp
  next
    case False
    have "x div a < 0" using False a by (simp add: div_neg_pos_less0)
    moreover have "x \<le> x div a" using zdiv_mono2_neg[of x 1 a] False a by simp
    ultimately show ?thesis using False by simp
  qed
qed

lemma mag_absI: "\<bar>z\<bar> \<le> int B \<Longrightarrow> mag (z::int) \<le> B"
proof -
  assume a: "\<bar>z\<bar> \<le> int B"
  have "z \<le> int B" "- int B \<le> z" using a unfolding abs_le_iff by linarith+
  then show ?thesis unfolding mag_int_le by simp
qed

lemma mag_mult_div_int: "0 < (g::int) \<Longrightarrow> mag (g * (z div g)) \<le> mag z + mag g"
proof -
  assume g: "0 < g"
  have e: "g * (z div g) + z mod g = z" by (rule mult_div_mod_eq)
  have m: "0 \<le> z mod g" "z mod g < g" using g by simp_all
  have i: "int (mag z + mag g) = \<bar>z\<bar> + \<bar>g\<bar>" by simp
  have a: "z \<le> \<bar>z\<bar>" "- \<bar>z\<bar> \<le> z" "\<bar>g\<bar> = g" using g by simp_all
  have h1: "- (\<bar>z\<bar> + \<bar>g\<bar>) \<le> g * (z div g)" using e m a by linarith
  have h2: "g * (z div g) \<le> \<bar>z\<bar> + \<bar>g\<bar>" using e m a by linarith
  show ?thesis unfolding mag_int_le i using h1 h2 by simp
qed

lemma shift_fits:
  assumes "(2::nat)^j < max_snat LENGTH('l::len2)"
  shows "j < LENGTH('l)"
  using assms unfolding max_snat_def by (simp; arith)

definition price_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "price_bound n Y = 32 * (n+4) * (n+4) * (Y+1)"

text \<open>The envelope for one scaling run. Its first term covers the regional solver
  (\<open>solver_max\<close> with the cost bound \<open>4n+4\<close> of a correction), its second the
  prices and the final Dijkstra, its last the arc counters. It is monotone in every
  argument and only quadratic in the size, with the level count \<open>band_levels v\<close>
  as a separate factor.\<close>

definition scale_base :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "scale_base n m v = v + band_levels v + 1 + 8*n + m + (4*n+4)"

definition scale_max :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "scale_max n m v Y = (calc_limit (scale_base n m v) (band_levels v) + 8)^3 +
      (2 * (2*((4*n+4)+5*n+4) + m + 2^78 * Suc v ^ 3 + 1) + 1) +
      8 * (n+8) * (price_bound n Y + 4) + 2 * (m+2)"

lemma band_levels_mono:
  assumes "v \<le> w"
  shows "band_levels v \<le> band_levels w"
proof -
  have b: "band_bits v \<le> band_bits w" unfolding band_bits_def
    by (simp only: Suc_le_mono, intro div_le_mono diff_le_mono bits_mono assms)
  show ?thesis unfolding band_levels_def by (intro power_mono power_increasing b) simp_all
qed

lemma band_levels_small:
  assumes "v < 2^256"
  shows "band_levels v = 256"
proof -
  have a: "bits v \<le> 256" by (rule bits_le_of_less[OF assms])
  have b: "bits (bits v - 1) \<le> 8" by (rule bits_le_of_less) (use a in simp)
  have "bits (bits v - 1) - 1 < 8" using b by linarith
  then have c: "(bits (bits v - 1) - 1) div 8 = 0" by (rule div_less)
  show ?thesis unfolding band_levels_def band_bits_def c by simp
qed

lemma scale_base_mono:
  assumes "p \<le> n" "q \<le> m" "v \<le> w"
  shows "scale_base p q v \<le> scale_base n m w"
  unfolding scale_base_def using assms band_levels_mono[OF assms(3)] by simp

lemma correction_fits:
  assumes "Z \<le> 4*n+4"
  shows "solver_max n m v Z \<le> scale_max n m v Y"
proof -
  have u: "solver_base n m v Z \<le> scale_base n m v"
    unfolding solver_base_def scale_base_def using assms by (simp add: max_def)
  have c: "(calc_limit (solver_base n m v Z) (band_levels v) + 8)^3 \<le>
      (calc_limit (scale_base n m v) (band_levels v) + 8)^3"
    by (rule power_mono, rule add_right_mono, rule calc_limit_mono[OF u order_refl]) simp
  have t: "scale_time v \<le> 2^78 * Suc v ^ 3" by (rule scale_time_polynomial)
  have r: "2 * solver_credit n m v Z + 1 \<le> 2 * (2*((4*n+4)+5*n+4) + m + 2^78 * Suc v ^ 3 + 1) + 1"
    unfolding solver_credit_def using assms t by simp
  show ?thesis unfolding solver_max_def scale_max_def using c r by linarith
qed

lemma scale_polynomial:
  "scale_max n m v Y \<le> 2^133 * (n+m+v+(4*n+4)+1)^9 + 8 * (n+8) * (price_bound n Y + 4) + 2 * (m+2)"
proof -
  let ?s = "n+m+v+(4*n+4)+1"
  let ?b = "scale_base n m v"
  have L: "band_levels v \<le> 256 * Suc v"
    by (rule order_trans[OF band_levels_le], rule mult_le_mono2, simp add: bits_le)
  have sb: "?b \<le> 257 * ?s" using L unfolding scale_base_def by simp
  have p: "1 \<le> ?b" "band_levels v \<le> ?b" unfolding scale_base_def by simp_all
  have s1: "1 \<le> ?s" by simp
  have b3: "?b*(?b*?b) \<le> 257^3 * ?s^3"
  proof -
    have "?b^3 \<le> (257 * ?s)^3" by (rule power_mono[OF sb]) simp
    then show ?thesis by (simp only: power_mult_distrib power3_eq_cube mult.assoc)
  qed
  have a: "calc_limit ?b (band_levels v) + 8 \<le> 1000008 * 257^3 * ?s^3"
    using order_trans[OF calc_cubic[OF p] mult_le_mono2[OF b3]] by (simp only: mult.assoc)
  have cube: "(calc_limit ?b (band_levels v) + 8)^3 \<le> (1000008 * 257^3)^3 * ?s^9"
  proof -
    have "(calc_limit ?b (band_levels v) + 8)^3 \<le> (1000008 * 257^3 * ?s^3)^3"
      by (rule power_mono[OF a]) simp
    also have "\<dots> = (1000008 * 257^3)^3 * ?s^9"
      by (simp only: power_mult_distrib power_mult[symmetric]) simp
    finally show ?thesis .
  qed
  have k0: "(1000008 * 257^3)^3 \<le> (2::nat)^132" by simp
  have b: "?s^3 \<le> ?s^9" "?s \<le> ?s^9" "1 \<le> ?s^9"
    by (rule power_increasing, simp, rule s1, rule self_le_power, rule s1, simp, rule one_le_power[OF s1])
  have s: "Suc v ^ 3 \<le> ?s^9" by (rule order_trans[OF power_mono b(1)]) simp_all
  have r: "2 * (2*((4*n+4)+5*n+4) + m + 2^78 * Suc v ^ 3 + 1) + 1 \<le> 2^80 * ?s^9"
  proof -
    have x0: "2*((4*n+4)+5*n+4) + m + 1 \<le> 32 * ?s" by simp
    have x: "2*((4*n+4)+5*n+4) + m + 1 \<le> 32 * ?s^9"
      using x0 mult_le_mono2[OF b(2), of 32] by (rule order_trans)
    have y: "2^78 * Suc v ^ 3 \<le> 2^78 * ?s^9" by (rule mult_le_mono2[OF s])
    have e: "(2::nat)^80 = 2 * 2 * 2^78" by simp
    have "2 * (2*((4*n+4)+5*n+4) + m + 2^78 * Suc v ^ 3 + 1) + 1 \<le>
        2 * (32 * ?s^9) + 2 * (2^78 * ?s^9) + ?s^9"
      using x y b(3) unfolding distrib_left by linarith
    also have "\<dots> \<le> 2^80 * ?s^9" unfolding e by simp
    finally show ?thesis .
  qed
  have c: "(calc_limit ?b (band_levels v) + 8)^3 \<le> 2^132 * ?s^9"
    by (rule order_trans[OF cube mult_le_mono1[OF k0]])
  have k: "2^132 * ?s^9 + 2^80 * ?s^9 \<le> 2^133 * ?s^9"
    unfolding distrib_right[symmetric] by (rule mult_le_mono1) simp
  show ?thesis unfolding scale_max_def using c r k by linarith
qed

lemma price_room:
  assumes "scale_max n m v Y < max_snat LENGTH('l::len2)"
  shows "8 * (n+8) * (price_bound n Y + 4) < max_snat LENGTH('l)"
    "2 * (m+2) < max_snat LENGTH('l)"
  using assms unfolding scale_max_def by linarith+

lemma price_base: "4*n + 4 \<le> price_bound n Y" "Y \<le> price_bound n Y"
  "16*n*n*Y \<le> price_bound n Y"
  "4*n*Y \<le> price_bound n Y"
  unfolding price_bound_def distrib_right distrib_left mult.assoc by linarith+

locale scale_rows = packed_rows N st to eid ef et +
  staged_sssp N st to eid ef et W raw w T
  for N st to eid ef et W raw w T
begin

sublocale S: word_scaling V edges w W H.G.saved grid_tagged
proof
  show "finite V" by simp
  show "edges \<subseteq> V \<times> V" using find_arc(1,2) by auto
  show "H.G.saved \<le> Suc(bits(card V))" using H.G.certified_bits(1) by simp
  show "0 < card V" using npos by simp
  show "0 < W" by (rule H.G.wpos)
  show "-int W \<le> w u v" if "(u,v)\<in>edges" for u v
    using H.G.arcs[of u v "w u v"] that unfolding E by simp
  show "\<And>c p t. grid_tagged c=(Some p,t) \<Longrightarrow> feasible edges c V p" unfolding E by (rule grid_sound)
  show "\<And>c. restricted edges c \<Longrightarrow> (\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(grid_tagged c)\<noteq>None"
    unfolding E by (rule grid_complete)
qed

abbreviation "height \<equiv> Suc (bits N)"
abbreviation "shift_count \<equiv> height - H.G.saved"
abbreviation "round_count \<equiv> bits W + shift_count"

lemma arc_ids:
  assumes i: "i<arc_count"
  shows "(ef!i,et!i)\<in>edges" "ef!i<N" "et!i<N" "costs c!i=c (ef!i) (et!i)"
proof -
  show e: "(ef!i,et!i)\<in>edges" unfolding edges_def
    using nth_mem[of i "zip ef et"] i ends_len by simp
  show "ef!i<N" "et!i<N" by (rule find_arc[OF e])+
  show "costs c!i=c (ef!i) (et!i)" using i by (simp add: costs_def)
qed

lemma nrounds:
  "2 ^ height \<le> 4*N" "2 ^ shift_count \<le> 4*N" "2 ^ H.G.saved \<le> 4*N"
  "2 ^ round_count \<le> 8*N*W"
proof -
  have diff: "shift_count \<le> height" by simp
  show a: "2 ^ height \<le> 4*N" by (rule bits_pow_le[OF npos])
  show b: "2 ^ shift_count \<le> 4*N" by (rule order_trans[OF power_increasing[OF diff] a]) simp
  show "2 ^ H.G.saved \<le> 4*N"
    by (rule order_trans[OF power_increasing[OF H.G.certified_bits(1)] a]) simp
  show "2 ^ round_count \<le> 8*N*W" unfolding power_add
    using mult_le_mono[OF two_power_bits[OF H.G.wpos] b] by (simp add: algebra_simps)
qed

definition prices where
  "prices i p \<longleftrightarrow> (\<forall>u<N. \<bar>p u\<bar> \<le> int (2*N*(2^i-1)))"

lemma price_start: "prices 0 (\<lambda>_. 0)" by (simp add: prices_def)

lemma price_step:
  assumes "prices i p" "length ys=N" "\<And>u. u<N \<Longrightarrow> -2*int N \<le> ys!u \<and> ys!u \<le> 0"
  shows "prices (Suc i) (\<lambda>u. 2*p u + ys!u)"
proof -
  have two: "2^Suc i - 1 = 2*((2::nat)^i-1)+1" using one_le_power[of "2::nat" i] by (simp; arith)
  show ?thesis unfolding prices_def
  proof (intro allI impI)
    fix u assume u: "u<N"
    have "\<bar>p u\<bar> \<le> int (2*N*(2^i-1))" using assms(1) u unfolding prices_def by simp
    then show "\<bar>2*p u+ys!u\<bar> \<le> int (2*N*(2^Suc i-1))"
      using assms(3)[OF u] unfolding two distrib_left
      by (simp only: abs_le_iff of_nat_add of_nat_mult of_nat_numeral of_nat_1; linarith)
  qed
qed

end

lemma scale_intermediates:
  fixes j :: nat and x p q :: int
  assumes fit: "8 * (M+4) < max_snat LENGTH('l::len2)"
    and x: "mag x \<le> M" and p: "mag p \<le> M" and q: "mag q \<le> M"
    and shift: "j < LENGTH('l)"
  defines "b \<equiv> scale_div_pow2 x j + 2"
  shows "(2::int) \<in> sints LENGTH('l)" "x \<in> sints LENGTH('l)" "b \<in> sints LENGTH('l)"
    "2*p \<in> sints LENGTH('l)" "2*q \<in> sints LENGTH('l)"
    "b+2*p \<in> sints LENGTH('l)" "b+2*p-2*q \<in> sints LENGTH('l)"
proof -
  have two: "mag (2::int)=2" by simp
  have div: "mag (scale_div_pow2 x j) \<le> mag x"
    unfolding scale_div_pow2_def by (rule mag_div_int) simp
  have b: "mag b \<le> M+2" unfolding b_def
    by (rule order_trans[OF mag_add_le]) (use x div two in linarith)
  have m: "mag (2*p) \<le> 2*M" "mag (2*q) \<le> 2*M" unfolding mag_mult_int two
    using p q by linarith+
  have sum: "mag (b+2*p) \<le> M+2+2*M" by (rule order_trans[OF mag_add_le], rule add_mono[OF b m(1)])
  have sub: "mag (b+2*p-2*q) \<le> M+2+2*M+2*M"
    by (rule order_trans[OF mag_diff_le], rule add_mono[OF sum m(2)])
  show "(2::int) \<in> sints LENGTH('l)" "x \<in> sints LENGTH('l)" "b \<in> sints LENGTH('l)"
    "2*p \<in> sints LENGTH('l)" "2*q \<in> sints LENGTH('l)"
    "b+2*p \<in> sints LENGTH('l)" "b+2*p-2*q \<in> sints LENGTH('l)"
    apply (insert two x b m sum sub)
    by (rule scale_mag_fits[OF _ fit], arith)+
qed

locale scale_machine = scale_rows N st to eid ef et W raw w T
  for N st to eid ef et W raw w T +
  fixes Y :: nat and TY :: "'l::len2 itself"
  assumes sizes: "W \<le> Y" "mag raw \<le> Y" "mag (costs w) \<le> Y" "\<And>u. u<N \<Longrightarrow> mag (T u) \<le> 4*N"
    and room: "scale_max N arc_count volume Y < max_snat LENGTH('l)"
begin

abbreviation "M \<equiv> price_bound N Y"

lemma fits:
  "8*(N+8)*(M+4) < max_snat LENGTH('l)" "2*(arc_count+2) < max_snat LENGTH('l)"
  "8*(M+4) < max_snat LENGTH('l)" "N < max_snat LENGTH('l)" "arc_count < max_snat LENGTH('l)"
  "4*N+4 < max_snat LENGTH('l)" "W < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
  using price_room[OF room] sizes(1) price_base(1,2)[where n=N and Y=Y] unfolding distrib_left distrib_right by linarith+

lemma scale_shifts:
  "round_count < max_snat LENGTH('l)" "round_count < LENGTH('l)"
  "height < max_snat LENGTH('l)" "height < LENGTH('l)"
  "2^shift_count < max_snat LENGTH('l)" "2^H.G.saved < max_snat LENGTH('l)"
proof -
  have count: "2^round_count < max_snat LENGTH('l)"
    using nrounds(4) mult_le_mono2[OF sizes(1), of "4*N"] price_base(4)[of N Y] fits(3)
    unfolding distrib_left mult.assoc by linarith
  have h: "2^height < max_snat LENGTH('l)" using nrounds(1) fits(6) by linarith
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have small: "i < (2::nat)^i" for i using grow[of i] by linarith
  show "round_count < max_snat LENGTH('l)" "height < max_snat LENGTH('l)"
    by (rule less_trans[OF small count], rule less_trans[OF small h])
  show "round_count < LENGTH('l)" "height < LENGTH('l)" by (rule shift_fits[OF count], rule shift_fits[OF h])
  show "2^shift_count < max_snat LENGTH('l)" "2^H.G.saved < max_snat LENGTH('l)"
    using nrounds(2,3) fits(6) by linarith+
qed

lemma prices_bound:
  assumes i: "i \<le> round_count" and p: "prices i p" and u: "u < N"
  shows "mag (p u) \<le> M"
proof -
  have a: "mag (p u) \<le> 2*N*(2^i-1)" by (rule mag_absI) (use u p in \<open>simp add: prices_def\<close>)
  have b: "2^i-1 \<le> 8*N*W" using power_increasing[OF i, of "2::nat"] nrounds(4) by (simp; arith)
  have "mag (p u) \<le> 2*N*(8*N*Y)"
    by (rule order_trans[OF a], rule mult_le_mono2, rule order_trans[OF b], rule mult_le_mono2[OF sizes(1)])
  then show ?thesis using price_base(3)[of N Y] by (simp add: algebra_simps)
qed

lemma scaled_bound:
  assumes "mag (z::int) \<le> Y"
  shows "mag (z * H.G.a) \<le> M" "mag (H.G.a * z) \<le> M"
proof -
  have "mag z * 2^shift_count \<le> 4*N*Y" using mult_le_mono[OF assms nrounds(2)] by (simp add: mult.commute)
  then have v: "mag z * 2^shift_count \<le> M" by (rule order_trans[OF _ price_base(4)])
  show "mag (z * H.G.a) \<le> M" "mag (H.G.a * z) \<le> M"
    unfolding mag_mult_int mag_pow2_int by (rule v, subst mult.commute, rule v)
qed

lemma cost_fit:
  assumes p: "prices i p" "i \<le> round_count" and j: "j < round_count" and k: "k < arc_count"
  shows "wscale_cost_fit LENGTH('l) (costs w,ef,et,H.price p) (H.G.a,j,4*int N+4) k"
proof -
  note ids = arc_ids[OF k]
  have len: "length (costs w) = arc_count" by (simp add: costs_def)
  have c: "mag (costs w!k) \<le> Y" by (rule mag_nth_le[OF sizes(3)]) (simp only: len k)
  have jl: "j < LENGTH('l)" using j scale_shifts(2) by arith
  note ar = scale_intermediates[OF fits(3) scaled_bound(1)[OF c]
     prices_bound[OF p(2,1) ids(2)] prices_bound[OF p(2,1) ids(3)] jl]
  show ?thesis unfolding wscale_cost_fit_def prod.case Let_def
    by (simp add: ids(2,3) k len ends_len jl ar)
qed

end

end
