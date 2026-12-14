section \<open>Word lengths for prices and near-critical costs\<close>
theory Cycle_Price
  imports "Mikan_Cycle_Threshold.Cycle_Threshold" "Mikan_Scaling_Rows.Scaling_Rows"
begin
hide_const (open) Correctness.cost

definition cycle_limit :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cycle_limit n Y = 256 * (n+1) * (n+1) * (n+1) * (n+1) * (Y+1)"

context scale_rows
begin

abbreviation "cbits \<equiv> cycle_bits N"
abbreviation "ccount \<equiv> bits W + cbits"
abbreviation "cmult \<equiv> (2::int)^cbits"

lemma cbits_bound:
  "2^cbits \<le> 32*N*N*N"
  "2^ccount \<le> 64*N*N*N*W"
proof -
  have a: "((2::nat)^bits N)^3 \<le> (2*N)^3"
    by (rule power_mono[OF two_power_bits[OF npos]]) simp
  show x: "2^cbits \<le> 32*N*N*N" unfolding cycle_bits_def
    using a by (simp only: mult.commute[of 3 "bits N"] power_add power_mult
      power2_eq_square power3_eq_cube; simp add: mult_ac)
  show "2^ccount \<le> 64*N*N*N*W" unfolding power_add
    using mult_le_mono[OF two_power_bits[OF H.G.wpos] x] by (simp add: mult_ac)
qed

text \<open>The last parameter r counts how many blocks of 2 N remain available
  for this bit and for doubling.  It is 2 at the end of each iteration,
  4 immediately after doubling and 3 between the two attempts.\<close>
definition trial_size where
  "trial_size i r h p \<longleftrightarrow> (mag (h::int) \<le> 2*2^i \<and> (\<forall>u<N. mag (p u::int) + 2*N*r \<le> 4*N*2^i))"

lemma size_initial: "trial_size 0 2 2 (\<lambda>_.0)" by (simp add: trial_size_def)

lemma size_double:
  assumes ok: "trial_size i 2 h p"
  shows "trial_size (Suc i) 4 (2*h) (\<lambda>u. 2*p u)"
proof -
  have a: "mag h \<le> 2*2^i" and b: "\<And>u. u<N \<Longrightarrow> mag (p u) + 2*N*2 \<le> 4*N*2^i"
    using ok unfolding trial_size_def by blast+
  have "mag (2*p u)+2*N*4 \<le> 4*N*2^(Suc i)" if u: "u<N" for u
    using b[OF u] unfolding mag_mult_int by (simp add: mult_ac; linarith)
  then show ?thesis using a by (auto simp: trial_size_def mag_mult_int mult_ac)
qed

lemma size_probe:
  assumes ok: "S.admissible_price j h p" and pq: "trial_size i (Suc r) h p"
    and step: "S.probe j h p = (h',p')"
  shows "trial_size i r h' p'"
proof -
  have orig: "trial_size i r h p" using pq by (auto simp: trial_size_def)
  show ?thesis
  proof (cases "h\<le>2 \<or> grid_correct (S.probe_cost j h p) = None")
    case True
    then have "(h',p') = (h,p)" using step by (auto simp: S.probe_def split: if_splits)
    then show ?thesis using orig by simp
  next
    case False
    let ?c = "S.probe_cost j h p"
    have low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> ?c u v" by (rule S.probe_range(1)[OF ok])
    have checked: "list_all (\<lambda>z. -2 \<le> z) (costs ?c)" unfolding checked_costs using low by auto
    obtain ys where ys: "grid_solve ?c = Return ys"
      using False by (cases "grid_solve ?c") (auto simp: grid_correct_def checked)
    have corr: "grid_correct ?c = Some ((!) ys)"
      by (simp only: grid_correct_def checked ys if_True done_labels.simps option.map)
    have val: "valid_region edges ?c V [0..<N] ys" using grid_root_answer[where c="?c", OF low]
      by (simp only: ys region_answer_def mresult.case)
    have b: "mag (ys!u) \<le> 2*N" if "u<N" for u
      using val that unfolding valid_region_def mag_int_le by auto
    have eq: "h'=h-2" "p'=(\<lambda>u. p u + ys!u)" using False step by (auto simp: S.probe_def corr)
    have h: "mag h' \<le> 2*2^i" using pq False unfolding trial_size_def eq(1) mag_int_le by auto
    have f: "mag (p' u) + 2*N*r \<le> 4*N*2^i" if u: "u<N" for u
    proof -
      have "mag (p u) + 2*N*Suc r \<le> 4*N*2^i" using pq u unfolding trial_size_def by blast
      then show ?thesis using b[OF u] mag_add_le[of "p u" "ys!u"] unfolding eq by (simp add: mult_Suc_right; linarith)
    qed
    show ?thesis using h f by (simp add: trial_size_def)
  qed
qed

lemma probe_mag:
  assumes ok: "S.admissible_price j h p"
  shows "mag (costs (S.probe_cost j h p)) \<le> 4*N+4"
proof -
  have bounds: "mag (S.probe_cost j h p (ef!i) (et!i)) \<le> 4*N+4" if i: "i<arc_count" for i
    using S.probe_range[OF ok arc_ids(1)[OF i]] unfolding mag_int_le
    by (simp; linarith)
  show ?thesis unfolding mag_list_le costs_def using bounds by auto
qed

end

lemma cycle_bases:
  "4*n*(64*n*n*n*Y) \<le> cycle_limit n Y"
  "2*(64*n*n*n*Y) \<le> cycle_limit n Y"
  "Y*(32*n*n*n) \<le> cycle_limit n Y"
  "4*n+4 \<le> cycle_limit n Y"
  "Y \<le> cycle_limit n Y"
proof -
  have u: "256*n*n*n*n*Y \<le> cycle_limit n Y" "256*1*n*n*n*Y \<le> cycle_limit n Y"
    "256*(n+1)*1*1*1*1 \<le> cycle_limit n Y" "256*1*1*1*1*Y \<le> cycle_limit n Y"
    unfolding cycle_limit_def by (intro mult_le_mono; simp)+
  show "4*n*(64*n*n*n*Y) \<le> cycle_limit n Y" "2*(64*n*n*n*Y) \<le> cycle_limit n Y"
    "Y*(32*n*n*n) \<le> cycle_limit n Y" "4*n+4 \<le> cycle_limit n Y" "Y \<le> cycle_limit n Y"
    by (use u in \<open>simp add: mult_ac distrib_left; linarith\<close>)+
qed

locale cycle_machine = scale_machine N st to eid ef et W raw w T Y TY
  for N st to eid ef et W raw w T Y and TY :: "'l::len2 itself" +
  assumes extra: "8*(cycle_limit N Y+4) < max_snat LENGTH('l)"
begin

abbreviation "price_limit \<equiv> cycle_limit N Y"

lemma cycle_units: "2^ccount \<le> 64*N*N*N*Y" "2^ccount \<le> price_limit"
proof -
  show a: "2^ccount \<le> 64*N*N*N*Y" by (rule order_trans[OF cbits_bound(2) mult_le_mono2[OF sizes(1)]])
  show "2^ccount \<le> price_limit" using a cycle_bases(2)[of N Y] by linarith
qed

lemma cycle_shifts:
  "ccount < max_snat LENGTH('l)" "ccount < LENGTH('l)"
  "cbits < max_snat LENGTH('l)" "2^cbits < max_snat LENGTH('l)"
  "2^ccount < max_snat LENGTH('l)"
proof -
  show f: "2^ccount < max_snat LENGTH('l)" using cycle_units(2) extra unfolding distrib_left by linarith
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  show "ccount < max_snat LENGTH('l)" "cbits < max_snat LENGTH('l)" using f grow[of ccount] by linarith+
  show "ccount < LENGTH('l)" by (rule shift_fits[OF f])
  show "2^cbits < max_snat LENGTH('l)" by (rule le_less_trans[OF _ f], rule power_increasing) auto
qed

lemma cycle_magnitudes:
  assumes pq: "trial_size i r h p" and i: "i \<le> ccount"
  shows "mag h \<le> price_limit" "\<And>u. u<N \<Longrightarrow> mag (p u) \<le> price_limit"
proof -
  have a: "2^i \<le> 64*N*N*N*Y" by (rule order_trans[OF power_increasing[OF i] cycle_units(1)]) simp
  have "mag h \<le> 2*2^i" using pq by (simp add: trial_size_def)
  then show "mag h \<le> price_limit" using mult_le_mono2[OF a, of 2] cycle_bases(2)[of N Y] by linarith
  fix u assume u: "u<N"
  have "mag (p u) + 2*N*r \<le> 4*N*2^i" using pq u unfolding trial_size_def by blast
  then have "mag (p u) \<le> 4*N*2^i" by simp
  then show "mag (p u) \<le> price_limit" using mult_le_mono2[OF a, of "4*N"] cycle_bases(1)[of N Y] by linarith
qed

lemma cycle_scaled:
  assumes "mag (z::int) \<le> Y"
  shows "mag (z * cmult) \<le> price_limit"
  unfolding mag_mult_int mag_pow2_int by (rule order_trans[OF mult_le_mono[OF assms cbits_bound(1)] cycle_bases(3)])

lemma cfits:
  fixes a :: int
  assumes "mag a \<le> 8*(price_limit+4)"
  shows "a \<in> sints LENGTH('l)"
  by (rule scale_mag_fits[OF assms extra])

lemma cfits_low:
  fixes a :: int
  assumes "mag a \<le> price_limit"
  shows "a \<in> sints LENGTH('l)" "2*a \<in> sints LENGTH('l)" "a-2 \<in> sints LENGTH('l)"
  apply (rule cfits, use assms in \<open>unfold distrib_left; linarith\<close>)
  apply (rule cfits, simp only: mag_mult_int, use assms in \<open>simp add: distrib_left; linarith\<close>)
  by (rule cfits, rule order_trans[OF mag_diff_le]) (use assms in \<open>simp add: distrib_left; linarith\<close>)

end

end
