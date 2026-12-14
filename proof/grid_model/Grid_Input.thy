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

abbreviation "grid_scales \<equiv> if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then []
    else Sgrid.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0)"

lemma grid_visited:
  assumes visit: "c \<in> set grid_scales"
  shows "list_all (\<lambda>z. -2 \<le> z) (costs c)" "\<exists>j q. c = Sgrid.capped j q"
proof -
  have mem: "c \<in> set (Sgrid.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0))"
    using visit by (auto split: if_splits)
  note vis = Sgrid.visited_scales[OF Sgrid.first_scale, simplified card_lessThan]
  show "list_all (\<lambda>z. -2 \<le> z) (costs c)" using vis mem unfolding E checked_costs by auto
  show "\<exists>j q. c = Sgrid.capped j q" by (rule Sgrid.visited_capped[OF mem])
qed

lemma grid_scale_sum:
  fixes bill :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> real" and limit :: real
  assumes pos: "0 \<le> limit"
    and price: "\<And>c. (\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> bill c \<le> limit"
  shows "sum_list (map bill grid_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) * limit)"
proof (cases "\<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2")
  case True then show ?thesis by simp
next
  case False
  let ?j = "bits W+(H.G.H-H.G.saved)"
  let ?cs = "Sgrid.visited_costs ?j (\<lambda>_.0)"
  note vis = Sgrid.visited_scales[OF Sgrid.first_scale, simplified card_lessThan]
  have each: "bill c \<le> limit" if mem: "c \<in> set ?cs" for c
  proof -
    have low: "-2 \<le> c u v" if "(u,v) \<in> edges" for u v using vis mem that unfolding E by auto
    show ?thesis by (rule price[OF low])
  qed
  have sum: "sum_list (map bill ?cs) \<le> real (length ?cs)*limit"
    unfolding sum_list_const_real[symmetric] by (rule sum_list_mono) (rule each)
  have l: "length ?cs \<le> ?j" using vis by simp
  have t: "real (length ?cs) \<le> log 2 (real N*real W)+3-real H.G.saved"
    by (rule order_trans[of _ "real ?j"]) (use l Sgrid.rounds_log in simp_all)
  have "sum_list (map bill ?cs) \<le> (log 2 (real N*real W)+3-real H.G.saved)*limit"
    by (rule order_trans[OF sum mult_right_mono[OF t pos]])
  then show ?thesis by (simp only: if_not_P[OF False])
qed

theorem grid_all_scale_bills:
  "sum_list (map grid_scale_charge grid_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) * grid_bill volume)"
  by (rule grid_scale_sum[OF _ grid_scale_charge_bound])
    (simp add: grid_bill_def del: of_nat_sum)

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms grid_public_correct staged_sssp.grid_all_scale_bills
      word_rows.grid_fallback_trace_paid}) then ()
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

theorem grid_input_correction_charges:
  "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le>
    (log 2 (real n * real (weight_bound A)) + 3) *
     (real (3 * min (length A) (n*n) + 1) * grid_input_rate n)"
proof -
  let ?charge = "grid_bill rvol"
  let ?x = "log 2 (real rN * real rW) + 3"
  let ?y = "log 2 (real n * real (weight_bound A)) + 3"
  have n: "1 \<le> n" using valid by arith
  have nonempty: "0 < rN" using ns(2) by simp
  have w: "0 < rW" by (rule weight_extent(1))
  have pos: "0 < real rN * real rW" using nonempty w by simp
  have mul: "real rN * real rW \<le> real n * real (weight_bound A)"
    by (intro mult_mono) (use compact_vertex_count wb_le in simp_all)
  have xy: "?x \<le> ?y" using pos mul by simp
  have x: "0 \<le> ?x"
  proof -
    have "real 1 * real 1 \<le> real rN * real rW" by (intro mult_mono) (use nonempty w in \<open>simp_all add: Suc_le_eq\<close>)
    then show ?thesis by simp
  qed
  have nn: "0 \<le> ?charge" by (simp add: grid_bill_def del: of_nat_sum)
  have eq: "grid_bill Gs.volume = ?charge" by (simp only: Gs.mass_sum)
  have branch: "(if p then a else b) \<le> c" if "a \<le> c" "b \<le> c"
    for p and a b c :: real using that by (cases p) simp_all
  have "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le> ?x * ?charge"
    apply (rule order_trans[OF Gs.grid_all_scale_bills])
    unfolding eq
    by (rule branch, rule mult_nonneg_nonneg[OF x nn], rule mult_right_mono[OF _ nn]) simp
  also have "\<dots> \<le> ?y * (real (3 * min (length A) (n*n) + 1) * grid_input_rate n)"
    by (rule mult_mono[OF xy grid_volume_input[OF n compact_volume_count] order_trans[OF x xy] nn])
  finally show ?thesis .
qed

corollary grid_edge_correction_charges:
  "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le>
    (log 2 (real n * real (weight_bound A)) + 3) *
     (real (4 * min (length A) (n*n)) * grid_input_rate n)"
proof (cases "A = []")
  case True
  have "C = []" using compact_arc_count True by simp
  then have "set Gs.H.input = {}" using compact_rows(2) by simp
  then show ?thesis using True by simp
next
  case False
  have n: "1 \<le> n" using valid by arith
  have edges: "1 \<le> min (length A) (n*n)" using False n by (simp add: Suc_le_eq)
  have "real 1 * real 1 \<le> real n * real (weight_bound A)"
    by (intro mult_mono) (use n weight_extent(1)[of A] in simp_all)
  then have pos: "0 \<le> log 2 (real n * real (weight_bound A)) + 3" by simp
  have rate: "0 \<le> grid_input_rate n" by (simp add: grid_input_rate_def)
  show ?thesis by (rule order_trans[OF grid_input_correction_charges],
      rule mult_left_mono[OF _ pos], rule mult_right_mono[OF _ rate],
      rule of_nat_mono, use edges in arith)
qed

theorem grid_log_correction_charges:
  "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le>
     2^56 * real (length A) * grid_order n *
     grid_log (real n * real (weight_bound A))"
proof -
  let ?z = "real n * real (weight_bound A)" and ?l = "grid_log (real n)"
  have n: "0 < n" using valid by arith
  have rounds: "log 2 ?z + 3 \<le> 4 * grid_log ?z"
    unfolding grid_log_def by (simp add: max_def; split if_splits; linarith)
  have edges: "real (4 * min (length A) (n*n)) \<le> 4 * real (length A)" by simp
  have "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le>
      4 * grid_log ?z * (4 * real (length A) * (2^52 * grid_order n))"
    by (rule order_trans[OF grid_edge_correction_charges], rule mult_mono[OF rounds],
        rule mult_mono[OF edges grid_input_rate_log[OF n]]) (simp_all add: grid_input_rate_def grid_log_def)
  then show ?thesis by (simp add: algebra_simps)
qed

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.grid_input_correction_charges
      unbounded_compaction.grid_edge_correction_charges unbounded_compaction.grid_log_correction_charges})
  then () else error "Unexpected oracle in the two-grid correction charges"
\<close>

end
