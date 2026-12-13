section \<open>Summing the correction charges at the scales visited\<close>
theory Grid_Input
  imports Grid_Correction
begin

definition grid_bill where
  "grid_bill v = 3*(25283682*real (band_bits v)+7*2^25)*real v*real ((2::nat)^band_bits v)^12"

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

definition grid_input_rate :: "nat \<Rightarrow> real" where
  "grid_input_rate n = (let k = 2 * bits n + 4 in
    3 * (25283682 * real (Suc (bits k)) + 7*2^25) * (256*real k) * sqrt (256*real k))"

lemma grid_volume_input:
  assumes n: "1 \<le> n" and vol: "v \<le> 3 * min m (n*n) + 1"
  shows "grid_bill v \<le> real (3 * min m (n*n) + 1) * grid_input_rate n"
proof -
  let ?k = "2 * bits n + 4" and ?u = "4 * (n*n)"
  let ?b = "band_bits v" and ?L = "band_levels v"
  have vu: "v \<le> ?u" using vol min.cobounded2[of m "n*n"] mult_mono[OF n n] by arith
  have b4: "bits 4 \<le> 3" by (rule bits_le_of_less) simp
  have "bits ?u \<le> bits 4 + (bits n + bits n)" using bits_mult[of 4 "n * n"] bits_mult[of n n] by linarith
  then have bits: "Suc (bits v) \<le> ?k" using b4 bits_mono[OF vu] by linarith
  have m: "bits (bits v - 1) \<le> bits ?k" by (rule bits_mono) (use bits in arith)
  have b: "?b \<le> Suc (bits ?k)" using m unfolding band_bits_def by arith
  have l: "real ?L \<le> 256*real ?k"
    using of_nat_mono[OF order_trans[OF band_levels_le[of v] mult_le_mono2[OF bits]], where 'a=real] by simp
  have eq: "real ((2::nat)^?b)^12 = real ?L * sqrt (real ?L)"
  proof -
    have sq: "real ?L = (real ((2::nat)^?b)^4)^2" by (simp add: band_levels_def power_mult[symmetric])
    have root: "sqrt (real ?L) = real ((2::nat)^?b)^4" by (rule real_sqrt_unique[OF sq[symmetric]]) simp
    show ?thesis by (subst root) (simp add: band_levels_def power_add[symmetric])
  qed
  have le: "real ?L * sqrt (real ?L) \<le> 256*real ?k * sqrt (256*real ?k)"
    by (intro mult_mono l real_sqrt_le_mono) simp_all
  have r: "3 * (25283682*real ?b+7*2^25) * real v \<le>
           3 * (25283682*real (Suc (bits ?k))+7*2^25) * real (3 * min m (n*n) + 1)"
    by (intro mult_mono add_mono order_refl) (use b vol in simp_all)
  show ?thesis unfolding grid_bill_def eq grid_input_rate_def Let_def
    using mult_mono[OF r le] by (simp add: mult_ac)
qed

definition grid_log :: "real \<Rightarrow> real" where
  "grid_log x = max 1 (log 2 x)"

lemma grid_input_rate_log:
  assumes n: "0 < n"
  shows "grid_input_rate n \<le> 2^48 * grid_log (real n) powr (3/2) * grid_log (grid_log (real n))"
proof -
  let ?k = "2 * bits n + 4" and ?l = "grid_log (real n)"
  have l: "1 \<le> ?l" "log 2 (real n) \<le> ?l" by (simp_all add: grid_log_def)
  have ll: "1 \<le> grid_log ?l" "log 2 ?l \<le> grid_log ?l" by (simp_all add: grid_log_def)
  have k: "real ?k \<le> 8 * ?l" using bits_le_log_plus_one[OF n] l by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
  have log8: "log 2 (8::real) = 3" by (simp add: log_nat_power[of 2 2 3, simplified] numeral_eq_Suc)
  have "log 2 (real ?k) \<le> log 2 (8 * ?l)" using k by simp
  also have "\<dots> = 3 + log 2 ?l" using l by (simp add: log_mult log8)
  finally have b: "real (Suc (bits ?k)) \<le> 6 * grid_log ?l"
    using bits_le_log_plus_one[of ?k] ll by linarith
  have c: "25283682 * real (Suc (bits ?k)) + 7*2^25 \<le> 2^29 * grid_log ?l"
    using b ll by (simp; linarith)
  have x: "256*real ?k \<le> 2^11 * ?l" using k by (simp; linarith)
  have y0: "256*real ?k \<le> (2^6)^2 * ?l" using k l by (simp; linarith)
  have y: "sqrt (256*real ?k) \<le> 2^6 * sqrt ?l"
    using real_sqrt_le_mono[OF y0] by (simp only: real_sqrt_mult real_sqrt_abs abs_of_nonneg zero_le_power zero_le_numeral)
  have "grid_input_rate n \<le> 4 * (2^29 * grid_log ?l) * (2^11 * ?l) * (2^6 * sqrt ?l)"
    unfolding grid_input_rate_def Let_def
    by (intro mult_mono c x y) (use l ll in simp_all)
  also have "\<dots> = 2^48 * ?l powr (3/2) * grid_log ?l"
  proof -
    have half: "(3/2::real) = 1 + 1/2" by simp
    have nn: "0 \<le> ?l" using l by simp
    have "?l powr (3/2) = ?l * sqrt ?l"
      by (subst half) (simp only: powr_add powr_one[OF nn] powr_half_sqrt[OF nn])
    then show ?thesis by (simp add: algebra_simps)
  qed
  finally show ?thesis .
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
     2^52 * real (length A) * grid_log (real n) powr (3/2) *
     grid_log (grid_log (real n)) * grid_log (real n * real (weight_bound A))"
proof -
  let ?z = "real n * real (weight_bound A)" and ?l = "grid_log (real n)"
  have n: "0 < n" using valid by arith
  have rounds: "log 2 ?z + 3 \<le> 4 * grid_log ?z"
    unfolding grid_log_def by (simp add: max_def; split if_splits; linarith)
  have edges: "real (4 * min (length A) (n*n)) \<le> 4 * real (length A)" by simp
  have "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le>
      4 * grid_log ?z * (4 * real (length A) * (2^48 * ?l powr (3/2) * grid_log ?l))"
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
