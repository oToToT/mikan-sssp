section \<open>Summing the correction charges at the scales visited\<close>
theory Grid_Input
  imports Grid_Correction "Mikan_Deep_RAM.Deep_Input_Bill"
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

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.grid_input_correction_charges})
  then () else error "Unexpected oracle in the two-grid correction charges"
\<close>

end
