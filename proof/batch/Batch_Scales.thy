section \<open>Summing batched correction charges over the scales visited\<close>
theory Batch_Scales
  imports Batch_Correction
begin

definition batch_ratio where
  "batch_ratio v = real ((2::nat)^band_bits v)^15 / sqrt (real (band_bits v))"

definition batch_bill where
  "batch_bill v = 6*(5441680+16*2^25) * real v * batch_ratio v"

lemma small_batch_rate:
  assumes small: "band_bits v < 6"
  shows "real (band_levels v)^2 / real (band_bits v) \<le> 32 * batch_ratio v"
proof -
  let ?b = "real (band_bits v)" and ?x = "real ((2::nat)^band_bits v)"
  have b: "1 \<le> ?b" by (simp add: band_bits_def)
  have x: "?x \<le> 32"
    using of_nat_mono[OF power_increasing[of "band_bits v" 5 "2::nat"], where 'a=real] small by simp
  have sq: "sqrt ?b \<le> ?b"
  proof -
    have "?b \<le> ?b^2" using mult_left_mono[OF b, of "?b"] by (simp add: power2_eq_square)
    then show ?thesis using real_sqrt_le_mono[of ?b "?b^2"] by simp
  qed
  have eq: "real (band_levels v)^2 = ?x * ?x^15"
  proof -
    have id: "(a^8)^2 = a * a^15" for a :: real by algebra
    have base: "real (band_levels v) = ?x^8" by (simp add: band_levels_def)
    show ?thesis unfolding base by (rule id)
  qed
  have "real (band_levels v)^2 / ?b \<le> (32 * ?x^15) / sqrt ?b"
    unfolding eq by (rule frac_le[OF _ mult_right_mono[OF x] _ sq]) (use b in simp_all)
  then show ?thesis by (simp only: batch_ratio_def times_divide_eq_right)
qed

context word_rows
begin

definition batch_scale_charge where
  "batch_scale_charge c =
    (if 6 \<le> bandb then tsum (batch_call_work c) (batch_calls c (Suc (volume+4*N)) V (4*N))
     else tsum (call_work c) (band_calls c (Suc (volume+4*N)) V (4*N)))"

theorem batch_scale_charge_bound:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "batch_scale_charge c \<le> batch_bill volume"
proof -
  let ?A = "5441680+7*2^25::real" and ?K = "5441680+16*2^25::real"
  let ?v = "real volume" and ?r = "batch_ratio volume"
  have nn: "0 \<le> ?r" by (simp add: batch_ratio_def)
  show ?thesis
  proof (cases "6 \<le> bandb")
    case True
    note exp = batch_exponent_choice[OF True]
    interpret K: batch_parameters bandb "batch_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" batch_tau
      by (rule batch_parameters.intro[OF True exp(1) refl _ refl refl exp(2,3)]) (rule band_levels_def)
    have "batch_scale_charge c \<le> 3*?A*?v*(real bandL^2/(real bandb*real batch_tau))"
      unfolding batch_scale_charge_def if_P[OF True] times_divide_eq_right
      by (rule batch_correction_bill[OF low True])
    also have "\<dots> \<le> 3*?A*?v*(2*?r)"
      unfolding batch_ratio_def times_divide_eq_right
      using mult_left_mono[OF K.batch_rate, of "3*?A*?v"] by (simp only: times_divide_eq_right; simp del: of_nat_sum)
    also have "\<dots> = 6*?A*?v*?r" by algebra
    also have "\<dots> \<le> batch_bill volume"
      unfolding batch_bill_def by (rule mult_right_mono[OF _ nn], rule mult_right_mono) (simp_all del: of_nat_sum)
    finally show ?thesis .
  next
    case False
    have "batch_scale_charge c \<le> (3*2^25)*?v*(real bandL^2/real bandb)"
      using band_scale_bill[OF low] unfolding batch_scale_charge_def if_not_P[OF False]
      by (simp only: times_divide_eq_right mult.assoc)
    also have "\<dots> \<le> (3*2^25)*?v*(32 * ?r)"
      by (rule mult_left_mono[OF small_batch_rate]) (use False in \<open>simp_all del: of_nat_sum\<close>)
    also have "\<dots> = (96*2^25)*?v*?r" by algebra
    also have "\<dots> \<le> batch_bill volume"
      unfolding batch_bill_def by (rule mult_right_mono[OF _ nn], rule mult_right_mono) (simp_all del: of_nat_sum)
    finally show ?thesis .
  qed
qed

end

context staged_sssp
begin

interpretation Sb: word_scaling V H.G.E w W H.G.saved batch_tagged
proof
  show "finite V" by simp
  show "H.G.E \<subseteq> V\<times>V" using H.G.arcs by fastforce
  show "H.G.saved \<le> Suc (bits (card V))" using H.G.certified_bits(1) by simp
  show "0 < card V" using npos by simp
  show "0 < W" by (rule H.G.wpos)
  show "-int W \<le> w u v" if "(u,v) \<in> H.G.E" for u v using H.G.arcs[of u v "w u v"] that by simp
  show "\<And>c h t. batch_tagged c = (Some h,t) \<Longrightarrow> feasible H.G.E c V h" by (rule batch_sound)
  show "\<And>c. restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (batch_tagged c) \<noteq> None"
    by (rule batch_complete)
qed

abbreviation "batch_scales \<equiv> if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then []
    else Sb.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0)"

lemma batch_visited:
  assumes visit: "c \<in> set batch_scales"
  shows "list_all (\<lambda>z. -2 \<le> z) (costs c)" "\<exists>j q. c = Sb.capped j q"
proof -
  have mem: "c \<in> set (Sb.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0))"
    using visit by (auto split: if_splits)
  note vis = Sb.visited_scales[OF Sb.first_scale, simplified card_lessThan]
  show "list_all (\<lambda>z. -2 \<le> z) (costs c)" using vis mem unfolding E checked_costs by auto
  show "\<exists>j q. c = Sb.capped j q" by (rule Sb.visited_capped[OF mem])
qed

lemma batch_scale_sum:
  fixes bill :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> real" and limit :: real
  assumes pos: "0 \<le> limit"
    and price: "\<And>c. (\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> bill c \<le> limit"
  shows "sum_list (map bill batch_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) * limit)"
proof (cases "\<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2")
  case True then show ?thesis by simp
next
  case False
  let ?j = "bits W+(H.G.H-H.G.saved)"
  let ?cs = "Sb.visited_costs ?j (\<lambda>_.0)"
  note vis = Sb.visited_scales[OF Sb.first_scale, simplified card_lessThan]
  have each: "bill c \<le> limit" if mem: "c \<in> set ?cs" for c
  proof -
    have low: "-2 \<le> c u v" if "(u,v) \<in> edges" for u v using vis mem that unfolding E by auto
    show ?thesis by (rule price[OF low])
  qed
  have sum: "sum_list (map bill ?cs) \<le> real (length ?cs)*limit"
    unfolding sum_list_const_real[symmetric] by (rule sum_list_mono) (rule each)
  have l: "length ?cs \<le> ?j" using vis by simp
  have t: "real (length ?cs) \<le> log 2 (real N*real W)+3-real H.G.saved"
    by (rule order_trans[of _ "real ?j"]) (use l Sb.rounds_log in simp_all)
  have "sum_list (map bill ?cs) \<le> (log 2 (real N*real W)+3-real H.G.saved)*limit"
    by (rule order_trans[OF sum mult_right_mono[OF t pos]])
  then show ?thesis by (simp only: if_not_P[OF False])
qed
theorem batch_all_scale_bills:
  "sum_list (map batch_scale_charge batch_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) * batch_bill volume)"
  by (rule batch_scale_sum[OF _ batch_scale_charge_bound])
    (simp add: batch_bill_def batch_ratio_def del: of_nat_sum)

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_public_correct staged_sssp.batch_all_scale_bills
      word_rows.batch_fallback_trace_paid}) then ()
  else error "Batched correctness or scaling charges depend on an oracle"
\<close>

end
