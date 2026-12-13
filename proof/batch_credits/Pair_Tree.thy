section \<open>Node construction in one correction\<close>
theory Pair_Tree
  imports Pair_Rate "Mikan_Batch_RAM.Batch_Input_Bill"
begin

lemma pair_node_units:
  fixes t g x m L b :: nat
  assumes cost: "b*t*(t*g*x^4) \<le> 16*L" and bp: "0 < b" and tp: "0 < t"
    and mass: "real m \<le> 8 * cr"
  shows "real (pair_units t g x m) \<le> 2^32 * real L / (real b * real t) * cr"
proof -
  have pos: "0 < real b * real t" using bp tp by simp
  have eq: "pair_units t g x m * (b*t) = 2^25 * (b*t*(t*g*x^4)) * m"
    unfolding pair_units_def by (simp only: mult_ac)
  have paid: "pair_units t g x m * (b*t) \<le> 2^25 * (16*L) * m" unfolding eq by (intro mult_le_mono1 mult_le_mono2 cost)
  have bound: "real (pair_units t g x m) * (real b * real t) \<le> 2^25 * (16*real L) * real m"
    using of_nat_mono[OF paid, where 'a=real] by simp
  have "real (pair_units t g x m) * (real b * real t) \<le> 2^25 * (16*real L) * (8 * cr)"
    by (rule order_trans[OF bound mult_left_mono[OF mass]]) simp
  also have "\<dots> = 2^32 * real L * cr" by algebra
  finally show ?thesis by (simp only: times_divide_eq_left pos_le_divide_eq[OF pos])
qed

context word_rows
begin

abbreviation "pair_limit X \<equiv> pair_units batch_tau (16*(2^bandb)^2) (2^bandb) (region_mass X)"

definition pair_work where
  "pair_work s = (if children s = [] then 0 else real (pair_limit (piece s)))"

definition pair_scale where
  "pair_scale c = (if 6 \<le> bandb then Recursion_Cost.tsum pair_work (batch_calls c (Suc (volume+4*N)) V (4*N)) else 0)"

lemma pair_correction:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v" and b: "6 \<le> bandb"
  shows "Recursion_Cost.tsum pair_work (batch_calls c (Suc (volume+4*N)) V (4*N)) \<le>
    3*(2^32+0)*real volume*(real bandL)^2/(real bandb*real batch_tau)"
proof (rule batch_tree_budget[where U="2^32" and T=0, OF low b])
  show "0 \<le> (2::real)^32" "0 \<le> (0::real)" by simp_all
next
  fix s :: "nat call" assume leaf: "children s = []"
  show "pair_work s \<le> 0 * real batch_tau * real bandL * real (region_mass (piece s))"
    by (simp add: pair_work_def leaf)
next
  fix s :: "nat call"
  assume ne: "children s \<noteq> []" and here: "piece s \<subseteq> V" "piece s \<noteq> {}"
    "call_inv edges c (piece s) (dpar s)" "2 \<le> dpar s"
    "dpar s \<le> 4*card (piece s)" "batch_enabled (piece s)"
  note exp = batch_exponent_choice[OF b]
  interpret K: batch_parameters bandb "batch_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" batch_tau
    by (rule batch_parameters.intro[OF b exp(1) refl _ refl refl exp(2,3)]) (rule band_levels_def)
  show "pair_work s \<le> 2^32 * real bandL / (real bandb * real batch_tau) *
    node_credit (region_mass (piece s)) (dpar s) region_mass
      (deep_requests (batch_shape_at c (piece s) (dpar s)))"
    unfolding pair_work_def if_not_P[OF ne]
    by (rule pair_node_units[OF K.batch_search_price(1) _ _ batch_node_facts(5)[OF low here]]) (use b in simp_all)
qed


lemma pair_scale_bound:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "pair_scale c \<le> 8 * batch_bill volume"
proof -
  have nn: "0 \<le> batch_ratio volume" by (simp add: batch_ratio_def)
  show ?thesis
  proof (cases "6 \<le> bandb")
    case False then show ?thesis using nn by (simp add: pair_scale_def batch_bill_def del: of_nat_sum)
  next
    case True
    note exp = batch_exponent_choice[OF True]
    interpret K: batch_parameters bandb "batch_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" batch_tau
      by (rule batch_parameters.intro[OF True exp(1) refl _ refl refl exp(2,3)]) (rule band_levels_def)
    let ?v = "real volume" and ?A = "(2::real)^32 + 0" and ?r = "batch_ratio volume"
    have "pair_scale c \<le> 3*?A*?v*(real bandL^2/(real bandb*real batch_tau))"
      unfolding pair_scale_def if_P[OF True] times_divide_eq_right by (rule pair_correction[OF low True])
    also have "\<dots> \<le> 3*?A*?v*(2*?r)"
      unfolding batch_ratio_def times_divide_eq_right
      using mult_left_mono[OF K.batch_rate, of "3*?A*?v"] by (simp only: times_divide_eq_right; simp del: of_nat_sum)
    also have "\<dots> = 6*?A*?v*?r" by (simp only: mult_ac; simp del: of_nat_sum)
    also have "\<dots> \<le> 8 * batch_bill volume"
      unfolding batch_bill_def mult.assoc[symmetric]
      by (rule mult_right_mono[OF _ nn], rule mult_right_mono) (simp_all del: of_nat_sum)
    finally show ?thesis .
  qed
qed

abbreviation "pair_vector_size \<equiv> real (Sum_any (the_acost Kmake_pair))"

definition pair_call_credits where
  "pair_call_credits s = (if children s = [] then 0 else
      real (Sum_any (the_acost (pair_limit (piece s) *m Kmake_pair))))"

definition pair_scale_credits where
  "pair_scale_credits c = (if 6 \<le> bandb then
      Recursion_Cost.tsum pair_call_credits (batch_calls c (Suc (volume+4*N)) V (4*N)) else 0)"

lemma pair_scale_paid:
  "pair_scale_credits c = pair_vector_size * pair_scale c"
proof -
  have eq: "pair_call_credits s = pair_vector_size * pair_work s" for s
    unfolding pair_call_credits_def pair_work_def by (cases "children s = []") (simp_all add: sum_credits_mult mult.commute)
  show ?thesis unfolding pair_scale_credits_def pair_scale_def
    by (cases "6 \<le> bandb") (simp_all add: eq[abs_def] tsum_cmult[symmetric])
qed

end
end
