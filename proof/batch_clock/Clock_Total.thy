section \<open>The clock at the root of a correction\<close>
theory Clock_Total
  imports Batch_Clock
begin

context band_word_ram
begin

definition run_ticks where
  "run_ticks f X incoming =
      (if 6 \<le> bandb then batch_ticks c f X incoming else 4096 * ntsum nwork (band_calls c f X incoming)) + 256"

abbreviation "child_ticks f \<equiv> \<lambda>z. run_ticks f (fst z) (snd z) + 1"
abbreviation "root_ticks \<equiv> run_ticks (Suc (volume + 4*N)) V (4*N)"

lemma run_ticks_min: "256 \<le> run_ticks f X d" by (simp add: run_ticks_def)
lemma run_ticks_empty: "run_ticks f {} d = 256" by (simp add: run_ticks_def empty_ticks ntsum_empty)

lemma tree_ticks:
  assumes b: "6 \<le> bandb"
  shows "real (batch_ticks c (Suc (volume+4*N)) V (4*N)) \<le>
     3*((2*2^32+512*256*5441680)+(4096*(7*2^25)))*real volume*(real bandL)^2/(real bandb*real batch_tau)"
  unfolding batch_ticks_def ticks_real
proof (rule batch_tree_budget[where U="2*2^32+512*256*5441680" and T="4096*(7*2^25)", OF low b])
  show "0 \<le> 2*2^32 + 512*256*(5441680::real)" "0 \<le> 4096*(7*2^25::real)" by simp_all
next
  fix s :: "nat call" assume leaf: "children s=[]"
  show "(real \<circ> batch_units c) s \<le>
    4096*(7*2^25) * real batch_tau * real bandL * real (region_mass (piece s))"
    unfolding comp_apply by (rule ticks_leaf[OF leaf])
next
  fix s :: "nat call"
  assume ne: "children s \<noteq> []" and here: "piece s \<subseteq> V" "piece s \<noteq> {}"
    "call_inv edges c (piece s) (dpar s)" "2 \<le> dpar s" "dpar s \<le> 4*card (piece s)" "batch_enabled (piece s)"
  interpret I: batch_word_call N st to eid ef et r k w lt c cl ms vo bL bb btab Tm "piece s" "dpar s"
    by (rule batch_word_call.intro[OF band_word_ram_axioms], rule batch_word_call_axioms.intro[OF here])
  show "(real \<circ> batch_units c) s \<le> (2*2^32+512*256*5441680) * real bandL /
      (real bandb * real batch_tau) * node_credit (region_mass (piece s)) (dpar s) region_mass
      (deep_requests (batch_shape_at c (piece s) (dpar s)))"
    unfolding comp_apply by (rule I.ticks_internal[OF refl refl ne])
qed

theorem root_ticks_bound:
  "real root_ticks \<le> 4096 * batch_bill volume + 256"
proof (cases "6 \<le> bandb")
  case True
  let ?v = "real volume" and ?r = "batch_ratio volume"
  let ?A = "(2*2^32 + 512*256*5441680) + (4096*(7*2^25::real))"
  have nn: "0 \<le> ?r" by (simp add: batch_ratio_def)
  note exp = batch_exponent_choice[OF True]
  interpret K: batch_parameters bandb "batch_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" batch_tau
    by (rule batch_parameters.intro[OF True exp(1) refl _ refl refl exp(2,3)]) (rule band_levels_def)
  have "real (batch_ticks c (Suc (volume+4*N)) V (4*N)) \<le>
      3*?A*?v*(real bandL^2/(real bandb*real batch_tau))"
    unfolding times_divide_eq_right by (rule tree_ticks[OF True])
  also have "\<dots> \<le> 3*?A*?v*(2*?r)"
    unfolding batch_ratio_def times_divide_eq_right
    using mult_left_mono[OF K.batch_rate, of "3*?A*?v"] by (simp only: times_divide_eq_right; simp del: of_nat_sum)
  also have "\<dots> = 6*?A*?v*?r" by (simp only: mult_ac; simp del: of_nat_sum)
  also have "\<dots> \<le> 4096 * batch_bill volume"
    unfolding batch_bill_def mult.assoc[symmetric]
    by (rule mult_right_mono[OF _ nn], rule mult_right_mono) (simp_all del: of_nat_sum)
  finally show ?thesis by (simp only: run_ticks_def if_P[OF True] of_nat_add of_nat_numeral add_le_cancel_right)
next
  case False
  have h: "real (ntsum nwork (band_calls c (Suc (volume+4*N)) V (4*N))) \<le> batch_bill volume"
    using batch_scale_charge_bound[OF low] by (simp only: batch_scale_charge_def if_not_P[OF False] ntsum_real)
  show ?thesis unfolding run_ticks_def if_not_P[OF False] of_nat_add of_nat_mult of_nat_numeral
    by (intro add_mono mult_left_mono h) simp_all
qed

end
end
