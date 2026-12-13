section \<open>Distributing the clock among the actual child calls\<close>
theory Clock_Split
  imports Clock_Total
begin

context band_word_ram
begin

lemma pair_room:
  "65536 * region_mass X \<le> pair_limit X"
proof -
  have x: "1 \<le> batch_tau * (16*(2^bandb)^2) * (2^bandb)^4" by simp
  have "65536 \<le> (2::nat)^25 * (batch_tau * (16*(2^bandb)^2) * (2^bandb)^4)"
    by (rule order_trans[where y="2^25"]) (simp, use mult_left_mono[OF x, of "2^25"] in simp)
  then show ?thesis unfolding pair_units_def by (rule mult_le_mono1)
qed

lemma child_tick_sum:
  fixes f :: nat and ks :: "(nat set \<times> nat) list"
  assumes b: "6 \<le> bandb"
  defines "ch \<equiv> map (\<lambda>(Y,e). batch_calls c f Y e) (filter (\<lambda>(Y,e). Y \<noteq> {}) ks)"
  shows "kid_time (child_ticks f) ks = kid_time (ntsum (batch_units c)) ch + 257*length ks"
proof -
  have all: "kid_time (ntsum (batch_units c)) ch =
      kid_time (\<lambda>z. batch_ticks c f (fst z) (snd z)) ks"
    unfolding ch_def map_map comp_def case_prod_unfold
    unfolding batch_ticks_def[symmetric] by (rule sum_list_filter_zero) (simp add: empty_ticks)
  show ?thesis unfolding all run_ticks_def if_P[OF b] by (induction ks) (simp_all add: algebra_simps)
qed

lemma active_room:
  assumes "batch_enabled X"
  shows "65536 * region_mass X + 256 \<le> run_ticks f X incoming"
proof -
  let ?s = "batch_calls c f X incoming"
  have b: "6 \<le> bandb" using assms by (simp add: batch_enabled_def)
  have u: "65536 * region_mass X \<le> batch_units c ?s"
    unfolding batch_units_def Let_def batch_calls_top if_P[OF assms]
    using pair_room[of X] by (split if_splits; linarith)
  have top: "batch_units c y \<le> ntsum (batch_units c) y" for y by (cases y) simp
  show ?thesis unfolding run_ticks_def if_P[OF b] batch_ticks_def
    by (rule add_le_mono1[OF order_trans[OF u top]])
qed

lemma fallback_room:
  assumes small: "\<not>batch_enabled X" and sub: "X \<subseteq> V" "X \<noteq> {}"
    and inv: "call_inv edges c X incoming" "1 \<le> incoming"
  shows "4096 * ntsum nwork (band_calls c f X incoming) + 256 \<le> run_ticks f X incoming"
proof (cases "6 \<le> bandb")
  case False then show ?thesis by (simp add: run_ticks_def)
next
  case True
  have bill: "ntsum nwork (band_calls c f X incoming) \<le> 7*2^25 * batch_tau * bandL * region_mass X"
    apply (subst of_nat_le_iff[symmetric, where 'a=real])
    using batch_fallback_bill[where k=f, OF low True small sub inv]
    by (simp add: ntsum_real del: of_nat_sum)
  have leaf: "batch_calls c f X incoming = Call X (min incoming (4*card X)) []"
    using small by (cases f) (simp_all add: Let_def)
  show ?thesis unfolding run_ticks_def if_P[OF True] batch_ticks_def leaf ntsum.simps
    using bill by (simp add: batch_units_def small mult_ac)
qed

end

context batch_word_call
begin

lemma internal_room:
  assumes more: "trial_region N (st True) (to True) (eid True) cl (sorted_list_of_set X) = potential_ops.GMore"
    and many: "16 < card X" and clip: "min incoming (4*card X) = delta"
  shows "65536 * region_mass X + 256 + pair_limit X +
      (kid_time (child_ticks f) join_reqs + join_overhead (batch_shape_at c X delta))
       \<le> run_ticks (Suc f) X incoming"
proof -
  let ?ks = "deep_requests (batch_shape_at c X delta)"
  let ?ch = "map (\<lambda>(Y,e). batch_calls c f Y e) (filter (\<lambda>(Y,e). Y \<noteq> {}) ?ks)"
  have b: "6 \<le> bandb" using active by (simp add: batch_enabled_def)
  have tree: "batch_calls c (Suc f) X incoming = Call X delta ?ch"
    unfolding batch_calls.simps Let_def clip cl using dom(2) active more many diam(1) by simp
  have ne: "?ch \<noteq> []" using pair_internal[OF more many clip, where f=f] by (simp only: tree call.sel simp_thms)
  have extra: "batch_units c (Call X delta ?ch) = 2 * pair_limit X + 512 * join_allowance c X delta"
    using ne by (simp add: batch_units_def)
  show ?thesis
    unfolding run_ticks_def[of "Suc f"] if_P[OF b] batch_ticks_def tree ntsum.simps extra
         join_allowance_def child_tick_sum[OF b]
    unfolding shape distrib_left using pair_room[of X] by linarith
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.root_ticks_bound
    band_word_ram.active_room band_word_ram.fallback_room batch_word_call.internal_room})
  then () else error "Oracle in recursive time budgets"
\<close>
end
