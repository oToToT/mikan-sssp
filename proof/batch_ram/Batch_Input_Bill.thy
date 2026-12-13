section \<open>Bounding the correction charges by the original input size\<close>
theory Batch_Input_Bill
  imports "Mikan_Batch.Batch_Scales" "Mikan_Deep_RAM.Deep_Input_Bill"
begin

text \<open>Square the ratio before replacing the compact volume. The square
  factors into a monotone power of the eighth root and the ratio L/b.
  This keeps the saving even when only a few vertices are reachable.\<close>

definition batch_input_ratio where
  "batch_input_ratio n = sqrt (real ((2::nat)^band_bits (4*(n*n)))^22 * input_ratio n)"

lemma batch_ratio_input:
  assumes n: "1 \<le> n" and v: "v \<le> 4*(n*n)"
  shows "batch_ratio v \<le> batch_input_ratio n"
proof -
  let ?u = "4*(n*n)" and ?x = "\<lambda>k. real ((2::nat)^band_bits k)"
  have id: "(x^15)^2 = x^22*x^8" for x :: real by algebra
  have eq: "batch_ratio v ^ 2 = ?x v^22 * deep_ratio v"
    unfolding batch_ratio_def deep_ratio_def band_levels_def
    by (simp only: power_divide id real_sqrt_pow2 of_nat_power times_divide_eq_right; simp)
  have le: "?x v \<le> ?x ?u"
    by (rule of_nat_mono, rule power_increasing[OF band_bits_mono[OF v]]) simp
  have "batch_ratio v ^ 2 \<le> ?x ?u^22 * input_ratio n"
    unfolding eq by (rule mult_mono[OF power_mono[OF le] deep_ratio_input[OF n v]])
      (simp_all add: deep_ratio_def)
  then have "sqrt (batch_ratio v ^ 2) \<le> batch_input_ratio n"
    unfolding batch_input_ratio_def by (rule real_sqrt_le_mono)
  then show ?thesis by (simp add: batch_ratio_def)
qed

abbreviation "batch_coefficient \<equiv> 6*(5441680+16*2^25)::real"

definition batch_input_bill where
  "batch_input_bill n m W = (log 2 (real n * real (W::nat)) + 3) *
    (batch_coefficient * real (3 * min m (n*n) + 1) * batch_input_ratio n)"

lemma batch_bill_input:
  assumes n: "1 \<le> n" and vol: "v \<le> 3 * min m (n*n) + 1"
  shows "batch_bill v \<le> batch_coefficient * real (3 * min m (n*n) + 1) * batch_input_ratio n"
proof -
  have nn: "1 \<le> n*n" using n by simp
  have vu: "v \<le> 4*(n*n)" using vol nn min.cobounded2[of m "n*n"] by linarith
  show ?thesis unfolding batch_bill_def
    by (rule mult_mono[OF mult_left_mono batch_ratio_input[OF n vu]]) (use vol in \<open>simp_all add: batch_ratio_def\<close>)
qed

context unbounded_compaction
begin

interpretation BatchRows: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

theorem batch_input_correction_charges:
  "sum_list (map BatchRows.batch_scale_charge BatchRows.batch_scales) \<le>
     batch_input_bill n (length A) (weight_bound A)"
proof -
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
    have "real 1 * real 1 \<le> real rN * real rW" by (intro mult_mono) (use nonempty w in simp_all)
    then show ?thesis by simp
  qed
  have nn: "0 \<le> batch_bill rvol" by (simp add: batch_bill_def batch_ratio_def del: of_nat_sum)
  have branch: "(if p then a else b) \<le> c" if "a \<le> c" "b \<le> c"
    for p and a b c :: real using that by (cases p) simp_all
  have "sum_list (map BatchRows.batch_scale_charge BatchRows.batch_scales) \<le> ?x * batch_bill rvol"
    apply (rule order_trans[OF BatchRows.batch_all_scale_bills])
    apply (rule branch)
    apply (rule mult_nonneg_nonneg[OF x nn])
    unfolding rvol by (rule mult_right_mono[OF _ nn[unfolded rvol]]) simp
  also have "\<dots> \<le> batch_input_bill n (length A) (weight_bound A)"
    unfolding batch_input_bill_def
    by (rule mult_mono[OF xy batch_bill_input[OF n compact_volume_count] order_trans[OF x xy] nn])
  finally show ?thesis .
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.batch_input_correction_charges})
  then () else error "Unexpected oracle in the batched correction bound"
\<close>

end
