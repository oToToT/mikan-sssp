section \<open>Construction credits in the original input size\<close>
theory Pair_Total
  imports Pair_Call_W
begin

context unbounded_compaction
begin

interpretation Rows: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

text \<open>The sum includes the attempts discarded by the stopping
  test. It charges no construction at a trial leaf or at a call
  handed to the band solver. It counts the vector in the precondition
  of the LLVM theorem, summed over operation names.\<close>

theorem pair_input_credits:
  "sum_list (map Rows.pair_scale_credits Rows.batch_scales) \<le>
     real (Sum_any (the_acost Kmake_pair)) * (8 * batch_input_bill n (length A) (weight_bound A))"
proof -
  let ?x = "log 2 (real rN * real rW) + 3"
  let ?y = "log 2 (real n * real (weight_bound A)) + 3"
  let ?K = "real (Sum_any (the_acost Kmake_pair))"
  let ?h = "8 * batch_bill rvol"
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
  have h: "0 \<le> ?h" using nn by simp
  have branch: "(if p then a else b) \<le> c" if "a \<le> c" "b \<le> c"
    for p and a b c :: real using that by (cases p) simp_all
  have first: "sum_list (map Rows.pair_scale Rows.batch_scales) \<le> ?x * ?h"
    apply (rule order_trans[OF Rows.batch_scale_sum[OF h[unfolded rvol] Rows.pair_scale_bound]])
    apply blast
    apply (rule branch)
    apply (rule mult_nonneg_nonneg[OF x h])
    unfolding rvol by (rule mult_right_mono[OF _ h[unfolded rvol]]) simp
  have limit: "?x * batch_bill rvol \<le> batch_input_bill n (length A) (weight_bound A)"
    unfolding batch_input_bill_def
    by (rule mult_mono[OF xy batch_bill_input[OF n compact_volume_count] order_trans[OF x xy] nn])
  have "sum_list (map Rows.pair_scale_credits Rows.batch_scales) =
      ?K * sum_list (map Rows.pair_scale Rows.batch_scales)"
    by (simp only: Rows.pair_scale_paid[abs_def] sum_list_const_mult)
  also have "\<dots> \<le> ?K * (?x * ?h)" by (rule mult_left_mono[OF first]) simp
  also have "\<dots> = ?K * (8 * (?x * batch_bill rvol))" by (simp only: mult_ac)
  also have "\<dots> \<le> ?K * (8 * batch_input_bill n (length A) (weight_bound A))"
    by (intro mult_left_mono limit) simp_all
  finally show ?thesis .
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.pair_input_credits
     batch_word_call.pair_internal batch_word_call.pair_call_llvm})
  then () else error "Oracle in the total batched construction credits"
\<close>

end
