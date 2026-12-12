section \<open>The public cost of the fallback branch\<close>
theory Deep_Front
  imports Deep_Fallback
begin

text \<open>The following sufficient test uses only the two input lengths.
  If it succeeds, the compact graph cannot enable a deep split. It is
  important to keep this hypothesis in the public refinement theorem.
  The bound below leaves the input passes and final Dijkstra pass
  separate from the corrections.\<close>

definition fallback_input :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fallback_input n m \<longleftrightarrow> band_bits (3 * min m (n*n) + 1) < 6"

definition deep_public_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "deep_public_bound n m W =
     2740 * deep_input_bill n m W
     + (log 2 (real n * real W) + 3) * real (47 * min m (n*n) + 61)
     + real (32 * n + 40 * m + 138 * min m (n*n) + bits W + 170)
     + real ((2 * min m (n*n) + 1) * (14 * floor_log (min m (n*n) + 2) + 32))"

lemma deep_public_fallback:
  assumes small: "fallback_input n (length A)"
  shows "tval (rpublic n A s) = deep_public n A s"
proof (cases "valid_unbounded_input n A s")
  case False
  then show ?thesis by (simp only: rpublic_spec(1) band_public_def deep_public_def
      solve_reachable_def if_False)
next
  case valid: True
  interpret G: input_graph n "erase_weights A" s by (rule erased_input_graph[OF valid])
  obtain seen ord where D: "G.dfs = Some ([],seen,ord)" "G.dfs_inv ([],seen,ord)" by (rule G.dfs_final)
  note g = G.dfs_reachable[OF D(2)]
  interpret C: unbounded_compaction n A s "rev seen"
    by (rule unbounded_compaction.intro[OF G.input_graph_axioms], rule unbounded_compaction_axioms.intro)
       (use g in \<open>simp_all add: rev_nth last_conv_nth\<close>)
  have off: "band_bits C.rvol < 6"
    by (rule le_less_trans[OF band_bits_mono[OF C.compact_volume_count] small[unfolded fallback_input_def]])
  have eq: "band_core_answer C.C C.rN C.edgeweight = deep_core_answer C.C C.rN C.edgeweight"
    by (rule trans[OF C.rcore_answer(1)[symmetric] C.deep_fallback_core[OF off]])
  show ?thesis
    by (simp only: rpublic_spec(1) band_public_def deep_public_def solve_reachable_def
       if_P[OF valid] D(1) option.case prod.case Let_def eq)
qed

lemma deep_public_fallback_bound:
  assumes small: "fallback_input n m" and n: "1 \<le> n" and W: "1 \<le> W"
  shows "public_bound n m W \<le> deep_public_bound n m W"
proof -
  let ?v = "3 * min m (n*n) + 1"
  let ?l = "log 2 (real n * real W) + 3"
  have "real 1 * real 1 \<le> real n * real W" by (intro mult_mono) (use n W in simp_all)
  then have pos: "0 \<le> ?l" by simp
  have bill: "band_bill ?v \<le> 9*(25317896+7*2^25) * real ?v * (input_ratio n)^2"
    by (rule order_trans[OF band_fallback_bill[OF small[unfolded fallback_input_def]] deep_bill_input[OF n order_refl]])
  have scaled: "?l * band_bill ?v \<le> deep_input_bill n m W"
    unfolding deep_input_bill_def by (rule mult_left_mono[OF bill pos])
  have split: "a * (2740*b + c) = 2740 * (a*b) + a*c" for a b c :: real by (simp add: algebra_simps)
  show ?thesis unfolding public_bound_def deep_public_bound_def split
    by (rule add_mono[OF _ order_refl], rule add_mono[OF _ order_refl], rule add_mono[OF _ order_refl],
        rule mult_left_mono[OF scaled]) simp
qed

theorem deep_public_fallback_ram:
  assumes small: "fallback_input n (length A)"
  shows "tval (rpublic n A s) = deep_public n A s"
    "valid_unbounded_input n A s \<Longrightarrow> real (ttime (rpublic n A s)) \<le> deep_public_bound n (length A) (weight_bound A)"
    "tmag (rpublic n A s) \<le> 2 ^ 62 * (n + length A + mag A + 2) ^ 4"
proof -
  show "tval (rpublic n A s) = deep_public n A s" by (rule deep_public_fallback[OF small])
  show "tmag (rpublic n A s) \<le> 2 ^ 62 * (n + length A + mag A + 2) ^ 4" by (rule rpublic_mag)
  assume valid: "valid_unbounded_input n A s"
  have n: "1 \<le> n" using valid unfolding valid_unbounded_input_def by arith
  have W: "1 \<le> weight_bound A" using weight_extent(1)[of A] by simp
  show "real (ttime (rpublic n A s)) \<le> deep_public_bound n (length A) (weight_bound A)"
    by (rule order_trans[OF rpublic_spec(2)[OF valid] deep_public_fallback_bound[OF small n W]])
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms deep_public_fallback_ram}) then ()
  else error "Unexpected oracle in the public cost of the fallback branch"
\<close>

end
