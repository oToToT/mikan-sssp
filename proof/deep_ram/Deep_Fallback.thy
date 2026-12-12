section \<open>The band implementation on the fallback branch\<close>
theory Deep_Fallback
  imports Deep_Input_Bill Deep_Setup "Mikan_RAM.Public_Mag"
begin

text \<open>For a disabled region the deep recursion calls the band recursion
  with the original fuel and incoming diameter. The empty region returns
  immediately in both programs.\<close>

lemma deep_disabled_region:
  assumes off: "\<not> enabled X"
  shows "deep_regions order trial enabled (band_regions order trial shape join) layout join k X d =
    band_regions order trial shape join k X d"
proof (cases k)
  case 0 then show ?thesis by simp
next
  case (Suc j)
  show ?thesis
    unfolding Suc
    by (subst deep_regions.simps(2); cases "order X = []"; simp add: Let_def off)
qed

context word_rows
begin

lemma band_fallback_correct:
  assumes small: "bandb < 6"
  shows "deep_correct = band_correct"
proof -
  have off: "\<not> deep_enabled V" using small unfolding deep_enabled_def by simp
  have eq: "deep_solve c = band_solve c" for c by (rule deep_disabled_region, rule off)
  show ?thesis by (rule ext) (simp only: deep_correct_def band_correct_def eq)
qed

end

context staged_sssp
begin

lemma band_fallback_answer:
  assumes small: "bandb < 6"
  shows "deep_answer = band_answer"
  unfolding deep_answer_def band_answer_def band_fallback_correct[OF small] by (rule refl)

end

lemma band_fallback_bill:
  assumes small: "band_bits v < 6"
  shows "band_bill v \<le> deep_bill v"
proof -
  let ?b = "real (band_bits v)" and ?L = "real (band_levels v)"
  let ?a = "9*(25317896+7*2^25)::real"
  have pos: "0 < ?b" by (simp add: band_bits_def)
  have five: "?b \<le> 5" using small by simp
  have "(3*2^25)*?b \<le> (3*2^25)*5" by (rule mult_left_mono[OF five]) simp
  also have "\<dots> \<le> ?a" by simp
  finally have coeff: "(3*2^25)*?b \<le> ?a" .
  have bill: "band_bill v = ((3*2^25)*?b) * (real v * (deep_ratio v)^2)"
    unfolding band_bill_def deep_ratio_def power_divide power2_eq_square
    using pos by (simp add: field_simps)
  have bound: "((3*2^25)*?b) * (real v * (deep_ratio v)^2) \<le> ?a * (real v * (deep_ratio v)^2)"
    by (rule mult_right_mono[OF coeff]) simp
  show ?thesis using bound unfolding bill deep_bill_def by (simp only: mult.assoc)
qed

definition deep_compact_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "deep_compact_bound N m W v =
    (log 2 (real N * real W) + 3) * (2740 * deep_bill v + real (34*N + 13 * m + 27))
      + real (72*N + 66 * m + bits W + 70) + real ((2 * m+1) * (14 * floor_log (m+2) + 32))"

context unbounded_compaction
begin

interpretation F: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

lemma deep_fallback_core:
  assumes small: "band_bits rvol < 6"
  shows "Some (tval (rcore_answer C rN)) = deep_core_answer C rN edgeweight"
proof -
  have off: "F.bandb < 6" using small by (simp only: rvol)
  have eq: "deep_core_answer C rN edgeweight = band_core_answer C rN edgeweight"
    by (simp only: deep_core_answer_def band_core_answer_def solve_from_rows_def
        case_prod_unfold Let_def F.band_fallback_answer[OF off])
  show ?thesis by (simp only: eq rcore_answer(1))
qed

lemma deep_fallback_time:
  assumes small: "band_bits rvol < 6"
  shows "real (ttime (rcore_answer C rN)) \<le> deep_compact_bound rN (length C) rW rvol"
proof -
  have n: "0 < rN" using ns(2) by simp
  have w: "0 < rW" by (rule weight_extent(1))
  have "real 1 * real 1 \<le> real rN * real rW" by (intro mult_mono) (use n w in simp_all)
  then have pos: "0 \<le> log 2 (real rN * real rW) + 3" by simp
  show ?thesis unfolding deep_compact_bound_def
    apply (rule order_trans[OF rcore_answer(2)])
    apply (rule add_mono[OF _ order_refl], rule add_mono[OF _ order_refl])
    apply (rule mult_left_mono[OF _ pos], rule add_mono[OF _ order_refl])
    by (rule mult_left_mono[OF band_fallback_bill[OF small]]) simp
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.deep_fallback_core
    unbounded_compaction.deep_fallback_time unbounded_compaction.rcore_answer_mag})
  then () else error "Unexpected oracle in the fallback to the band implementation"
\<close>

end
