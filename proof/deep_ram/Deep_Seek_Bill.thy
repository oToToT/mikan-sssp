section \<open>Restart searches across all attempts of one call\<close>
theory Deep_Seek_Bill
  imports Deep_Seek Deep_Replay
begin

text \<open>The fixed cost of the root matters even when the residual is empty.
  Charge it to the nonempty parent. Each attempt searches one residual
  division. The center tests in the parent have a separate budget.\<close>

lemma seek_parent_budget:
  fixes t H x R M :: nat
  assumes "1 \<le> t" "8 \<le> H" "1 \<le> x" "1 \<le> M" "R \<le> M"
  shows "2 * ((72*t+23)*R+6) + H*(26*Suc (16*x)+10)*(9*t*R) \<le> 4096*H*x*t*M"
proof -
  have tM: "M \<le> t*M" using mult_le_mono1[OF assms(1), of M] by simp
  have Hx: "8 \<le> H*x" using mult_le_mono[OF assms(2,3)] by simp
  have small: "2 * ((72*t+23)*R+6) \<le> 202*(t*M)"
  proof -
    have "2 * ((72*t+23)*R+6) = 144*(t*R) + 46*R + 12"
      by (simp add: algebra_simps)
    also have "\<dots> \<le> 144*(t*M) + 46*(t*M) + 12*(t*M)"
      by (intro add_mono mult_le_mono2 mult_le_mono assms(5) order_refl order_trans[OF assms(5) tM])
        (use tM assms(4) in arith)
    also have "\<dots> = 202*(t*M)" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  also have "\<dots> \<le> 28*(H*x)*(t*M)" by (rule mult_le_mono1) (use Hx in arith)
  finally have overhead: "2 * ((72*t+23)*R+6) \<le> 28*(H*x)*(t*M)" .
  have grid: "26*Suc (16*x)+10 \<le> 452*x" using assms(3) by arith
  have tree: "H*(26*Suc (16*x)+10)*(9*t*R) \<le> H*(452*x)*(9*t*M)"
    by (intro mult_le_mono mult_le_mono2 grid assms(5) order_refl)
  show ?thesis by (rule order_trans[OF add_mono[OF overhead tree]]) (simp add: algebra_simps)
qed

context candidate_attempt
begin

abbreviation "seek_credits cs \<equiv> 12 * seek_bound (2^e) (attempt_region cs)"

lemma seek_per_attempt:
  assumes cs: "attempt_centers_ok cs"
  shows "seek_credits cs \<le> 49152*SH*((2^b)^2)*(2^e)*G.vol P"
proof -
  have pos: "1 \<le> G.vol P" using G.vol_pos[OF P(1,2)] by simp
  have sub: "G.vol (attempt_region cs) \<le> G.vol P" by (rule G.vol_mono[OF attempt_region_sub[OF cs] P(1)])
  have H: "8 \<le> SH" by simp
  have upper: "seek_bound (2^e) (attempt_region cs) \<le> 4096*SH*((2^b)^2)*(2^e)*G.vol P"
    unfolding B.bG_def by (rule seek_parent_budget[OF _ H _ pos sub[unfolded B.bG_def]]) simp_all
  show ?thesis using mult_le_mono2[OF upper, of 12] by (simp only: mult.assoc[symmetric]; simp)
qed

theorem seek_rate:
  assumes large: "6 \<le> b" "e = deep_exponent b"
  shows "attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (seek_credits cs)) []
      \<le> 49152 * real SH * real (G.vol P) * real (((2::nat)^b)^4) / (real b * real ((2::nat)^e))"
proof -
  let ?x = "(2::nat)^b"
  let ?t = "(2::nat)^e"
  let ?a = "(2::nat)^?t"
  let ?c = "49152*SH*?x^2*?t*G.vol P"
  have price: "attempt_charge ?a deep_attempt (\<lambda>cs. real (seek_credits cs)) [] \<le> real ?a * real ?c"
    by (rule attempt_charge_bound[where ok=attempt_centers_ok, OF attempt_empty _ attempt_step])
      (erule of_nat_mono[OF seek_per_attempt], simp_all)
  have rest: "?a * ?t^2 * b \<le> ?x^2" by (rule deep_exponent_choice(2)[OF large(1), folded large(2)])
  have "?a * ?c * (b*?t) = (49152*SH*G.vol P*?x^2) * (?a * ?t^2 * b)"
    by (simp only: power2_eq_square mult_ac)
  also have "\<dots> \<le> (49152*SH*G.vol P*?x^2) * ?x^2" by (rule mult_le_mono2[OF rest])
  also have "\<dots> = 49152*SH*G.vol P*?x^4" by (simp only: mult.assoc; simp)
  finally have total: "real (?a * ?c * (b*?t)) \<le> real (49152*SH*G.vol P*?x^4)" by (rule of_nat_mono)
  have pos: "0 < real b * real ?t" using large by simp
  show ?thesis unfolding pos_le_divide_eq[OF pos]
    by (rule order_trans[OF mult_right_mono[OF price less_imp_le[OF pos]]]) (use total in simp)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.seek_rate})
  then () else error "Unexpected oracle in the sum of the restart searches"
\<close>

end
