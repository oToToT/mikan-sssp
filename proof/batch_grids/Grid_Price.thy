section \<open>Charging the two grids independently\<close>
theory Grid_Price
  imports Separate_Grids
begin

text \<open>The growth and excess bounds from a local division suffice
  for either grid. Only the residual term needs the factor t in the
  payment for the main merge. On the wide grid we can set t to one.\<close>

lemma grid_merge_payment:
  fixes L G N R Y Z C t :: real
  assumes p: "0 < L" "1 \<le> G" "0 \<le> N" "0 \<le> C" "0 < t"
    and main: "t*R \<le> 12*C"
    and copies: "Y \<le> G*C/(4*L)" "Z \<le> C/(9*L)"
    and grid: "t*G^2 \<le> L"
  shows "t * merge_units G N R Y Z \<le> 25*N*C"
proof -
  have g: "0 \<le> G" using p by linarith
  have "G*1 \<le> G*G" by (rule mult_left_mono[OF p(2) g])
  then have small: "G \<le> G^2" by (simp add: power2_eq_square)
  have "t * G \<le> L" by (rule order_trans[OF mult_left_mono[OF small less_imp_le[OF p(5)]] grid])
  then have "t*(13*G+18*G^2) \<le> 36*L" using grid p(1)
    by (simp only: distrib_left mult.left_commute[of t 13] mult.left_commute[of t 18]; linarith)
  then have "t*(13*G+18*G^2)*C \<le> 36*L*C" by (rule mult_right_mono[OF _ p(4)])
  then have aux: "t*(G*C/(4*L)+G*(2*(G*C/(4*L))+C/(9*L))) \<le> C"
    using p(1) by (simp add: field_simps power2_eq_square; linarith)
  have "t*(Y + G*(2*Y+Z)) \<le> t*(G*C/(4*L)+G*(2*(G*C/(4*L))+C/(9*L)))"
    by (intro mult_left_mono add_mono copies) (use p in linarith)+
  then have "t*(2*R+Y+G*(2*Y+Z)) \<le> 25*C"
    using main aux by (simp only: distrib_left mult.left_commute[of t 2]; linarith)
  from mult_left_mono[OF this p(3)] show ?thesis
    by (simp only: merge_units_def algebra_simps)
qed

context separate_grids
begin

lemma local_payment:
  fixes R Y Z C :: real
  assumes p: "0 \<le> C" and tol: "real tau*R \<le> 12*C"
    and copies: "Y \<le> real G0*C/(4*real L)" "Z \<le> C/(9*real L)"
  shows "merge_units (real G0) (real N0) R Y Z \<le> 38400*real G1*C"
proof -
  have grid: "real tau * real G0^2 \<le> real L" using of_nat_mono[OF balances(1), where 'a=real] by simp
  have "real tau * merge_units (real G0) (real N0) R Y Z \<le> 25*real N0*C"
    by (rule grid_merge_payment[OF _ _ _ p _ tol copies grid]) simp_all
  also have "\<dots> \<le> 25*(384*real L)*C"
    by (intro mult_right_mono mult_left_mono p) (use of_nat_mono[OF local_count, where 'a=real] in simp_all)
  also have "\<dots> = real tau*(38400*real G1*C)"
  proof -
    have eq: "4*real tau = real G1" using of_nat_eq_iff[where 'a=real, THEN iffD2, OF depth(1)] by simp
    have sq: "real L = real G1 * real G1" by (simp add: power_add[symmetric])
    show ?thesis by (simp only: sq eq[symmetric]; algebra)
  qed
  finally show ?thesis by simp
qed

lemma wide_payment:
  fixes M P Z C :: real
  assumes p: "0 \<le> C" and size: "M \<le> 8*C"
    and copies: "P \<le> real G1*C/(6*real L)" "Z \<le> C/(12*real L)"
  shows "merge_units (real G1) (real (J1+H1)) M P Z \<le> 10850*real b*real G1*C"
proof -
  have y: "P \<le> real G1*C/(4*real L)" and z: "Z \<le> C/(9*real L)"
    by (rule order_trans[OF copies(1) divide_left_mono], use p in simp_all,
        rule order_trans[OF copies(2) divide_left_mono], use p in simp_all)
  have grid: "1*real G1^2 \<le> real L" by (simp add: power_mult[symmetric])
  have "1 * merge_units (real G1) (real (J1+H1)) M P Z \<le> 25*real (J1+H1)*C"
    by (rule grid_merge_payment[OF _ _ _ p _ _ y z grid]; use size p in simp; linarith)
  also have "\<dots> \<le> 25*(434*real b*real G1)*C"
    by (intro mult_right_mono mult_left_mono p) (use of_nat_mono[OF wide_count, where 'a=real] in simp_all)
  finally show ?thesis by (simp add: mult.assoc[symmetric])
qed

text \<open>D is the sum over divisions of the two search budgets
  (including the terminal heavy searches). The factor 128 allows
  a constant number of reruns of both directions before a cut.\<close>
lemma division_payment:
  fixes D M C :: real
  assumes p: "0 \<le> M" and size: "M \<le> 8*C"
    and spent: "D \<le> 4 * 128 * (8*real tau) * (143/128) * M"
  shows "2*real b*(D+32*M) \<le> 18432 * real b * real G1 * C"
proof -
  have t: "1 \<le> real tau" by simp
  have "1*M \<le> real tau * M" by (rule mult_right_mono[OF t p])
  then have "D + 32*M \<le> 4608 * real tau * M" using spent
    by (simp only: mult.assoc; linarith)
  then have "2*real b*(D+32*M) \<le> 2*real b*(4608*real tau*M)"
    by (rule mult_left_mono) simp
  also have "\<dots> \<le> 2*real b*(4608*real tau*(8*C))"
    by (intro mult_left_mono size) simp_all
  also have "\<dots> = 18432 * real b * real G1 * C"
  proof -
    have eq: "4*real tau = real G1" using of_nat_eq_iff[where 'a=real, THEN iffD2, OF depth(1)] by simp
    show ?thesis by (simp only: eq[symmetric]; algebra)
  qed
  finally show ?thesis .
qed

theorem grid_call_price:
  fixes M R Y Z P Q D C :: real
  assumes nn: "0 \<le> M" and size: "M \<le> 8*C"
    and tol: "real tau * R \<le> 4*C + M"
    and local_copies: "Y \<le> real G0*C/(4*real L)" "Z \<le> C/(9*real L)"
    and wide_copies: "P \<le> real G1*C/(6*real L)" "Q \<le> C/(12*real L)"
    and spent: "D \<le> 4 * 128 * (8*real tau) * (143/128) * M"
  shows "513 * (merge_units (real G0) (real N0) R Y Z +
          merge_units (real G1) (real (J1+H1)) M P Q) + 2*real b*(D+32*M)
      \<le> 25283682 * real b * real G1 * C"
proof -
  have c: "0 \<le> C" and r: "real tau * R \<le> 12*C" using nn size tol by linarith+
  have "38400*real G1*C \<le> 38400*real b*real G1*C"
    by (intro mult_right_mono c) (use bpos in simp_all)
  from this local_payment[OF c r local_copies] wide_payment[OF c size wide_copies]
    division_payment[OF nn size spent] show ?thesis
    by (simp only: distrib_left mult.assoc; linarith)
qed

end
end
