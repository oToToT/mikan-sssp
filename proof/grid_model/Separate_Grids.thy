section \<open>Two grids for a batched split\<close>
theory Separate_Grids
  imports Batch_Merges Input_Size
begin

definition grid_exponent :: "nat \<Rightarrow> nat" where
  "grid_exponent b = 4*b-2"

locale separate_grids =
  fixes b :: nat
  assumes bpos: "1 \<le> b"
begin

abbreviation "x \<equiv> (2::nat)^b"
abbreviation "L \<equiv> x^8"
abbreviation "G0 \<equiv> x^2"
abbreviation "G1 \<equiv> x^4"
abbreviation "e \<equiv> grid_exponent b"
abbreviation "tau \<equiv> (2::nat)^e"
abbreviation "H0 \<equiv> 384*x^6"
abbreviation "H1 \<equiv> 384*x^4"
abbreviation "N0 \<equiv> max H0 (384*L div b)"

lemma depth: "4*tau = x^4" "4 \<le> tau" "tau \<le> L"
proof -
  have e4: "2+e=4*b" and et: "2 \<le> e" using bpos unfolding grid_exponent_def by arith+
  have "(2::nat)^(2+e) = x^4" by (simp only: e4 power_mult[symmetric] mult.commute)
  then show "4*tau = x^4" by (simp add: power_add)
  show "4 \<le> tau" using power_increasing[OF et, of "2::nat"] by simp
  show "tau \<le> L" unfolding power_mult[symmetric]
    by (rule power_increasing) (simp_all add: grid_exponent_def)
qed

lemma balances: "tau * G0^2 \<le> L" "G1^2 = L" "G0*H0 = 384*L" "G1*H1 = 384*L"
proof -
  have "tau \<le> x^4" using depth(1) by arith
  then have "tau * G0^2 \<le> x^4 * G0^2" by (rule mult_le_mono1)
  then show "tau * G0^2 \<le> L" by (simp add: power_mult[symmetric] power_add[symmetric])
  show "G1^2 = L" by (simp add: power_mult[symmetric])
  show "G0*H0 = 384*L" "G1*H1 = 384*L" by (simp_all add: mult.left_commute power_add[symmetric])
qed

lemma local_balance: "N0 = 384*L div b" "b*N0 \<le> 384*L"
proof -
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have "b \<le> G0" using grow[of "b*2"] by (simp add: power_mult[symmetric])
  then have "H0*b \<le> H0*G0" by (rule mult_le_mono2)
  then have "H0*b \<le> 384*L" using balances(3) by (simp add: mult.commute)
  then have "H0 \<le> 384*L div b" using bpos by (simp add: less_eq_div_iff_mult_less_eq)
  then show n: "N0 = 384*L div b" by simp
  show "b*N0 \<le> 384*L" by (simp only: n; simp)
qed

lemma local_count: "N0 \<le> 384*L"
  unfolding local_balance(1) by simp

text \<open>Raising the deficit threshold by four bits lets the existing
  high-deficit lemma apply even with the narrower local peel.\<close>

lemma local_uncapped:
  "2^b * (12*L) \<le> (2::nat)^(7*b+4) * G0"
  "band_blocks L G0 b (7*b+4) \<le> N0"
proof -
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have bx: "b \<le> x" using grow[of b] by arith
  have be: "b \<le> L" using grow[of "b*8"] by (simp add: power_mult[symmetric])
  have ex: "(2::nat)^(7*b+4) = 16*x^7" by (simp add: power_add power_mult[symmetric] mult.commute)
  show "2^b * (12*L) \<le> (2::nat)^(7*b+4) * G0"
    by (simp only: ex mult.left_commute[of x 12] mult.assoc power_add[symmetric] power_Suc[symmetric]; simp)
  have "b*(7*b+4) \<le> b*(11*b)" by (intro mult_le_mono2) (use bpos in arith)
  also have "\<dots> \<le> x*(11*x)" by (intro mult_le_mono bx order_refl)
  finally have tail: "b*(7*b+4) \<le> 11*G0" by (simp add: power2_eq_square mult_ac)
  let ?u = "12*L div G0"
  have "b*(7*b+4)*?u \<le> 11*G0*?u" by (rule mult_le_mono1[OF tail])
  also have "\<dots> \<le> 11*(12*L)" by (simp only: mult.assoc; rule mult_le_mono2; simp)
  finally have t: "b*(7*b+4)*?u \<le> 132*L" by simp
  have "b*2^(7*b+4) \<le> x*2^(7*b+4)" by (rule mult_le_mono1[OF bx])
  also have "\<dots> = 16*L" by (simp add: ex mult.left_commute power_Suc[symmetric])
  finally have u: "b*2^(7*b+4) \<le> 16*L" .
  have "b*(L div b) \<le> L" by simp
  then have "b*band_blocks L G0 b (7*b+4) \<le> 384*L"
    unfolding band_blocks_def using be t u by (simp only: distrib_left mult_Suc_right mult.assoc[symmetric]; linarith)
  then show "band_blocks L G0 b (7*b+4) \<le> N0" unfolding local_balance(1)
    using bpos by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
qed

end
subsection \<open>Charging the two grids independently\<close>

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

end
