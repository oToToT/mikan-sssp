section \<open>Two grids for a batched split\<close>
theory Separate_Grids
  imports "Mikan_Batch.Batch_Merges"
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
abbreviation "N0 \<equiv> max H0 (capped_count L G0 (8*b))"
abbreviation "J1 \<equiv> capped_count L G1 (Suc e)"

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

lemma local_count: "N0 \<le> 384*L"
proof -
  have growth: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have b: "b \<le> G0" using growth[of "b*2"] by (simp add: power_mult[symmetric])
  have q: "(12*L div G0)*G0 \<le> 12*L" by simp
  have "(12*L div G0)*b \<le> 12*L" by (rule order_trans[OF mult_le_mono2[OF b] q])
  then have "8*b*(12*L div G0) \<le> 96*L"
    using mult_le_mono2[of "(12*L div G0)*b" "12*L" 8] by (simp add: mult_ac)
  moreover have "(2::nat)^(8*b) = L" by (simp only: power_mult[symmetric] mult.commute)
  ultimately have c: "capped_count L G0 (8*b) \<le> 384*L" unfolding capped_count_def by arith
  have "x^6 \<le> L" by (rule power_increasing) simp_all
  then show ?thesis using c by simp
qed

lemma wide_count: "J1 + H1 \<le> 434*b*G1"
proof -
  have q: "12*L div G1 = 12*G1"
  proof -
    have eq: "12*L = (12*G1)*G1" by (simp add: mult.assoc power_add[symmetric])
    show ?thesis by (subst eq) simp
  qed
  have "Suc e \<le> 4*b" using bpos by (simp add: grid_exponent_def)
  then have "Suc e*(12*G1) \<le> 4*b*(12*G1)" by (rule mult_le_mono1)
  moreover have "1*G1 \<le> b*G1" by (rule mult_le_mono1[OF bpos])
  ultimately show ?thesis using depth(1) unfolding capped_count_def q
    by (simp only: power_Suc mult.assoc mult.left_commute[of b 12]; linarith)
qed

end
end
