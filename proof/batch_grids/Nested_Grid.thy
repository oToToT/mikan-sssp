section \<open>The widths and the balanced depth for two peels\<close>
theory Nested_Grid
  imports Separate_Grids "Mikan_Batch.Nested_Decision" "Mikan_Deep.Nested_Accounting"
begin

text \<open>Compute the largest power of two whose square times \<open>16*b\<close>
  fits in the level budget. Only the analysis uses square roots.\<close>

definition nested_exponent :: "nat \<Rightarrow> nat" where
  "nested_exponent b = deficit ((2^b)^8) (16*b) div 2"

definition grid_rate :: "nat \<Rightarrow> nat" where
  "grid_rate b = min (((2::nat)^b)^4) (16*2^nested_exponent b)"

context separate_grids
begin

abbreviation "Gi \<equiv> x^3"
abbreviation "Go \<equiv> x^5"
abbreviation "half_ratio \<equiv> 2^(b+b-1)::nat"
abbreviation "en \<equiv> nested_exponent b"
abbreviation "tn \<equiv> 2^en::nat"
abbreviation "J2 \<equiv> capped_count (2*L) Go (Suc en)"
abbreviation "unit_cost \<equiv> grid_rate b"
abbreviation "He \<equiv> 384*Gi"
abbreviation "root_b \<equiv> sqrt (real b)"

lemma nested_widths: "G0 = 2*half_ratio" "Go = 2*Gi*half_ratio" "Go = Gi*G0"
    "Gi*Go = L" "G0*Go \<le> L"
proof -
  have "b+b = Suc (b+b-1)" using bpos by arith
  then have "(2::nat)^(b+b) = 2*half_ratio" by (metis power_Suc)
  then show r: "G0 = 2*half_ratio" by (simp add: power2_eq_square power_add)
  show go: "Go = Gi*G0" by (simp only: power_add[symmetric]) simp
  show "Go = 2*Gi*half_ratio" by (simp only: go r mult_ac)
  show "Gi*Go = L" by (simp only: power_add[symmetric]) simp
  show "G0*Go \<le> L" by (simp only: power_add[symmetric]; rule power_increasing; simp)
qed

lemma nested_balance: "4 \<le> tn" "16*b*tn^2 \<le> L" "L < 64*b*tn^2"
proof -
  have growth: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have "b \<le> (2::nat)^(b-1)" using growth[of "b-1"] bpos by simp
  then have "256*b \<le> 2^8 * (2::nat)^(b-1)" by (simp add: mult_le_mono2)
  also have "\<dots> \<le> L"
    unfolding power_add[symmetric] power_mult[symmetric] by (rule power_increasing) (use bpos in simp_all)
  finally have fits: "16*b*2^4 \<le> L" by simp
  have pos: "0 < 16*b" using bpos by simp
  let ?D = "deficit L (16*b)"
  have "4 \<le> ?D" by (rule deficit_ge[OF pos fits])
  then have "2 \<le> en" by (simp add: nested_exponent_def)
  then show "4 \<le> tn" using power_increasing[of 2 en "2::nat"] by simp
  have nz: "0 < L div (16*b)" using fits pos by (simp add: div_greater_zero_iff)
  have "tn^2 = 2^(2*en)" by (simp only: power_mult[symmetric] mult.commute)
  also have "\<dots> \<le> (2::nat)^?D" by (rule power_increasing) (simp_all add: nested_exponent_def)
  also have "\<dots> \<le> L div (16*b)" unfolding deficit_def by (rule two_power_bits_le[OF nz])
  finally show "16*b*tn^2 \<le> L" using pos by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
  show "L < 64*b*tn^2"
  proof (rule ccontr)
    assume "\<not> L < 64*b*tn^2"
    then have "16*b*2^(2*Suc en) \<le> L"
      by (simp add: power_add power_mult[symmetric] mult_ac)
    then have "2*Suc en \<le> ?D" by (rule deficit_ge[OF pos])
    then show False unfolding nested_exponent_def by presburger
  qed
qed

lemma nested_depth: "4*tn \<le> G1" "tn \<le> L" "Suc en \<le> 4*b"
proof -
  have "(4*tn)^2 = 16*1*tn^2" by (simp add: power_mult_distrib)
  also have "\<dots> \<le> 16*b*tn^2" by (intro mult_le_mono1 mult_le_mono2 bpos)
  also have "\<dots> \<le> L" by (rule nested_balance)
  finally have le: "(4*tn)^2 \<le> G1^2" by (simp only: balances(2))
  then show fit: "4*tn \<le> G1" by (rule power2_le_imp_le) simp_all
  have "G1 \<le> L" by (rule power_increasing) simp_all
  then show "tn \<le> L" using fit by arith
  have "(2::nat)^(2+en) \<le> 2^(4*b)"
    using fit by (simp only: power_add power_mult[symmetric] mult.commute[of 4 b]) simp
  from power_le_imp_le_exp[OF _ this] have "2+en \<le> 4*b" by simp
  then show "Suc en \<le> 4*b" by arith
qed

lemma nested_root: "1 \<le> root_b" "4*root_b*real tn \<le> real G1" "real G1 \<le> 8*root_b*real tn"
proof -
  show "1 \<le> root_b" using bpos by simp
  have eq: "real G1^2 = real L" by (simp add: power_mult[symmetric])
  have "(4*root_b*real tn)^2 \<le> real G1^2"
    using of_nat_mono[OF nested_balance(2), where 'a=real]
    by (simp only: eq power_mult_distrib of_nat_mult of_nat_power of_nat_numeral; simp)
  then show "4*root_b*real tn \<le> real G1" by (rule power2_le_imp_le) simp_all
  have "real G1^2 \<le> (8*root_b*real tn)^2"
    using of_nat_mono[OF less_imp_le[OF nested_balance(3)], where 'a=real]
    by (simp only: eq power_mult_distrib of_nat_mult of_nat_power of_nat_numeral; simp)
  then show "real G1 \<le> 8*root_b*real tn" by (rule power2_le_imp_le) simp_all
qed

lemma nested_count: "J2 \<le> 97*G1"
proof -
  have unit: "12*(2*L) div Go = 24*Gi"
  proof -
    have eq: "12*(2*L) = (24*Gi)*Go" by (simp add: mult.assoc nested_widths(4))
    show ?thesis by (subst eq) simp
  qed
  have growth: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have "Suc en \<le> 4*x" using nested_depth(3) growth[of b] by arith
  then have "Suc en * (24*Gi) \<le> 4*x*(24*Gi)" by (rule mult_le_mono1)
  also have "\<dots> = 96*G1" by (simp add: power_Suc[symmetric] mult_ac)
  finally show ?thesis unfolding capped_count_def unit power_Suc
    using nested_depth(1) by arith
qed

lemma local_depth: "G0 \<le> tn"
proof -
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have "b \<le> (2::nat)^(b-1)" using grow[of "b-1"] bpos by simp
  then have "16*b \<le> 2^4 * (2::nat)^(b-1)" by (simp add: mult_le_mono2)
  also have "\<dots> \<le> G1" unfolding power_add[symmetric] power_mult[symmetric]
    by (rule power_increasing) (use bpos in simp_all)
  finally have "16*b*2^(4*b) \<le> G1*2^(4*b)" by (rule mult_le_mono1)
  also have "\<dots> = L" by (simp only: power_mult[symmetric] mult.commute[of 4 b] power_add[symmetric]) simp
  finally have u: "16*b*2^(4*b) \<le> L" .
  have "4*b \<le> deficit L (16*b)" by (rule deficit_ge[OF _ u]) (use bpos in simp)
  then have "b*2 \<le> en" by (simp add: nested_exponent_def)
  then show ?thesis unfolding power_mult[symmetric] by (intro power_increasing) simp_all
qed

lemma bits_sq: "n*n \<le> 2*(2::nat)^n"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "3 \<le> n")
    case True
    have "3*n \<le> n*n" by (rule mult_le_mono1[OF True])
    then show ?thesis using Suc.IH True by (simp add: power_Suc; linarith)
  next
    case False
    then have "n=0 \<or> n=1 \<or> n=2" by arith
    then show ?thesis by auto
  qed
qed

lemma rate_bounds:
  "4*tn \<le> unit_cost" "unit_cost \<le> G1" "unit_cost \<le> 16*tn"
  "b*tn \<le> L" "G1 \<le> 8*b*tn" "Gi \<le> unit_cost"
proof -
  show "4*tn \<le> unit_cost" "unit_cost \<le> G1" "unit_cost \<le> 16*tn"
    using nested_depth(1) by (simp_all add: grid_rate_def)
  have t: "1\<le>tn" using nested_balance(1) by arith
  have "b*tn*1 \<le> b*tn*tn" by (rule mult_le_mono2[OF t])
  then show "b*tn \<le> L" using nested_balance(2) by (simp only: power2_eq_square mult.assoc mult_1_right; linarith)
  have "G1^2 \<le> 64*b*tn^2" using nested_balance(3) balances(2) by arith
  also have "\<dots> \<le> 64*b^2*tn^2" by (rule mult_le_mono1, rule mult_le_mono2, simp add: power2_eq_square)
  also have "\<dots> = (8*b*tn)^2" by (simp add: power_mult_distrib)
  finally show bd: "G1 \<le> 8*b*tn" by (rule power2_le_imp_le) simp_all
  have gx: "Gi*x = G1" by (subst mult.commute, subst power_Suc[symmetric]) simp
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have "Gi*x \<le> 8*b*tn" using bd by (simp only: gx)
  also have "\<dots> \<le> 8*x*tn" by (rule mult_le_mono1, rule mult_le_mono2) (use grow[of b] in arith)
  finally have "Gi \<le> 8*tn" by (simp add: mult_ac)
  moreover have "Gi \<le> G1" by (rule power_increasing) simp_all
  ultimately show "Gi \<le> unit_cost" unfolding grid_rate_def by simp
qed

lemma rate_count:
  "J2 \<le> 97*unit_cost" "He \<le> 384*unit_cost" "N0 \<le> 3072*tn*unit_cost"
proof -
  have unit: "12*(2*L) div Go = 24*Gi"
  proof -
    have eq: "12*(2*L) = (24*Gi)*Go" by (simp add: mult.assoc nested_widths(4))
    show ?thesis by (subst eq) simp
  qed
  have gx: "Gi*x = G1" by (subst mult.commute, subst power_Suc[symmetric]) simp
  have "b*Gi*x \<le> b*(8*b*tn)" using mult_le_mono2[OF rate_bounds(5), of b]
    by (simp only: mult.assoc gx)
  also have "\<dots> = 8*(b*b)*tn" by (simp only: mult_ac)
  also have "\<dots> \<le> 8*(2*x)*tn" by (intro mult_le_mono1 mult_le_mono2 bits_sq)
  finally have small: "b*Gi \<le> 16*tn" by (simp add: mult_ac)
  have "Suc en * (24*Gi) \<le> 4*b*(24*Gi)" by (rule mult_le_mono1[OF nested_depth(3)])
  also have "\<dots> = 96*(b*Gi)" by (simp add: mult_ac)
  finally have bound: "J2 \<le> 97*(16*tn)" using small unfolding capped_count_def unit power_Suc by arith
  show "J2 \<le> 97*unit_cost" using bound nested_count by (simp add: grid_rate_def min_def split: if_splits)
  show "He \<le> 384*unit_cost" by (rule mult_le_mono2[OF rate_bounds(6)])
  have "L \<le> 8*b*tn*G1" using mult_le_mono1[OF rate_bounds(5), of G1]
    by (simp only: power_add[symmetric]; simp)
  moreover have "L \<le> 8*b*tn*(16*tn)" using nested_balance(3)
    by (simp only: power2_eq_square mult.assoc mult.left_commute[of _ 16]; linarith)
  ultimately have "L \<le> 8*b*tn*unit_cost" by (simp add: grid_rate_def min_def)
  then have "b*N0 \<le> b*(3072*tn*unit_cost)" using local_balance(2) by (simp only: mult_ac; linarith)
  then show "N0 \<le> 3072*tn*unit_cost" using bpos by simp
qed

end

end
