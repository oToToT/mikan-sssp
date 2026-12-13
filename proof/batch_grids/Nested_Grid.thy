section \<open>The widths and the balanced depth for two peels\<close>
theory Nested_Grid
  imports Separate_Grids "Mikan_Batch.Nested_Decision" "Mikan_Deep.Nested_Accounting"
begin

text \<open>Constant-time aligned queues allow the same depth as for the
  local grid. The two width parameters for the wide peels are unchanged.\<close>

definition nested_exponent :: "nat \<Rightarrow> nat" where
  "nested_exponent b = grid_exponent b"

context separate_grids
begin

abbreviation "Gi \<equiv> x^3"
abbreviation "Go \<equiv> x^5"
abbreviation "half_ratio \<equiv> 2^(b+b-1)::nat"
abbreviation "en \<equiv> nested_exponent b"
abbreviation "tn \<equiv> 2^en::nat"
abbreviation "J2 \<equiv> capped_count (2*L) Go (Suc en)"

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

lemma nested_balance: "4 \<le> tn" "4*tn = G1" "L < 64*b*tn^2"
proof -
  show "4 \<le> tn" "4*tn = G1" unfolding nested_exponent_def using depth by auto
  have "L = (4*tn)^2" by (simp only: nested_exponent_def depth balances)
  also have "\<dots> = 16*tn^2" by (simp add: power_mult_distrib)
  also have "\<dots> < 64*b*tn^2" by (intro mult_strict_right_mono) (use bpos in auto)
  finally show "L < 64*b*tn^2" .
qed

lemma nested_depth: "4*tn \<le> G1" "tn \<le> L" "Suc en \<le> 4*b"
  using nested_balance(2) depth(3) bpos
  unfolding nested_exponent_def grid_exponent_def by arith+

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

end

end
