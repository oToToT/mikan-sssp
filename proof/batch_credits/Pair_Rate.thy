section \<open>The cost of constructing a pair in units of search work\<close>
theory Pair_Rate
  imports "Mikan_Batch_Pair.Make_Pair_W" "Mikan_Deep_LLVM.Deep_Loop_Total"
begin

text \<open>The rate is proportional to the number of levels, the local
  grid parameter and the cost per queue record. A failed stopping
  test contributes to the volume sum and to the number of attempts.
  Neither term involves the number of compact leaves.\<close>

definition pair_units :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "pair_units t g x m = 2^25 * (t*g*x^4) * m"

lemma pair_account:
  fixes t g h s x e m :: nat
  assumes t: "1 \<le> t" and g: "1 \<le> g" and h: "h \<le> 2540*x" and s: "s \<le> 12*h"
    and x: "1 \<le> x" and e: "Suc e \<le> t" and m: "1 \<le> m"
  defines "q \<equiv> 2 * (Suc (8*t) * (h*(26*Suc g+10)+g+51+144)) + 78"
  shows "q * (4 * m) + 47 * Suc (3*e) + (2*s+473)*(4 * m) + 322*Suc (3*e) + 1 + 222 * m + 48
       \<le> 2^25 * (t*g*x) * m"
proof -
  have gx: "g \<le> g*x" using mult_le_mono2[OF x, of g] by simp
  have xg: "x \<le> g*x" using mult_le_mono1[OF g, of x] by simp
  have tg: "g*x \<le> t*(g*x)" using mult_le_mono1[OF t, of "g*x"] by simp
  have tt: "t \<le> t*(g*x)" using mult_le_mono2[OF order_trans[OF g gx], of t] by simp
  have xs: "x \<le> t*g*x" "t \<le> t*g*x" using xg tg tt by (simp only: mult.assoc; linarith)+
  have split: "h*(26*Suc g+10) \<le> (2540*x)*(62*g)"
    by (intro mult_le_mono h) (use g in arith)
  have rate: "h*(26*Suc g+10)+g+51+144 \<le> 158000*(g*x)"
    using split gx g by (simp only: mult_ac; linarith)
  have budget: "Suc (8*t) * (h*(26*Suc g+10)+g+51+144) \<le> (9*t)*(158000*(g*x))"
    by (intro mult_le_mono rate) (use t in arith)
  have eq: "(9*t)*(158000*(g*x)) = 1422000*(t*g*x)" by algebra
  have linear: "4 * (2*u+78) + 4*(2*s+473) + 222 \<le> 16000000 * r0"
    if "u \<le> 1422000*r0" "x \<le> r0" for u r0 :: nat
    using that s h x by (simp only: distrib_left; linarith)
  have first: "4*q + 4*(2*s+473) + 222 \<le> 16000000 * (t*g*x)"
    unfolding q_def by (rule linear[OF budget[unfolded eq] xs(1)])
  have main: "q * (4 * m) + (2*s+473)*(4 * m) + 222 * m \<le> 16000000 * (t*g*x) * m"
    using mult_le_mono1[OF first, of m] by (simp only: distrib_right distrib_left mult_ac)
  have tm: "t*g*x \<le> t*g*x * m" using mult_le_mono2[OF m, of "t*g*x"] by simp
  have pow: "(2::nat)^25 = 33554432" by simp
  have tail: "47 * Suc (3*e) + 322 * Suc (3*e) + 1 + 48 \<le> 1200 * t" by (rule order_trans[OF _ mult_le_mono2[OF e]]) (simp only: mult_Suc_right; linarith)
  have rem: "47 * Suc (3*e) + 322 * Suc (3*e) + 1 + 48 \<le> 1200 * (t*g*x * m)"
    by (rule order_trans[OF tail mult_le_mono2[OF order_trans[OF xs(2) tm]]])
  have slack: "16000000 * (t*g*x) * m + 1200 * (t*g*x * m) \<le> 2^25 * (t*g*x) * m"
    unfolding mult.assoc pow by (subst distrib_right[symmetric], rule mult_le_mono1) simp
  show ?thesis by (rule order_trans[OF _ slack]) (use add_le_mono[OF main rem] in \<open>simp only: add_ac\<close>)
qed

context band_ram
begin

lemma pair_budget:
  assumes SQ: "SH \<le> 1270 * Suc (floor_sqrt L)" and b: "6 \<le> b" and M: "0 < G.vol X"
  shows "pair_price X \<le> pair_units (2^e_pass) B.bG (2^b) (G.vol X)"
proof -
  note choice = batch_exponent_choice[OF b]
  interpret P: batch_parameters b e_pass "2^b" L B.bG "2^e_pass"
    by (rule batch_parameters.intro[OF b choice(1) refl L_band B.bG_def refl choice(2,3)])
  let ?x = "(2::nat)^b"
  have eq: "L = (?x^4)^2" unfolding L_band by (simp flip: power_mult)
  have root: "floor_sqrt L = ?x^4" unfolding eq by (rule floor_sqrt_inverse_power2)
  have h: "SH \<le> 2540 * ?x^4"
  proof -
    have one: "1 \<le> ?x^4" by simp
    show ?thesis by (rule order_trans[OF SQ[unfolded root]]) (use one in \<open>simp only: mult_Suc_right; linarith\<close>)
  qed
  have s: "seed_rate \<le> 12*SH" by (simp only: distrib_left; linarith)
  show ?thesis unfolding pair_units_def by (rule pair_account[OF _ _ h s _ P.log_tau]) (use M P.x_large in \<open>simp_all add: B.bG_def\<close>)
qed

end
end
