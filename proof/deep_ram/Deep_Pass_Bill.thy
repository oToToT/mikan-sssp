section \<open>The cost of all passes during one division\<close>
theory Deep_Pass_Bill
  imports Deep_Pass
begin

text \<open>Each failed attempt adds just one center. A charge of C per
  attempt and H per center therefore sums to at most
  \<open>k*C + k*(k-1)*H/2\<close> when the first attempt starts with an empty list.\<close>

lemma pass_charge_affine:
  fixes H C :: real
  assumes H: "0 \<le> H" and C: "0 \<le> C" and upper: "\<And>cs. bill cs \<le> real (length cs)*H+C"
  shows "2 * attempt_charge k attempt bill cs \<le>
     real k * (2 * real (length cs) + real k - 1) * H + 2 * real k * C"
proof (induction k arbitrary: cs)
  case 0 then show ?case by simp
next
  case (Suc k)
  let ?tail = "case attempt cs of Inl z \<Rightarrow> attempt_charge k attempt bill (z#cs) | Inr _ \<Rightarrow> 0"
  have t: "2 * ?tail \<le> real k * (2 * real (Suc (length cs)) + real k - 1) * H + 2 * real k * C"
  proof (cases "attempt cs")
    case (Inl z) then show ?thesis using Suc.IH[of "z#cs"] by simp
  next
    case (Inr x)
    show ?thesis unfolding Inr sum.case mult_zero_right
      by (intro add_nonneg_nonneg mult_nonneg_nonneg H C) simp_all
  qed
  have "2 * attempt_charge (Suc k) attempt bill cs \<le>
      2 * (real (length cs) * H + C) + (real k * (2 * real (Suc (length cs)) + real k - 1) * H + 2 * real k * C)"
    unfolding attempt_charge.simps
    by (subst distrib_left, rule add_mono[OF _ t], rule mult_left_mono[OF upper]) simp
  also have "\<dots> = real (Suc k) * (2 * real (length cs) + real (Suc k) - 1) * H + 2 * real (Suc k) * C"
    by (simp add: algebra_simps)
  finally show ?case .
qed

context candidate_attempt
begin

abbreviation "pass_units cs \<equiv> (125 * G.vol P + 161) * length cs + 2 + 10 * card P"
abbreviation "replay_units cs \<equiv> pass_units cs + (4 * card P + 3)"
abbreviation "all_pass_units extra \<equiv> attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (pass_units cs + extra)) []"

lemma pass_triangle:
  "2 * all_pass_units extra \<le> real ((2::nat)^(2^e)) * (real ((2::nat)^(2^e))-1) *
     real (125*G.vol P+161) + 2 * real ((2::nat)^(2^e)) * real (2+10*card P+extra)"
  using pass_charge_affine[where k="(2::nat)^(2^e)" and attempt=deep_attempt and cs="[]"
      and bill="\<lambda>cs. real (pass_units cs + extra)" and H="real (125*G.vol P+161)" and C="real (2+10*card P+extra)"]
  by (simp add: mult.commute add.assoc)

text \<open>Squaring the restart inequality retains the fourth power of
  the depth parameter. This estimate only covers passes over the saved
  centers. Searching for a new center and dividing the residual are
  separate expenses.\<close>

theorem pass_rate_with_overhead:
  assumes large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
    and extra: "extra \<le> 4*card P+3"
  shows "all_pass_units extra \<le> 63 * real (G.vol P) * real (((2::nat)^b)^4) /
    (real b ^ 2 * real ((2::nat)^e) ^ 4)"
proof -
  let ?M = "G.vol P"
  let ?t = "(2::nat)^e"
  let ?a = "(2::nat)^?t"
  let ?x = "(2::nat)^b"
  have m: "161 \<le> ?M"
  proof -
    have "(2::nat)^6 \<le> ?x" by (rule power_increasing[OF large(1)]) simp
    then have "((2::nat)^6)^4 \<le> ?x^4" by (rule power_mono) simp
    then show ?thesis using active by simp
  qed
  have v: "card P \<le> ?M" by (rule card_le_vol) (use region P(1) in blast)
  have h: "real (125*?M+161) \<le> 126*real ?M" using m by simp
  have c: "real (2+10*card P+extra) \<le> 20*real ?M" using m v extra by (simp; linarith)
  have a: "1 \<le> real ?a" by simp
  have "2 * all_pass_units extra \<le> real ?a * (real ?a-1) * (126*real ?M) + 2 * real ?a * (20*real ?M)"
    by (rule order_trans[OF pass_triangle], intro add_mono mult_left_mono h c mult_nonneg_nonneg)
       (use a in auto)
  also have "\<dots> = 126 * real ?M * real ?a ^ 2 - 86 * real ?a * real ?M" by algebra
  also have "\<dots> \<le> 126 * real ?M * real ?a ^ 2" by simp
  finally have raw: "all_pass_units extra \<le> 63 * real ?M * real ?a ^ 2" by linarith
  have rest: "?a * ?t^2 * b \<le> ?x^2" by (rule deep_exponent_choice(2)[OF large(1), folded large(2)])
  have sq: "(?a * ?t^2 * b)^2 \<le> (?x^2)^2" by (rule power_mono[OF rest]) simp
  have sq4: "(x^2)^2 = x^4" for x :: nat by (simp only: power_mult[symmetric]; simp)
  have nat: "?a^2 * (b^2 * ?t^4) \<le> ?x^4" using sq by (simp only: power_mult_distrib sq4 mult_ac)
  have budget: "real ?a ^ 2 * (real b ^ 2 * real ?t ^ 4) \<le> real (?x^4)"
    using of_nat_mono[OF nat, where 'a=real] by simp
  have pos: "0 < real b ^ 2 * real ?t ^ 4" using large by simp
  show ?thesis unfolding pos_le_divide_eq[OF pos]
    apply (rule order_trans[OF mult_right_mono[OF raw less_imp_le[OF pos]]])
    apply (subst mult.assoc[of "63 * real ?M"])
    by (rule mult_left_mono[OF budget]) simp
qed

corollary pass_rate:
  assumes "6 \<le> b" "e = deep_exponent b" "((2::nat)^b)^4 \<le> G.vol P"
  shows "attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (pass_units cs)) []
    \<le> 63 * real (G.vol P) * real (((2::nat)^b)^4) / (real b ^ 2 * real ((2::nat)^e) ^ 4)"
  using pass_rate_with_overhead[OF assms, where extra=0] by simp

corollary replay_rate:
  assumes "6 \<le> b" "e = deep_exponent b" "((2::nat)^b)^4 \<le> G.vol P"
  shows "attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (replay_units cs)) []
    \<le> 63 * real (G.vol P) * real (((2::nat)^b)^4) / (real b ^ 2 * real ((2::nat)^e) ^ 4)"
  by (rule pass_rate_with_overhead[OF assms order_refl])

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.pass_triangle candidate_attempt.pass_rate candidate_attempt.replay_rate})
  then () else error "Unexpected oracle in the sum of the pass budgets"
\<close>

end
