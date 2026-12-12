section \<open>The cost of the restart loop on a word RAM\<close>
theory Deep_Launch_Bill
  imports Deep_Launch_W "Mikan_Deep.Deep_Combined_Accounting"
begin

text \<open>Write q for the square root of L. The three terms charge
  replay, the residual search and the decision at the reported center.
  Replacing all three denominators by the smallest one only increases
  the allowance. In particular, the cost of the radix operations is
  multiplied by q at most once.\<close>

lemma loop_arithmetic:
  fixes M q z H F b t Q :: real
  assumes pos: "0 \<le> M" "1 \<le> q" "0 \<le> z" "z \<le> q" "0 \<le> H" "0 \<le> F" "F \<le> H"
    "1 \<le> b" "1 \<le> t" and queue: "H \<le> 2*Q*q"
  shows "2*((63*M*q/(b^2*t^4) + 49152*H*M*q/(b*t)) + F*M*z/(b*t^2)) \<le>
     (126+196612*Q)*M*q^2/(b*t)"
proof -
  have p: "0 < b" "0 < t" using pos by linarith+
  have d: "0 < b*t" "0 < b^2*t^4" "0 < b*t^2" using p by simp_all
  have nn: "0 \<le> q" "0 \<le> b*t" "0 \<le> t" "0 \<le> b" using pos d by linarith+
  have inc: "u \<le> u^n" if "1 \<le> (u::real)" "1 \<le> n" for u n
    using power_increasing[OF that(2,1)] by simp
  have x: "b*t \<le> b^2*t^4" "b*t \<le> b*t^2" "q \<le> q^2"
    by (intro mult_mono order_refl inc pos nn; use p in simp)+
  have r: "63*M*q/(b^2*t^4) \<le> 63*M*q^2/(b*t)"
    by (rule order_trans[OF divide_left_mono[OF x(1)] divide_right_mono])
      (intro mult_nonneg_nonneg mult_pos_pos mult_left_mono x pos nn d; use d p in simp)+
  have f: "F*M*z/(b*t^2) \<le> H*M*q/(b*t)"
    by (rule order_trans[OF divide_left_mono[OF x(2)] divide_right_mono])
      (intro mult_nonneg_nonneg mult_pos_pos mult_mono order_refl pos nn d; use d p in simp)+
  have h: "H*M*q \<le> 2*Q*q*M*q" by (intro mult_right_mono queue pos nn)
  have "2*((63*M*q/(b^2*t^4) + 49152*H*M*q/(b*t)) + F*M*z/(b*t^2))
     \<le> 2*((63*M*q^2/(b*t) + 49152*H*M*q/(b*t)) + H*M*q/(b*t))"
    by (intro mult_left_mono add_mono r f order_refl) simp
  also have "\<dots> = 2*((63*M*q^2 + 49153*(H*M*q))/(b*t))"
    by (simp only: add_divide_distrib[symmetric]; algebra)
  also have "\<dots> \<le> 2*((63*M*q^2 + 49153*(2*Q*q*M*q))/(b*t))"
    by (intro mult_left_mono divide_right_mono add_left_mono h nn) simp_all
  also have "\<dots> = (126+196612*Q)*M*q^2/(b*t)" by (simp only: divide_inverse; algebra)
  finally show ?thesis .
qed

definition loop_factor :: "nat \<Rightarrow> nat" where
  "loop_factor Q = 126 + 196612*Q"

context candidate_attempt
begin

lemma launch_budget_rate:
  assumes SQ: "SH \<le> Q * Suc (floor_sqrt L)"
  shows "launch_budget \<le> real (loop_factor Q) * real (G.vol P) * real L / (real b * real ((2::nat)^e))"
proof -
  let ?x = "(2::nat)^b"
  let ?q = "?x^4"
  have eq: "L = ?q^2" unfolding L_band by (simp flip: power_mult)
  have root: "floor_sqrt L = ?q" unfolding eq by (rule floor_sqrt_inverse_power2)
  have h: "SH \<le> 2 * Q * ?q"
  proof -
    have "Suc ?q \<le> 2*?q" by simp
    then have "Q * Suc ?q \<le> Q * (2*?q)" by (rule mult_le_mono2)
    then show ?thesis using SQ by (simp only: root mult_ac; arith)
  qed
  have bound: "real SH \<le> 2 * real Q * real ?q"
    using of_nat_mono[OF h, where 'a=real] by (simp only: of_nat_mult of_nat_numeral)
  have c: "2*candidate_cost+9 \<le> SH" by arith
  have z: "?x^2 \<le> ?q" by (rule power_increasing) simp_all
  have K: "real (loop_factor Q) = 126 + 196612 * real Q" by (simp add: loop_factor_def)
  have LL: "real L = real ?q ^ 2" by (simp add: eq power2_eq_square)
  show ?thesis unfolding launch_budget_def K LL
    by (rule loop_arithmetic[OF _ _ _ of_nat_mono[OF z] _ _ of_nat_mono[OF c] _ _ bound])
       (use b_pos in simp_all)
qed

theorem launch_scale_rate:
  assumes SQ: "SH \<le> Q * Suc (floor_sqrt L)"
    and large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "real launch_ticks \<le> real (loop_factor Q) * real (G.vol P) * real L / (real b * real ((2::nat)^e))"
  by (rule order_trans[OF launch_rate[OF large active] launch_budget_rate[OF SQ]])

theorem launch_charge:
  assumes SQ: "SH \<le> Q * Suc (floor_sqrt L)"
    and large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "real launch_ticks \<le> (8 * real (loop_factor Q)) * real L / (real b * real ((2::nat)^e)) *
      node_credit (G.vol P) d G.vol (deep_requests constructed_shape)"
proof -
  let ?C = "node_credit (G.vol P) d G.vol (deep_requests constructed_shape)"
  have "real launch_ticks \<le> real (loop_factor Q) * (8*?C) * real L / (real b * real ((2::nat)^e))"
    by (rule order_trans[OF launch_scale_rate[OF SQ large active]])
       (intro divide_right_mono mult_right_mono mult_left_mono constructed_credit_and_conservation(1); simp)
  then show ?thesis by (simp only: divide_inverse mult_ac)
qed

theorem launch_word_credits:
  assumes rk: "r = floor_sqrt w + 1" "k = floor_sqrt w + 1" "w \<le> L"
    and large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "real (Sum_any (the_acost (launch_ticks *m Klaunch))) \<le>
    (real (loop_factor 1270) * real (G.vol P) * real L / (real b * real ((2::nat)^e))) *
      real (Sum_any (the_acost Klaunch))"
proof -
  have sq: "SH \<le> 1270 * Suc (floor_sqrt L)"
    unfolding RK.hc_def using radix_shape_bound[OF rk(3)] rk(1,2) by simp
  show ?thesis by (rule order_trans[OF wlaunch_credits[OF large active]
     mult_right_mono[OF launch_budget_rate[OF sq]]]) simp
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.launch_charge candidate_attempt.launch_word_credits})
  then () else error "Unexpected oracle in the credit bound for the retry loop"
\<close>

end
