section \<open>The new depth and the two block budgets\<close>
theory Batch_Parameters
  imports Batch_Blocks "Mikan_Deep.Deep_Parameters"
begin

definition batch_exponent :: "nat \<Rightarrow> nat" where
  "batch_exponent b = Max {e. 2 \<le> e \<and> (2^e)^2*b \<le> ((2::nat)^b)^2}"

lemma batch_exponent_choice:
  fixes b :: nat
  assumes b: "6 \<le> b"
  defines "e \<equiv> batch_exponent b"
  shows "2 \<le> e" "(2^e)^2*b \<le> ((2::nat)^b)^2"
    "((2::nat)^b)^2 < 4 * (2^e)^2*b"
proof -
  let ?E = "{j. 2 \<le> j \<and> (2^j)^2*b \<le> ((2::nat)^b)^2}"
  have eq: "((2::nat)^b)^2 = 4^b" by (simp add: power2_eq_square power_mult_distrib[symmetric])
  have "2 \<in> ?E" using deep_four_admissible[OF b] by (simp add: eq; linarith)
  then have ne: "?E \<noteq> {}" by blast
  have bound: "j \<le> b" if "j \<in> ?E" for j
  proof -
    have "((2::nat)^j)^2 * 1 \<le> (2^j)^2 * b" by (rule mult_le_mono2) (use b in simp)
    also have "\<dots> \<le> (2^b)^2" using that by blast
    finally have "((2::nat)^j)^2 \<le> (2^b)^2" by simp
    then show ?thesis by simp
  qed
  have fin: "finite ?E" by (rule finite_subset[of ?E "{..b}"]) (use bound in auto)
  have member: "e \<in> ?E" unfolding e_def batch_exponent_def by (rule Max_in[OF fin ne])
  then show "2 \<le> e" "(2^e)^2*b \<le> ((2::nat)^b)^2" by auto
  have "Suc e \<notin> ?E" using Max_ge[OF fin, of "Suc e"] unfolding e_def batch_exponent_def by (simp; blast)
  then show "((2::nat)^b)^2 < 4 * (2^e)^2*b" using \<open>2 \<le> e\<close>
    by (simp add: power_mult_distrib mult.assoc)
qed

locale batch_parameters =
  fixes b e x L G tau :: nat
  assumes b: "6 \<le> b" and e: "2 \<le> e"
    and x: "x = 2^b" and L: "L = x^8" and G: "G = 16*x^2" and tau: "tau = 2^e"
    and budget: "tau^2*b \<le> x^2"
    and maximal: "x^2 < 4 * tau^2*b"
begin

lemma x_large: "64 \<le> x"
proof -
  have "(2::nat)^6 \<le> 2^b" by (rule power_increasing[OF b]) simp
  then show ?thesis unfolding x by simp
qed

lemma tau_large: "4 \<le> tau"
proof -
  have "(2::nat)^2 \<le> 2^e" by (rule power_increasing[OF e]) simp
  then show ?thesis unfolding tau by simp
qed

lemma log_tau: "Suc e \<le> tau"
proof -
  have "Suc k \<le> (2::nat)^k" for k
    by (induction k) simp_all
  then show ?thesis unfolding tau .
qed

lemma batch_grid_budget: "tau*G^2 \<le> L" "b*tau \<le> L"
proof -
  have "(16::nat)^2 \<le> x^2" by (rule power_mono) (use x_large in auto)
  then have xy: "256 \<le> x^2" by simp
  have t: "tau \<le> tau^2*b" using mult_le_mono[of tau "tau*tau" 1 b]
    mult_le_mono2[of 1 tau tau] tau_large b by (simp add: power2_eq_square)
  have bt: "b*tau \<le> tau^2*b" using mult_le_mono2[of 1 tau "b*tau"] tau_large
    by (simp add: power2_eq_square mult_ac)
  have tx: "tau \<le> x^2" and btx: "b*tau \<le> x^2" using t bt budget by linarith+
  have "tau*256 \<le> x^2*x^2" by (rule mult_le_mono[OF tx xy])
  from mult_le_mono1[OF this, of "x^4"] have "tau*256*x^4 \<le> x^4*x^4" by simp
  moreover have "G^2 = 256*x^4" unfolding G by (simp add: power_mult_distrib)
  ultimately show "tau*G^2 \<le> L" by (simp add: L mult.assoc)
  have "x^2 \<le> x^8" by (rule power_increasing) (use x_large in simp_all)
  then show "b*tau \<le> L" using btx unfolding L by linarith
qed

lemma batch_wide_budget:
  "b*tau*capped_count L G (Suc e) \<le> 3*L"
proof -
  let ?q = "12*L div G"
  have bt: "b*tau*tau \<le> x^2" using budget by (simp add: power2_eq_square mult_ac)
  have "b*tau*1 \<le> b*tau*tau" using tau_large by (intro mult_le_mono2) simp
  also note bt
  finally have b1: "b*tau \<le> x^2" by simp
  have be: "b*tau*Suc e \<le> x^2" by (rule order_trans[OF mult_le_mono2[OF log_tau] bt])
  have div: "(12*L div G)*G \<le> 12*L" by (rule div_times_less_eq_dividend)
  have "16*(x^2*?q) \<le> 12*L" using div unfolding G by (simp add: mult_ac)
  then have q: "x^2*?q \<le> L" by linarith
  have mid: "b*tau*Suc e*?q \<le> L" by (rule order_trans[OF mult_le_mono1[OF be] q])
  have xl: "x^2 \<le> L" unfolding L by (rule power_increasing) (use x_large in simp_all)
  have eq: "b*tau*capped_count L G (Suc e) = 2*(b*tau*tau) + b*tau*Suc e*?q"
    unfolding capped_count_def tau by (simp add: distrib_left mult_ac)
  show ?thesis using bt mid xl unfolding eq by linarith
qed

lemma batch_heavy_grid:
  "(384*L+G-1) div G = 24*x^6"
  "(384*L+G-1) div G \<le> 2^(7*b)"
proof -
  have g: "0 < G" unfolding G using x_large by simp
  have count: "384*L = (24*x^6)*G"
    unfolding L G by (simp add: mult_ac mult.left_commute[of 24] mult.left_commute[of 16])
  have sand: "384*L+G-1 = (G-1)+(24*x^6)*G" unfolding count using g by arith
  have rem: "(G-1) div G = 0" using g by simp
  have nz: "G \<noteq> 0" using g by simp
  show exact: "(384*L+G-1) div G = 24*x^6"
    unfolding sand div_mult_self1[OF nz] rem by simp
  have "24*x^6 \<le> x*x^6" by (rule mult_le_mono1) (use x_large in simp)
  also have "\<dots> = x^7" by (simp add: power_Suc[symmetric])
  also have "\<dots> = 2^(7*b)" unfolding x by (simp only: mult.commute[of 7 b] power_mult)
  finally show "(384*L+G-1) div G \<le> 2^(7*b)" unfolding exact .
qed

lemma batch_search_price:
  "b*tau*(tau*G*x^4) \<le> 16*L"
  "b*tau*(24*x^6) \<le> 24*L"
  "b*tau*tau \<le> L"
proof -
  have eq: "x^2*x^6 = L" unfolding L by simp
  have "b*tau*(tau*G*x^4) = (tau^2*b)*(16*x^6)"
    unfolding G by (simp add: power_eq_if mult_ac)
  also have "\<dots> \<le> x^2*(16*x^6)" by (rule mult_le_mono1[OF budget])
  finally show "b*tau*(tau*G*x^4) \<le> 16*L" unfolding eq[symmetric] by (simp only: mult_ac)
  have bt: "b*tau*tau \<le> x^2" using budget by (simp add: power2_eq_square mult_ac)
  have "b*tau*1 \<le> b*tau*tau" using tau_large by (intro mult_le_mono2) simp
  also note bt
  finally have b1: "b*tau \<le> x^2" by simp
  show "b*tau*(24*x^6) \<le> 24*L" using mult_le_mono1[OF b1, of "24*x^6"]
    unfolding eq[symmetric] by (simp only: mult_ac)
  have "x^2 \<le> L" unfolding L by (rule power_increasing) (use x_large in simp_all)
  then show "b*tau*tau \<le> L" using bt by arith
qed

text \<open>Here x is the eighth root of L, so x to the fifteenth
  power is exactly the numerator in the improved rate.\<close>

lemma batch_rate:
  "(real L)^2 / (real b * real tau) \<le> 2 * real x ^ 15 / sqrt (real b)"
proof -
  have bp: "0 < real b" and tp: "0 < real tau" using b tau_large by simp_all
  have sp: "0 < sqrt (real b)" using bp by simp
  have "real x ^ 2 < (2 * real tau * sqrt (real b))^2"
    using of_nat_less_iff[where 'a=real, THEN iffD2, OF maximal]
    by (simp add: power_mult_distrib mult_ac)
  then have le: "real x \<le> 2 * real tau * sqrt (real b)" by (rule power_less_imp_less_base[THEN less_imp_le]) simp
  have "real x ^ 15 * real x \<le> real x ^ 15 * (2 * real tau * sqrt (real b))"
    by (rule mult_left_mono[OF le]) simp
  then have "real L ^ 2 \<le> 2 * real x ^ 15 * real tau * sqrt (real b)"
    unfolding L by (simp add: power_mult[symmetric] power_Suc[symmetric] mult_ac)
  from mult_right_mono[OF this less_imp_le[OF sp]]
  have cross: "real L ^ 2 * sqrt (real b) \<le> 2 * real x ^ 15 * (real b * real tau)"
    by (simp only: mult.assoc real_sqrt_mult_self; simp add: mult_ac)
  show ?thesis using cross bp tp sp by (simp add: field_simps mult_ac)
qed

end

end
