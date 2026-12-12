section \<open>Widths and search budgets for the deep split\<close>
theory Deep_Parameters
  imports Main
begin

lemma deep_division_grid:
  fixes d :: nat
  shows "d div 64 \<le> d div 32" "8*(d div 32) \<le> d"
proof -
  show "d div 64 \<le> d div 32" by (rule div_le_mono2) simp_all
  have "8*(d div 32) \<le> 32*(d div 32)" by (rule mult_le_mono1) simp
  also have "\<dots> \<le> d" using div_times_less_eq_dividend[of d 32] by (simp add: mult.commute)
  finally show "8*(d div 32) \<le> d" .
qed

lemma deep_small_after_six:
  fixes m M tau :: nat
  assumes shrink: "8^(6*tau)*m \<le> 7^(6*tau)*M"
  shows "2^tau*m \<le> M"
proof -
  have "(2*7^6::nat) \<le> 8^6" by simp
  then have "(2*7^6::nat)^tau \<le> (8^6)^tau" by (rule power_mono) simp
  then have "2^tau*7^(6*tau) \<le> (8::nat)^(6*tau)"
    by (simp only: power_mult power_mult_distrib)
  then have "7^(6*tau)*2^tau \<le> (8::nat)^(6*tau)" by (simp only: mult.commute[of "2^tau" "7^(6*tau)"])
  from mult_le_mono1[OF this, of m] shrink
  have "7^(6*tau)*(2^tau*m) \<le> 7^(6*tau)*M" by (simp only: mult.assoc; linarith)
  then show ?thesis by simp
qed

locale deep_parameters =
  fixes b e x L G tau :: nat
  assumes b: "6 \<le> b" and e: "2 \<le> e"
    and x: "x = 2^b" and L: "L = x^8" and G: "G = 16*x^2" and tau: "tau = 2^e"
    and restarts: "2^tau*tau^2*b \<le> x^2"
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

lemma restart_budgets:
  assumes large: "x^4 \<le> M"
  shows "b*tau*(2^tau*tau*G*x^4) \<le> 16*L"
    "(2^tau)^2*b*tau \<le> M" "(2^tau)^2*b*tau \<le> L"
proof -
  have times: "x^2*x^4 = x^6" "x^2*x^6 = x^8" by simp_all
  have "b*tau*(2^tau*tau*G*x^4) = (2^tau*tau^2*b)*(16*(x^2*x^4))"
    unfolding G by (simp add: mult_ac power2_eq_square)
  also have "\<dots> = (2^tau*tau^2*b)*(16*x^6)" by (simp only: times)
  also have "\<dots> \<le> x^2*(16*x^6)" by (rule mult_right_mono[OF restarts]) simp
  also have "\<dots> = 16*L" unfolding L times(2)[symmetric] by (simp add: mult_ac)
  finally show "b*tau*(2^tau*tau*G*x^4) \<le> 16*L" .
  let ?a = "(2::nat)^tau"
  have tau: "1 \<le> tau" using tau_large by simp
  have b: "1 \<le> b" using b by simp
  have cap: "1 \<le> tau^2*b" using mult_le_mono[OF power_mono[OF tau] b, of 2] by simp
  have a: "?a*1 \<le> ?a*(tau^2*b)" by (rule mult_le_mono2[OF cap])
  have "tau*1 \<le> tau*tau" by (rule mult_le_mono2[OF tau])
  then have bt: "(?a*b)*tau \<le> ?a*(tau^2*b)"
    using mult_le_mono2[of "tau*1" "tau*tau" "?a*b"] by (simp add: mult_ac power2_eq_square)
  have a': "?a \<le> x^2" using a restarts by (simp add: mult.assoc; linarith)
  have bt': "(?a*b)*tau \<le> x^2" using bt restarts by (simp add: mult.assoc; linarith)
  have "?a*((?a*b)*tau) \<le> x^2*x^2" by (rule mult_le_mono[OF a' bt'])
  moreover have "?a*((?a*b)*tau) = (?a)^2*b*tau" by (simp add: power2_eq_square mult_ac)
  ultimately have sq: "(?a)^2*b*tau \<le> x^4" by simp
  then show "(?a)^2*b*tau \<le> M" using large by linarith
  from power_increasing[of 4 8 x] x_large have "x^4 \<le> L" by (simp add: L)
  then show "(?a)^2*b*tau \<le> L" using sq by linarith
qed

lemma deep_grid_budget: "tau*G^2 \<le> L" "b*tau \<le> L"
proof -
  let ?a = "(2::nat)^tau"
  have "(16::nat)^2 \<le> x^2" by (rule power_mono) (use x_large in auto)
  then have xy: "256 \<le> x^2" by simp
  have t: "tau \<le> tau^2*b" using mult_le_mono[of tau "tau*tau" 1 b]
    mult_le_mono2[of 1 tau tau] tau_large b by (simp add: power2_eq_square)
  have bt: "b*tau \<le> tau^2*b" using mult_le_mono2[of 1 tau "b*tau"] tau_large
    by (simp add: power2_eq_square mult_ac)
  have aa: "tau^2*b \<le> ?a*tau^2*b"
    using mult_le_mono1[of 1 ?a "tau^2*b"] by (simp add: mult.assoc)
  have tx: "tau \<le> x^2" and btx: "b*tau \<le> x^2" using t bt aa restarts by linarith+
  have "tau*256 \<le> x^2*x^2" by (rule mult_le_mono[OF tx xy])
  from mult_le_mono1[OF this, of "x^4"] have "tau*256*x^4 \<le> x^4*x^4" by simp
  moreover have "G^2 = 256*x^4" unfolding G by (simp add: power_mult_distrib)
  ultimately show "tau*G^2 \<le> L" by (simp add: L mult.assoc)
  have "x^2 \<le> x^8" by (rule power_increasing) (use x_large in simp_all)
  then show "b*tau \<le> L" using btx unfolding L by linarith
qed

lemma deep_wide_budget:
  "b*tau*(Suc (tau + Suc e*(12*L div G))) \<le> 3*L"
proof -
  let ?a = "(2::nat)^tau" and ?q = "12*L div G"
  have "b*tau*tau = tau^2*b*1" by (simp add: power2_eq_square mult_ac)
  also have "\<dots> \<le> tau^2*b*?a" by (rule mult_le_mono2) simp
  also have "\<dots> \<le> x^2" using restarts by (simp only: mult_ac)
  finally have bt: "b*tau*tau \<le> x^2" .
  have "b*tau*1 \<le> b*tau*tau" using tau_large by (intro mult_le_mono2) simp
  also note bt
  finally have b1: "b*tau \<le> x^2" by simp
  have be: "b*tau*Suc e \<le> x^2" by (rule order_trans[OF mult_le_mono2[OF log_tau] bt])
  have div: "(12*L div G)*G \<le> 12*L" by (rule div_times_less_eq_dividend)
  have "16*(x^2*?q) \<le> 12*L" using div unfolding G by (simp add: mult_ac)
  then have q: "x^2*?q \<le> L" by linarith
  have mid: "b*tau*Suc e*?q \<le> L" by (rule order_trans[OF mult_le_mono1[OF be] q])
  have xl: "x^2 \<le> L" unfolding L by (rule power_increasing) (use x_large in simp_all)
  show ?thesis using bt b1 mid xl by (simp only: mult_Suc_right distrib_left mult.assoc; linarith)
qed

lemma deep_heavy_grid:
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

end

lemma cube_le_binary:
  fixes b :: nat
  assumes "10 \<le> b"
  shows "b^3 \<le> 2^b"
  using assms
proof (induction rule: nat_induct_at_least)
  case base
  show ?case by simp
next
  case (Suc b)
  have "4*Suc b \<le> 5*b" using Suc.hyps by arith
  then have "(4*Suc b)^3 \<le> (5*b)^3" by (rule power_mono) simp
  then have "64*(Suc b)^3 \<le> 125*b^3" by (simp only: power_mult_distrib; simp del: mult_Suc_right)
  also have "\<dots> \<le> 128*b^3" by simp
  finally have "(Suc b)^3 \<le> 2*b^3" by linarith
  also have "\<dots> \<le> 2^(Suc b)" using Suc.IH by simp
  finally show ?case .
qed

lemma deep_four_admissible:
  fixes b :: nat
  assumes "6 \<le> b"
  shows "256*b \<le> 4^b"
  using assms
proof (induction rule: nat_induct_at_least)
  case base
  show ?case by simp
next
  case (Suc b)
  have "Suc b \<le> 4*b" using Suc.hyps by linarith
  from mult_le_mono2[OF this, of 256] have "256*Suc b \<le> 4*(256*b)" by (simp add: mult_ac)
  also have "\<dots> \<le> 4^(Suc b)" using Suc.IH by simp
  finally show ?case .
qed

lemma deep_small_b_fallback:
  fixes b tau :: nat
  assumes "1 \<le> b" "b \<le> 5" "4 \<le> tau"
  shows "(2^b)^2 < 2^tau*tau^2*b"
proof -
  have t: "(2::nat)^4 \<le> 2^tau" "4^2 \<le> (tau::nat)^2"
  proof -
    show "(2::nat)^4 \<le> 2^tau" by (rule power_increasing[OF assms(3)]) simp
    show "4^2 \<le> (tau::nat)^2" by (rule power_mono[OF assms(3)]) simp
  qed
  have "256*b \<le> 2^tau*tau^2*b"
    using mult_le_mono1[OF mult_le_mono[OF t], of b] by simp
  moreover have "(2^b)^2 < 256*b"
  proof -
    consider "b=1" | "b=2" | "b=3" | "b=4" | "b=5" using assms(1,2) by arith
    then show ?thesis by cases simp_all
  qed
  ultimately show ?thesis by linarith
qed

definition deep_exponent where
  "deep_exponent b = Max {e. 2 \<le> e \<and> 2^(2^e)*(2^e)^2*b \<le> (2^b)^2}"

lemma deep_exponent_choice:
  assumes b: "6 \<le> b"
  defines "e \<equiv> deep_exponent b"
  shows "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b)^2"
    "\<And>j. 2 \<le> j \<Longrightarrow> 2^(2^j)*(2^j)^2*b \<le> (2^b)^2 \<Longrightarrow> (2::nat)^j \<le> 2^e"
proof -
  let ?E = "{j. 2 \<le> j \<and> 2^(2^j)*(2^j)^2*b \<le> (2^b)^2}"
  have power: "(2::nat)^b * 2^b = 4^b" by (simp add: power_mult_distrib[symmetric])
  have "2 \<in> ?E" using deep_four_admissible[OF b] by (simp add: power2_eq_square power)
  then have ne: "?E \<noteq> {}" by blast
  have cap: "j \<le> 2*b" if i: "j \<in> ?E" for j
  proof -
    have "1 \<le> ((2::nat)^j)^2*b" using b by simp
    then have "2^(2^j)*1 \<le> 2^(2^j)*((2^j)^2*b)" by (rule mult_le_mono2)
    also have "\<dots> \<le> (2^b)^2" using i by (simp add: mult.assoc)
    also have "\<dots> = 2^(2*b)" by (simp only: power_mult mult.commute[of 2 b])
    finally have "2^j \<le> 2*b" by simp
    moreover have "Suc j \<le> (2::nat)^j" by (induction j) simp_all
    ultimately show ?thesis by arith
  qed
  have fin: "finite ?E" by (rule finite_subset[of ?E "{..2*b}"]) (use cap in auto)
  have "e \<in> ?E" unfolding e_def deep_exponent_def by (rule Max_in[OF fin ne])
  then show "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b)^2" by auto
  fix j assume "2 \<le> j" "2^(2^j)*(2^j)^2*b \<le> (2^b)^2"
  then have "j \<in> ?E" by blast
  from Max_ge[OF fin this] show "(2::nat)^j \<le> 2^e" by (simp add: e_def deep_exponent_def)
qed

context deep_parameters
begin

lemma admissible_exponent_bounds:
  assumes maximal: "\<And>j. 2 \<le> j \<Longrightarrow> 2^(2^j)*(2^j)^2*b \<le> x^2 \<Longrightarrow> 2^j \<le> tau"
  shows "b < 3*tau" "tau \<le> 2*b"
proof -
  let ?a = "(2::nat)^tau"
  have cap: "1 \<le> tau^2*b" using tau_large b by simp
  have "?a*1 \<le> ?a*(tau^2*b)" by (rule mult_le_mono2[OF cap])
  also have "\<dots> \<le> x^2" using restarts by (simp add: mult.assoc)
  also have "\<dots> = 2^(2*b)" unfolding x by (simp only: power_mult mult.commute[of 2 b])
  finally show "tau \<le> 2*b" by simp
  show "b < 3*tau"
  proof (rule ccontr)
    assume "\<not> b < 3*tau"
    then have b12: "10 \<le> b" and small: "2*tau \<le> b" using tau_large by arith+
    have "2^(2*tau)*(2*tau)^2*b \<le> (2::nat)^b * (b^2*b)"
      using small by (simp only: mult.assoc; intro mult_le_mono power_mono power_increasing) simp_all
    also have "\<dots> = 2^b * b^3" by (simp add: power3_eq_cube power2_eq_square mult.assoc)
    also have "\<dots> \<le> 2^b * 2^b" by (rule mult_le_mono2[OF cube_le_binary[OF b12]])
    also have "\<dots> = x^2" unfolding x by (simp add: power2_eq_square)
    finally have "2^(2^Suc e)*(2^Suc e)^2*b \<le> x^2" by (simp add: tau)
    from maximal[OF _ this] e tau show False by simp
  qed
qed

end
end
