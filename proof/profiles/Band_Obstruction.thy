section \<open>A staircase that spoils every peel\<close>
theory Band_Obstruction
  imports "Mikan_Band.Band_Search"
begin

text \<open>The block test with one level of peels and no growth cap
  (\<open>choose_band\<close>) can be slow. On the staircase below, the ball grows by
  \<open>p\<close> bits every \<open>G\<close> shells. When \<open>G < 2^p\<close>, no peel of \<open>G\<close> shells to each
  side is light, although the ball is not yet heavy, so the search runs
  for about \<open>L/(4p)\<close> blocks. With \<open>G = 16 L^(1/4)\<close> and
  \<open>L = 2^(8b)\<close>, \<open>p = 2b+5\<close> suffices, and this is \<open>\<Omega>(L/b)\<close> blocks.\<close>

definition staircase_mass :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "staircase_mass L G p i = 2 ^ min L (p * (i div G))"

lemma staircase_mono:
  "i \<le> j \<Longrightarrow> staircase_mass L G p i \<le> staircase_mass L G p j"
  unfolding staircase_mass_def by (intro power_increasing min.mono mult_le_mono2 div_le_mono) simp_all

theorem band_window_obstruction:
  fixes L G p i :: nat
  assumes L: "0 < L" and G: "0 < G" and jump: "Suc G \<le> 2^p"
    and room: "p * Suc (i div G) + 4 \<le> L"
  defines "s \<equiv> staircase_mass L G p"
  shows "8 * s (i+G) < 2^L"
    "s i * (deficit (2^L) (s i) * G) div (12*L) < s (i+G) - s (i-G)"
proof -
  let ?a = "p * (i div G)"
  have le: "?a \<le> L" "?a+p \<le> L" "?a+p+4 \<le> L" using room by simp_all
  have u: "s i = 2^?a" by (simp add: s_def staircase_mass_def le)
  have v: "s (i+G) = 2^(?a+p)" using G le by (simp add: s_def staircase_mass_def add_ac)
  have "8 * s (i+G) < 16 * s (i+G)" by (simp add: v)
  also have "\<dots> = 2^(?a+p+4)" unfolding v by (simp only: power_add[of _ _ 4]) simp
  also have "\<dots> \<le> 2^L" by (rule power_increasing[OF le(3)]) simp
  finally show "8 * s (i+G) < 2^L" .
  have pos: "0 < s i" by (simp add: u)
  have "deficit (2^L) (s i) \<le> deficit (2^L) 1"
    by (rule deficit_antimono) (use pos in simp_all)
  also have "\<dots> \<le> L"
  proof -
    have "(2::nat)^(bits (2^L)-1) \<le> 2^L" by (rule two_power_bits_le) simp
    then show ?thesis by (simp add: deficit_def power_le_imp_le_exp)
  qed
  finally have de: "deficit (2^L) (s i) \<le> L" .
  have "s i * (deficit (2^L) (s i) * G) \<le> s i * (L*G)"
    by (intro mult_le_mono2 mult_le_mono1 de)
  also have "\<dots> < (s i * G) * (12*L)" using L G pos by (simp add: mult_ac)
  finally have small: "s i * (deficit (2^L) (s i) * G) div (12*L) < s i*G"
    using L by (simp add: div_less_iff_less_mult)
  have "s i * Suc G \<le> s i * 2^p" by (rule mult_le_mono2[OF jump])
  then have grow: "s i * G + s i \<le> s (i+G)" unfolding v u by (simp add: power_add add_ac mult.commute)
  have "s (i-G) \<le> s i" unfolding s_def by (rule staircase_mono) simp
  then show "s i * (deficit (2^L) (s i) * G) div (12*L) < s (i+G) - s (i-G)"
    using small grow by arith
qed

text \<open>So the search neither accepts nor declares a heavy side in the
  first \<open>n\<close> blocks while \<open>4pn + 4 \<le> L\<close>.\<close>

corollary choose_band_exhausts:
  fixes L G p n :: nat
  assumes L: "0 < L" and G: "0 < G" and jump: "Suc G \<le> 2^p"
    and room: "p * (4*n) + 4 \<le> L"
  shows "choose_band L (2^L) G (staircase_mass L G p) n = None"
proof -
  let ?s = "staircase_mass L G p"
  let ?test = "\<lambda>k. (2^L+7) div 8 \<le> ?s (4*G*Suc k) \<or> dy_block L (2^L) G ?s k"
  have fits: "p * Suc (i div G) + 4 \<le> L" if "i < 4*G*n" for i
  proof -
    have "i div G < 4*n" using that G by (simp add: div_less_iff_less_mult mult_ac)
    then have "p * Suc (i div G) \<le> p*(4*n)" by (intro mult_le_mono2) simp
    then show ?thesis using room by arith
  qed
  have bad: "\<not> ?test k" if k: "k<n" for k
  proof -
    let ?i = "(4*k+3)*G"
    have cmp: "4*k+3 < 4*n" using k by arith
    have ilt: "?i < 4*G*n" using mult_strict_right_mono[OF cmp G] by (simp add: mult_ac)
    have end_eq: "?i+G = 4*G*Suc k" by (simp add: algebra_simps)
    have "8 * ?s (4*G*Suc k) < 2^L"
      using band_window_obstruction(1)[OF L G jump fits[OF ilt]] by (simp only: end_eq)
    then have small: "\<not> (2^L+7) div 8 \<le> ?s (4*G*Suc k)" by presburger
    have "\<not> dy_block L (2^L) G ?s k"
    proof
      assume blk: "dy_block L (2^L) G ?s k"
      have mono: "\<And>i. ?s i \<le> ?s (Suc i)" by (rule staircase_mono[where L=L and G=G and p=p]) simp
      have start: "0 < ?s 0" by (simp add: staircase_mass_def)
      obtain i where i: "i < 4*G*k+3*G"
        "?s (i+G)-?s (i-G) \<le> ?s i * (deficit (2^L) (?s i)*G) div (12*L)"
        using dy_block_shell[where s="?s" and T="2^L" and k=k, OF G L start mono blk]
        by (elim exE conjE) (rule that; assumption)
      have "i < 4*G*n" using i(1) ilt by (simp add: algebra_simps)
      then show False using band_window_obstruction(2)[OF L G jump fits, of i] i(2) by simp
    qed
    then show ?thesis using small by blast
  qed
  have "List.find ?test [0..<n] = None" using bad by (simp add: find_None_iff)
  then show ?thesis unfolding choose_band_def by simp
qed

end
