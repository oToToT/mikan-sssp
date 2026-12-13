theory Recursion_Cost
  imports Complex_Main "HOL-Library.Discrete_Functions"
begin

section \<open>Integer functions used by the code\<close>

text \<open>\<open>bits\<close> counts the significant bits of a natural number.\<close>

fun bits :: "nat \<Rightarrow> nat" where
  "bits x = (if x = 0 then 0 else Suc (bits (x div 2)))"

declare bits.simps [simp del]

lemma bits_0 [simp]: "bits 0 = 0"
  by (simp add: bits.simps)

lemma bits_pos: "0 < x \<Longrightarrow> bits x = Suc (bits (x div 2))"
  by (simp add: bits.simps)

lemma less_two_power_bits: "x < 2 ^ bits x"
proof (induction x rule: bits.induct)
  case (1 x)
  show ?case
  proof (cases "x = 0")
    case False
    then have "x div 2 < 2 ^ bits (x div 2)"
      using 1 by simp
    moreover have "x = 2 * (x div 2) + x mod 2" and "x mod 2 < 2"
      by simp_all
    ultimately have "x < 2 * 2 ^ bits (x div 2)"
      by linarith
    with False show ?thesis
      by (simp add: bits_pos)
  qed simp
qed

lemma two_power_bits_le: "0 < x \<Longrightarrow> 2 ^ (bits x - 1) \<le> x"
proof (induction x rule: bits.induct)
  case (1 x)
  show ?case
  proof (cases "x div 2 = 0")
    case True
    with 1 show ?thesis
      by (simp add: bits_pos)
  next
    case False
    then have half: "2 ^ (bits (x div 2) - 1) \<le> x div 2"
      using 1 by simp
    obtain b where b: "bits (x div 2) = Suc b"
      using False bits_pos by blast
    have "2 ^ (bits x - 1) = 2 * 2 ^ b"
      using 1(2) b by (simp add: bits_pos)
    also have "\<dots> \<le> 2 * (x div 2)"
      using half b by simp
    also have "\<dots> \<le> x"
      by simp
    finally show ?thesis .
  qed
qed

lemma bits_minus_one_le_log:
  assumes "0 < x"
  shows "real (bits x - 1) \<le> log 2 (real x)"
proof -
  have "(2::real) ^ (bits x - 1) \<le> real x"
    using two_power_bits_le[OF assms] by (metis of_nat_le_iff of_nat_numeral of_nat_power)
  then show ?thesis
    using assms by (simp add: le_log_iff powr_realpow)
qed

lemma bits_le_log_plus_one:
  assumes "0 < x"
  shows "real (bits x) \<le> log 2 (real x) + 1"
  using bits_minus_one_le_log[OF assms] bits_pos[OF assms] by simp

text \<open>\<open>fraction\<close> computes \<open>\<lfloor>value \<cdot> numerator / denominator\<rfloor>\<close> without overflow.\<close>

definition fraction :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fraction v a b = v div b * a + v mod b * a div b"

lemma fraction_eq: "fraction v a b = v * a div b"
proof (cases "b = 0")
  case False
  have "v * a = v mod b * a + (v div b * a) * b"
    by (metis div_mult_mod_eq add.commute add_mult_distrib mult.commute mult.left_commute)
  then have "v * a div b = (v mod b * a + (v div b * a) * b) div b"
    by simp
  also have "\<dots> = v div b * a + v mod b * a div b"
    using False by simp
  finally have "v * a div b = v div b * a + v mod b * a div b" .
  then show ?thesis
    by (simp add: fraction_def)
qed (simp add: fraction_def)

section \<open>Real-number facts\<close>

lemma ln2_ge_half: "1 / 2 \<le> ln (2::real)"
proof -
  have "ln (1 / 2::real) \<le> 1 / 2 - 1"
    by (rule ln_le_minus_one) simp
  then show ?thesis
    by (simp add: ln_div)
qed

lemma log2_one_plus_le:
  fixes y :: real
  assumes "0 \<le> y"
  shows "log 2 (1 + y) \<le> 2 * y"
proof -
  have ln2: "0 < ln (2::real)"
    by simp
  have "y * 1 \<le> y * (2 * ln 2)"
    using assms ln2_ge_half by (intro mult_left_mono) auto
  moreover have "ln (1 + y) \<le> y"
    using assms by (rule ln_add_one_self_le_self)
  ultimately have "ln (1 + y) \<le> 2 * y * ln 2"
    by (simp add: algebra_simps)
  then show ?thesis
    using ln2 by (simp add: log_def pos_divide_le_eq)
qed

lemma log2_8_7: "1 / 8 \<le> log 2 (8 / 7::real)"
proof -
  have "log 2 2 \<le> log 2 ((8 / 7::real) ^ 8)"
    by (subst log_le_cancel_iff) (simp_all add: power_divide)
  then show ?thesis
    by (simp add: log_nat_power)
qed

text \<open>The potential of a call: volume \<open>g\<close> and diameter parameter \<open>e\<close>.\<close>

definition Phi :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "Phi L g e = g * (1 + log 2 g / (12 * L)) * (1 + log 2 e / (96 * L))"

lemma Phi_le:
  assumes L: "0 < L" and g: "g = 0 \<or> 1 \<le> g" "g \<le> y" and e: "1 \<le> e" "e \<le> e'"
  shows "Phi L g e \<le> g * (1 + log 2 y / (12 * L)) * (1 + log 2 e' / (96 * L))"
proof (cases "g = 0")
  case False
  with g have g1: "1 \<le> g"
    by simp
  have X: "0 \<le> 1 + log 2 g / (12 * L)" "1 + log 2 g / (12 * L) \<le> 1 + log 2 y / (12 * L)"
    using g1 g(2) L by (simp_all add: divide_right_mono)
  have Y: "0 \<le> 1 + log 2 e / (96 * L)" "1 + log 2 e / (96 * L) \<le> 1 + log 2 e' / (96 * L)"
    using e L by (simp_all add: divide_right_mono)
  have "g * (1 + log 2 g / (12 * L)) \<le> g * (1 + log 2 y / (12 * L))"
    using X g1 by (intro mult_left_mono) auto
  moreover have "0 \<le> g * (1 + log 2 y / (12 * L))"
    using X g1 by simp
  ultimately show ?thesis
    unfolding Phi_def using X Y g1 by (intro mult_mono) auto
qed (simp add: Phi_def)

lemma Phi_nonneg: "0 < L \<Longrightarrow> g = 0 \<or> 1 \<le> g \<Longrightarrow> 1 \<le> e \<Longrightarrow> 0 \<le> Phi L g e"
  unfolding Phi_def by (cases "g = 0") (auto intro!: mult_nonneg_nonneg)

lemma Phi_ge: "0 < L \<Longrightarrow> g = 0 \<or> 1 \<le> g \<Longrightarrow> 1 \<le> e \<Longrightarrow> g \<le> Phi L g e"
proof (cases "g = 0")
  case False
  assume L: "0 < L" and g: "g = 0 \<or> 1 \<le> g" and e: "1 \<le> e"
  with False have g1: "1 \<le> g"
    by simp
  have "g * 1 * 1 \<le> g * (1 + log 2 g / (12 * L)) * (1 + log 2 e / (96 * L))"
    using L g1 e by (intro mult_mono) auto
  then show ?thesis
    by (simp add: Phi_def)
qed (simp add: Phi_def)

text \<open>
  Section 3, light cover, for one pad with core volume \<open>c\<close> and pad volume \<open>p\<close> inside a
  call of volume \<open>x\<close>.
\<close>

lemma light_pad_arith:
  fixes x c p L :: real
  assumes L: "1 \<le> L" and c: "1 \<le> c" "c \<le> x" and xL: "log 2 x \<le> L"
    and p: "c \<le> p" "p - c \<le> c * log 2 (x / c) / (24 * L)"
  shows "p * (1 + log 2 p / (12 * L)) \<le> c * (1 + log 2 x / (12 * L))"
    and "p \<le> 25 / 24 * c"
proof -
  define t where "t = log 2 (x / c)"
  define u where "u = t / L"
  define A where "A = log 2 x / (12 * L)"
  have x0: "0 < x"
    using c by simp
  have t0: "0 \<le> t"
    using c by (simp add: t_def)
  have tx: "t = log 2 x - log 2 c"
    using c by (simp add: t_def log_divide)
  have "0 \<le> log 2 c"
    using c by simp
  then have tL: "t \<le> L"
    using tx xL by simp
  have u0: "0 \<le> u"
    using t0 L by (simp add: u_def)
  have u1: "u \<le> 1"
    using tL L by (simp add: u_def)
  have A0: "0 \<le> A"
    using c L by (simp add: A_def)
  have A1: "A \<le> 1 / 12"
    using xL L by (simp add: A_def divide_le_eq)
  have pu: "p \<le> c * (1 + u / 24)"
  proof -
    have "c * log 2 (x / c) / (24 * L) = c * u / 24"
      using L by (simp add: u_def t_def field_simps)
    then have "p \<le> c + c * u / 24"
      using p(2) by linarith
    then show ?thesis
      by (simp add: distrib_left)
  qed
  show "p \<le> 25 / 24 * c"
  proof -
    have "c * (1 + u / 24) \<le> c * (25 / 24)"
      using u1 c by (intro mult_left_mono) auto
    then show ?thesis
      using pu by simp
  qed
  have p1: "1 \<le> p"
    using c p by simp
  have "log 2 p \<le> log 2 (c * (1 + u / 24))"
    using pu p1 u0 by (subst log_le_cancel_iff) auto
  also have "\<dots> = log 2 c + log 2 (1 + u / 24)"
    using c u0 by (subst log_mult) auto
  also have "log 2 (1 + u / 24) \<le> 2 * (u / 24)"
    using u0 by (intro log2_one_plus_le) simp
  finally have "log 2 p \<le> log 2 x - t + u / 12"
    using tx by simp
  then have "log 2 p / (12 * L) \<le> (log 2 x - t + u / 12) / (12 * L)"
    using L by (intro divide_right_mono) auto
  also have "\<dots> = A - u / 12 + u / (144 * L)"
    using L by (simp add: A_def u_def field_simps)
  also have "u / (144 * L) \<le> u / 144"
    using u0 L by (intro divide_left_mono) auto
  finally have lp: "1 + log 2 p / (12 * L) \<le> 1 + A - 11 * u / 144"
    by simp
  have lp0: "0 \<le> 1 + log 2 p / (12 * L)"
    using p1 L by simp
  have "p * (1 + log 2 p / (12 * L)) \<le> c * (1 + u / 24) * (1 + log 2 p / (12 * L))"
    using pu lp0 by (rule mult_right_mono)
  also have "\<dots> \<le> c * (1 + u / 24) * (1 + A - 11 * u / 144)"
    using lp c u0 by (intro mult_left_mono) auto
  also have "\<dots> \<le> c * (1 + A)"
  proof -
    have "(1 + u / 24) * (1 + A - 11 * u / 144) = 1 + A + u * (A / 24 - 5 / 144) - 11 / 3456 * (u * u)"
      by (simp add: field_simps)
    moreover have "u * (A / 24 - 5 / 144) \<le> 0"
      using u0 A1 by (intro mult_nonneg_nonpos) auto
    moreover have "0 \<le> u * u"
      by simp
    ultimately have "(1 + u / 24) * (1 + A - 11 * u / 144) \<le> 1 + A"
      by linarith
    then have "c * ((1 + u / 24) * (1 + A - 11 * u / 144)) \<le> c * (1 + A)"
      using c by (intro mult_left_mono) auto
    then show ?thesis
      by (simp add: mult.assoc)
  qed
  finally show "p * (1 + log 2 p / (12 * L)) \<le> c * (1 + log 2 x / (12 * L))"
    by (simp add: A_def)
qed

text \<open>Section 3, heavy cover: the three pieces \<open>G\<^sub>0\<close>, \<open>G\<^sub>1\<close> and \<open>G\<^sub>2\<close>.\<close>

lemma heavy_arith:
  fixes L x d g0 g1 g2 e0 e1 e2 :: real
  assumes L: "1 \<le> L" and x: "1 \<le> x" "log 2 x \<le> L" and d: "1 \<le> d" "log 2 d \<le> 3 * L"
    and g: "g0 = 0 \<or> 1 \<le> g0" "g1 = 0 \<or> 1 \<le> g1" "g2 = 0 \<or> 1 \<le> g2"
    and small: "8 * g0 \<le> 7 * x" "g1 \<le> x" "8 * g2 \<le> 7 * x"
    and total: "g0 + g1 + g2 \<le> x + 2 * x / (384 * L)"
    and e: "1 \<le> e0" "e0 \<le> d" "1 \<le> e1" "2 * e1 \<le> d" "1 \<le> e2" "e2 \<le> d"
  shows "Phi L g0 e0 + Phi L g1 e1 + Phi L g2 e2 \<le> Phi L x d"
proof -
  define A where "A = log 2 x / (12 * L)"
  define F where "F = 1 + log 2 d / (96 * L)"
  define a where "a = 1 / (96 * L)"
  have L0: "0 < L"
    using L by simp
  have A0: "0 \<le> A" and A1: "A \<le> 1 / 12"
    using x L by (simp_all add: A_def divide_le_eq)
  have F1: "1 \<le> F"
    using d L by (simp add: F_def)
  have F2: "F \<le> 33 / 32"
    using d L by (simp add: F_def divide_le_eq)
  have a0: "0 \<le> a"
    using L by (simp add: a_def)
  have shrunk: "1 + log 2 (7 / 8 * x) / (12 * L) \<le> 1 + A - a"
  proof -
    have "log 2 (7 / 8 * x) = log 2 (x / (8 / 7))"
      by (simp add: field_simps)
    also have "\<dots> = log 2 x - log 2 (8 / 7)"
      using x by (subst log_divide) auto
    finally have "log 2 (7 / 8 * x) \<le> log 2 x - 1 / 8"
      using log2_8_7 by simp
    then have "log 2 (7 / 8 * x) / (12 * L) \<le> (log 2 x - 1 / 8) / (12 * L)"
      using L by (intro divide_right_mono) auto
    then show ?thesis
      by (simp add: A_def a_def diff_divide_distrib)
  qed
  have halved: "1 + log 2 (d / 2) / (96 * L) = F - a"
    using d by (simp add: F_def a_def log_divide diff_divide_distrib)
  have T0: "Phi L g0 e0 \<le> g0 * (1 + A - a) * F"
  proof -
    have "Phi L g0 e0 \<le> g0 * (1 + log 2 (7 / 8 * x) / (12 * L)) * F"
      unfolding F_def using L0 g(1) small(1) e(1,2) by (intro Phi_le) auto
    also have "\<dots> \<le> g0 * (1 + A - a) * F"
      using shrunk g(1) F1 by (intro mult_right_mono mult_left_mono) auto
    finally show ?thesis .
  qed
  have T2: "Phi L g2 e2 \<le> g2 * (1 + A - a) * F"
  proof -
    have "Phi L g2 e2 \<le> g2 * (1 + log 2 (7 / 8 * x) / (12 * L)) * F"
      unfolding F_def using L0 g(3) small(3) e(5,6) by (intro Phi_le) auto
    also have "\<dots> \<le> g2 * (1 + A - a) * F"
      using shrunk g(3) F1 by (intro mult_right_mono mult_left_mono) auto
    finally show ?thesis .
  qed
  have T1: "Phi L g1 e1 \<le> g1 * (1 + A) * (F - a)"
  proof -
    have "Phi L g1 e1 \<le> g1 * (1 + log 2 x / (12 * L)) * (1 + log 2 (d / 2) / (96 * L))"
      using L0 g(2) small(2) e(3,4) by (intro Phi_le) auto
    then show ?thesis
      by (simp add: halved A_def)
  qed
  define P where "P = (1 + A) * F"
  have P2: "P \<le> 2"
  proof -
    have "(1 + A) * F \<le> 13 / 12 * (33 / 32)"
      using A0 A1 F1 F2 by (intro mult_mono) auto
    then show ?thesis
      by (simp add: P_def)
  qed
  have g0': "0 \<le> g0" "0 \<le> g1" "0 \<le> g2"
    using g by auto
  have "g0 * (1 + A - a) * F = g0 * P - g0 * (a * F)"
    by (simp add: P_def algebra_simps)
  moreover have "g2 * (1 + A - a) * F = g2 * P - g2 * (a * F)"
    by (simp add: P_def algebra_simps)
  moreover have "g1 * (1 + A) * (F - a) = g1 * P - g1 * (a * (1 + A))"
    by (simp add: P_def algebra_simps)
  moreover have "g0 * a \<le> g0 * (a * F)" "g2 * a \<le> g2 * (a * F)" "g1 * a \<le> g1 * (a * (1 + A))"
  proof -
    have aF: "a * 1 \<le> a * F" and aA: "a * 1 \<le> a * (1 + A)"
      using a0 F1 A0 by (intro mult_left_mono; simp)+
    show "g0 * a \<le> g0 * (a * F)" "g2 * a \<le> g2 * (a * F)" "g1 * a \<le> g1 * (a * (1 + A))"
      using aF aA g0' by (intro mult_left_mono; simp)+
  qed
  ultimately have "Phi L g0 e0 + Phi L g1 e1 + Phi L g2 e2 \<le> (g0 + g1 + g2) * (P - a)"
    using T0 T1 T2 by (simp add: algebra_simps)
  also have "\<dots> \<le> (x + 2 * x / (384 * L)) * (P - a)"
  proof -
    have "1 * 1 \<le> (1 + A) * F"
      using A0 F1 by (intro mult_mono) auto
    moreover have "a \<le> 1"
      using L by (simp add: a_def)
    ultimately have "a \<le> P"
      by (simp add: P_def)
    then show ?thesis
      using total by (intro mult_right_mono) auto
  qed
  also have "\<dots> \<le> x * P"
  proof -
    define y where "y = 2 * x / (384 * L)"
    have "y * P \<le> y * 2"
      using P2 x L by (intro mult_left_mono) (auto simp: y_def)
    also have "\<dots> = x * a"
      using L by (simp add: a_def y_def)
    finally have "y * P \<le> x * a" .
    moreover have "0 \<le> y * a"
      using x L a0 by (simp add: y_def)
    moreover have "(x + y) * (P - a) = x * P - x * a + y * P - y * a"
      by (simp add: algebra_simps)
    ultimately show ?thesis
      unfolding y_def by linarith
  qed
  also have "\<dots> = Phi L x d"
    by (simp add: Phi_def P_def A_def F_def)
  finally show ?thesis .
qed

section \<open>Recursion trees\<close>

datatype 'v call = Call (piece: "'v set") (dpar: nat) (children: "'v call list")

fun subtrees :: "'v call \<Rightarrow> 'v call set" where
  "subtrees (Call P d cs) = insert (Call P d cs) (\<Union> (set (map subtrees cs)))"

text \<open>The sum of \<open>f\<close> over every call in the tree.\<close>

fun tsum :: "('v call \<Rightarrow> real) \<Rightarrow> 'v call \<Rightarrow> real" where
  "tsum f (Call P d cs) = f (Call P d cs) + sum_list (map (tsum f) cs)"

declare tsum.simps [simp del] subtrees.simps [simp del]

lemma subtrees_self: "t \<in> subtrees t"
  by (cases t) (simp add: subtrees.simps)

lemma subtrees_child: "c \<in> set (children t) \<Longrightarrow> subtrees c \<subseteq> subtrees t"
  by (cases t) (auto simp add: subtrees.simps)

lemma tsum_add: "tsum (\<lambda>s. f s + g s) t = tsum f t + tsum g t"
proof (induction t)
  case (Call P d cs)
  have "sum_list (map (tsum (\<lambda>s. f s + g s)) cs) = sum_list (map (tsum f) cs) + sum_list (map (tsum g) cs)"
  proof -
    have "map (tsum (\<lambda>s. f s + g s)) cs = map (\<lambda>c. tsum f c + tsum g c) cs"
      using Call by (intro map_cong) auto
    then show ?thesis
      by (simp only: sum_list_addf)
  qed
  then show ?case
    by (simp add: tsum.simps)
qed

locale recursion =
  fixes U :: "'v set" and mass :: "'v \<Rightarrow> nat" and L :: nat
  assumes finite_U: "finite U"
    and mass_pos: "\<And>v. v \<in> U \<Longrightarrow> 1 \<le> mass v"
    and L_pos: "1 \<le> L"
    and mass_U: "sum mass U \<le> 2 ^ L"
begin

definition vol :: "'v set \<Rightarrow> nat" where
  "vol S = sum mass S"

definition h :: nat where
  "h = 384 * L"

subsection \<open>Volumes\<close>

lemma finite_sub: "S \<subseteq> U \<Longrightarrow> finite S"
  using finite_U by (rule finite_subset[rotated])

lemma vol_mono: "S \<subseteq> T \<Longrightarrow> T \<subseteq> U \<Longrightarrow> vol S \<le> vol T"
  unfolding vol_def using finite_sub by (intro sum_mono2) auto

lemma vol_U: "vol U \<le> 2 ^ L"
  using mass_U by (simp add: vol_def)

lemma vol_le: "S \<subseteq> U \<Longrightarrow> vol S \<le> 2 ^ L"
  using vol_mono[of S U] vol_U by simp

lemma card_le_vol: "S \<subseteq> U \<Longrightarrow> card S \<le> vol S"
proof -
  assume S: "S \<subseteq> U"
  have "card S = (\<Sum>v\<in>S. 1)"
    by simp
  also have "\<dots> \<le> vol S"
    unfolding vol_def using S mass_pos by (intro sum_mono) auto
  finally show ?thesis .
qed

lemma vol_pos:
  assumes "S \<subseteq> U" "S \<noteq> {}"
  shows "1 \<le> vol S"
proof -
  have "card S \<noteq> 0"
    using assms finite_sub by auto
  then show ?thesis
    using card_le_vol[OF assms(1)] by linarith
qed

lemma vol_diff: "S \<subseteq> T \<Longrightarrow> T \<subseteq> U \<Longrightarrow> vol (T - S) = vol T - vol S"
  unfolding vol_def using finite_sub by (intro sum_diff_nat) (auto dest: finite_subset)

lemma log_vol_le: "S \<subseteq> U \<Longrightarrow> S \<noteq> {} \<Longrightarrow> log 2 (real (vol S)) \<le> real L"
proof -
  assume S: "S \<subseteq> U" "S \<noteq> {}"
  have "real (vol S) \<le> 2 ^ L"
    using vol_le[OF S(1)] by (metis of_nat_le_iff of_nat_numeral of_nat_power)
  then have "log 2 (real (vol S)) \<le> log 2 (2 ^ L)"
    using vol_pos[OF S] by (subst log_le_cancel_iff) auto
  also have "\<dots> = real L" by (simp add: log_nat_power)
  finally show ?thesis .
qed

lemma log_d_le:
  assumes d: "1 \<le> d" "d \<le> 4 * card U"
  shows "log 2 (real d) \<le> 3 * real L"
proof -
  have "d \<le> 2 ^ (L + 2)"
    using d(2) card_le_vol[of U] vol_U by (simp add: power_add)
  then have "real d \<le> 2 ^ (L + 2)"
    by (metis of_nat_le_iff of_nat_numeral of_nat_power)
  then have "log 2 (real d) \<le> log 2 (2 ^ (L + 2))"
    using d(1) by (subst log_le_cancel_iff) auto
  also have "\<dots> = real (L + 2)"
    by (subst log_nat_power) auto
  finally show ?thesis
    using L_pos by simp
qed

lemma nat_real_cases: "real (n::nat) = 0 \<or> 1 \<le> real n"
  by auto

text \<open>Facts about one pad of a light cover.\<close>

lemma pad_facts:
  assumes sub: "core \<subseteq> pad" "pad \<subseteq> P" "P \<subseteq> U"
    and heavy_check: "vol core < (vol P + 7) div 8"
    and light_check: "vol pad - vol core \<le> fraction (vol core) (bits (vol P div vol core) - 1) (24 * L)"
  shows "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
           \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L))"
    and "8 * vol pad \<le> 7 * vol P"
proof -
  have cp: "vol core \<le> vol pad" and pP: "vol pad \<le> vol P"
    using sub vol_mono by auto
  have 8: "8 * vol core < vol P"
    using heavy_check by linarith
  have "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
           \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L)) \<and> 8 * vol pad \<le> 7 * vol P"
  proof (cases "vol core = 0")
    case True
    then have "vol pad = 0"
      using light_check by (simp add: fraction_eq)
    with True show ?thesis
      by simp
  next
    case False
    then have c1: "1 \<le> vol core"
      by simp
    have P_ne: "P \<noteq> {}"
    proof
      assume "P = {}"
      then have "core = {}"
        using sub by auto
      then show False
        using c1 by (simp add: vol_def)
    qed
    have q: "0 < vol P div vol core"
      using cp pP c1 by (simp add: div_greater_zero_iff)
    have "real (vol pad - vol core)
          \<le> real (vol core * (bits (vol P div vol core) - 1) div (24 * L))"
      using light_check by (simp add: fraction_eq)
    also have "\<dots> \<le> real (vol core * (bits (vol P div vol core) - 1)) / real (24 * L)"
      by (rule of_nat_div_le_of_nat)
    also have "\<dots> \<le> real (vol core) * log 2 (real (vol P) / real (vol core)) / (24 * real L)"
    proof -
      have "real (bits (vol P div vol core) - 1) \<le> log 2 (real (vol P div vol core))"
        using q by (rule bits_minus_one_le_log)
      also have "\<dots> \<le> log 2 (real (vol P) / real (vol core))"
        using q c1 of_nat_div_le_of_nat[of "vol P" "vol core"] by (subst log_le_cancel_iff) auto
      finally show ?thesis
        using L_pos by (simp add: divide_right_mono mult_left_mono)
    qed
    finally have growth: "real (vol pad) - vol core
                            \<le> real (vol core) * log 2 (real (vol P) / real (vol core)) / (24 * real L)"
      using cp by (simp add: of_nat_diff)
    have arith: "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
                   \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L))"
           "real (vol pad) \<le> 25 / 24 * real (vol core)"
      using L_pos c1 cp pP growth log_vol_le[OF sub(3) P_ne]
      by (intro light_pad_arith; simp)+
    have "8 * real (vol pad) \<le> 7 * real (vol P)"
      using arith(2) 8 by linarith
    then have "8 * vol pad \<le> 7 * vol P"
      by linarith
    with arith(1) show ?thesis
      by simp
  qed
  then show "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
           \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L))" and "8 * vol pad \<le> 7 * vol P"
    by auto
qed

subsection \<open>Three children of a heavy split\<close>

lemma heavy_children:
  assumes P: "P \<subseteq> U" "P \<noteq> {}" and d: "2 \<le> d" "d \<le> 4 * card U"
    and sets: "oc \<subseteq> op" "op \<subseteq> P" "ic \<subseteq> ip" "ip \<subseteq> P"
    and cores: "(vol P + 7) div 8 \<le> vol oc" "(vol P + 7) div 8 \<le> vol ic"
    and shells: "vol op - vol oc \<le> vol P div h" "vol ip - vol ic \<le> vol P div h"
  shows "8 * vol (op - ic) \<le> 7 * vol P" "8 * vol (P - oc) \<le> 7 * vol P"
    "Phi L (vol (op - ic)) d + Phi L (vol (op \<inter> ip)) (d div 2) + Phi L (vol (P - oc)) d
      \<le> Phi L (vol P) d"
proof -
  define x where "x = real (vol P)"
  have x1: "1 \<le> x"
    using vol_pos[OF P] by (simp add: x_def)
  have xL: "log 2 x \<le> L"
    using log_vol_le[OF P] by (simp add: x_def)
  have dL: "log 2 (real d) \<le> 3 * real L"
    using d by (intro log_d_le) auto
  have U: "op \<subseteq> U" "ip \<subseteq> U" "oc \<subseteq> U" "ic \<subseteq> U"
    using sets P by auto
  have big: "vol P \<le> 8 * vol oc" "vol P \<le> 8 * vol ic"
    using cores by linarith+
  have g0: "8 * vol (op - ic) \<le> 7 * vol P"
  proof -
    have "vol (op - ic) \<le> vol (P - ic)"
      using sets P by (intro vol_mono) auto
    also have "\<dots> = vol P - vol ic"
      using sets P by (intro vol_diff) auto
    finally show ?thesis
      using big by linarith
  qed
  have g2: "8 * vol (P - oc) \<le> 7 * vol P"
    using vol_diff[of oc P] sets P big by auto
  have g1: "vol (op \<inter> ip) \<le> vol P"
    using sets P by (intro vol_mono) auto
  have total: "vol (op - ic) + vol (op \<inter> ip) + vol (P - oc) \<le> vol P + 2 * (vol P div h)"
  proof -
    have "vol (op - ic) + vol (op \<inter> ip) = vol op + vol (op \<inter> ip - ic)"
    proof -
      have "(op - ic) \<union> (op \<inter> ip) = op" "(op - ic) \<inter> (op \<inter> ip) = op \<inter> ip - ic"
        using sets by auto
      moreover have "finite (op - ic)" "finite (op \<inter> ip)"
        using U finite_sub by auto
      ultimately show ?thesis
        unfolding vol_def by (metis sum.union_inter)
    qed
    also have "vol (op \<inter> ip - ic) \<le> vol (ip - ic)"
      using U by (intro vol_mono) auto
    also have "vol (ip - ic) = vol ip - vol ic"
      using sets U by (intro vol_diff) auto
    finally have "vol (op - ic) + vol (op \<inter> ip) \<le> vol op + (vol ip - vol ic)"
      by simp
    moreover have "vol (P - oc) = vol P - vol oc"
      using sets P by (intro vol_diff) auto
    moreover have "vol oc \<le> vol op" "vol oc \<le> vol P"
      using sets P vol_mono by auto
    ultimately show ?thesis
      using shells by linarith
  qed
  have total': "real (vol (op - ic)) + real (vol (op \<inter> ip)) + real (vol (P - oc))
                  \<le> x + 2 * x / (384 * real L)"
  proof -
    have "real (vol (op - ic) + vol (op \<inter> ip) + vol (P - oc)) \<le> real (vol P + 2 * (vol P div h))"
      using total by (simp only: of_nat_le_iff)
    then have "real (vol (op - ic)) + real (vol (op \<inter> ip)) + real (vol (P - oc))
                 \<le> real (vol P) + 2 * real (vol P div h)"
      by (simp only: of_nat_add of_nat_mult of_nat_numeral)
    moreover have "real (vol P div h) \<le> x / (384 * real L)"
      using of_nat_div_le_of_nat[of "vol P" h] by (simp add: x_def h_def)
    ultimately show ?thesis
      unfolding x_def by linarith
  qed
  show "8 * vol (op - ic) \<le> 7 * vol P" by (rule g0)
  show "8 * vol (P - oc) \<le> 7 * vol P" by (rule g2)
  show "Phi L (vol (op - ic)) d + Phi L (vol (op \<inter> ip)) (d div 2) + Phi L (vol (P - oc)) d
      \<le> Phi L (vol P) d"
    unfolding x_def[symmetric]
  proof (rule heavy_arith)
    show "1 \<le> real L" using L_pos by simp
    show "1 \<le> x" by (rule x1)
    show "log 2 x \<le> real L" by (rule xL)
    show "1 \<le> real d" using d by simp
    show "log 2 (real d) \<le> 3 * real L" by (rule dL)
    show "8 * real (vol (op - ic)) \<le> 7 * x" using g0 unfolding x_def by linarith
    show "real (vol (op \<inter> ip)) \<le> x" using g1 unfolding x_def by simp
    show "8 * real (vol (P - oc)) \<le> 7 * x" using g2 unfolding x_def by linarith
    show "real (vol (op - ic)) + real (vol (op \<inter> ip)) + real (vol (P - oc)) \<le> x + 2 * x / (384 * real L)"
      by (rule total')
    have half: "1 \<le> d div 2" "2 * (d div 2) \<le> d" using d by arith+
    show "1 \<le> real d" "real d \<le> real d" "1 \<le> real (d div 2)"
        "2 * real (d div 2) \<le> real d" "1 \<le> real d" "real d \<le> real d"
      using d half by linarith+
  qed auto
qed

end

end
