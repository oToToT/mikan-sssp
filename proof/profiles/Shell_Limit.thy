section \<open>How long the shell test can fail\<close>
theory Shell_Limit
  imports "Mikan_Band.Band_Search"
begin

text \<open>A shell at mass \<open>a\<close> is light if it adds at most
  \<open>a \<delta>(a) / (24L)\<close> (\<open>dy_shell\<close>). Grouping the failures by deficit bounds
  their number by \<open>O(L log L)\<close>. This theory shows that the count is tight:
  a profile of masses below the heavy threshold can fail
  \<open>L (log2 L - 3)\<close> shell tests in a row.

  A phase starts at mass \<open>A\<close>, with parent mass \<open>T = A 2^(2h)\<close>. It doubles
  \<open>h\<close> times. Each doubling from \<open>a\<close> to \<open>2a\<close> takes \<open>r = L/h\<close> equal integer
  steps. The next lemma checks both stopping tests at every step.\<close>

lemma slow_shell_step:
  fixes h r d i j A T L gain s :: nat
  assumes h: "4 \<le> h" and r: "0 < r" and d: "0 < d" and i: "i < h" and j: "j < r"
  defines "A \<equiv> r*d" and "T \<equiv> A*2^(2*h)" and "L \<equiv> r*h"
    and "gain \<equiv> 2^i*d" and "s \<equiv> (r+j)*gain"
  shows "s * deficit T s div (24*L) < gain" "8*(s+gain) < T"
proof -
  have g: "0 < gain" using d by (simp add: gain_def)
  have A: "0 < A" using r d by (simp add: A_def)
  have s: "0 < s" using r g by (simp add: s_def)
  have d_le: "d \<le> gain" by (simp add: gain_def)
  have "A \<le> s" unfolding A_def s_def by (rule mult_mono) (use d_le in auto)
  then have "T \<le> s*2^(2*h)" unfolding T_def by (rule mult_le_mono1)
  then have "T div s \<le> (s*2^(2*h)) div s" by (rule div_le_mono)
  then have quotient: "T div s \<le> 2^(2*h)" using s by simp
  have b: "deficit T s \<le> 2*h"
  proof (cases "T div s = 0")
    case False
    then have "(2::nat)^(bits (T div s)-1) \<le> 2^(2*h)"
      using two_power_bits_le[of "T div s"] quotient by linarith
    then show ?thesis by (simp add: deficit_def)
  qed (simp add: deficit_def)
  have "Suc (r+j) \<le> 2*r" using j by arith
  then have "Suc (r+j)*gain \<le> (2*r)*gain" by (rule mult_le_mono1)
  then have top: "s+gain \<le> (2*r)*gain" by (simp add: s_def add.commute)
  have "s * deficit T s \<le> ((2*r)*gain)*(2*h)" by (rule mult_mono) (use top b in auto)
  also have "\<dots> < gain*(24*L)" using r h g by (simp add: L_def algebra_simps)
  finally show "s * deficit T s div (24*L) < gain"
    using h r by (simp add: div_less_iff_less_mult L_def mult.commute)
  have p: "(2::nat)^(Suc i) \<le> 2^h" by (rule power_increasing) (use i in auto)
  have "(2*r)*gain = A*2^(Suc i)" by (simp add: A_def gain_def algebra_simps)
  then have small: "s+gain \<le> A*2^h" using top mult_le_mono2[OF p, of A] by linarith
  have p3: "(2::nat)^3 < 2^h" by (rule power_strict_increasing) (use h in auto)
  have "8*(s+gain) \<le> 8*(A*2^h)" by (rule mult_le_mono2[OF small])
  also have "\<dots> < (A*2^h)*2^h" using A p3 by simp
  also have "\<dots> = T" by (simp add: T_def mult_2 power_add mult.assoc)
  finally show "8*(s+gain) < T" .
qed

text \<open>A run records consecutive shell tests that are neither light nor
  heavy: each step from \<open>s\<close> to \<open>s+g\<close> adds more than the allowance and
  ends below \<open>T/8\<close>.\<close>

inductive shell_run :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
  for L T where
  empty: "shell_run L T a 0 a"
| snoc: "shell_run L T a k s \<Longrightarrow> s * deficit T s div (24*L) < g
    \<Longrightarrow> 8*(s+g) < T \<Longrightarrow> shell_run L T a (Suc k) (s+g)"

lemma shell_run_append:
  assumes first: "shell_run L T a k b" and second: "shell_run L T b t c"
  shows "shell_run L T a (k+t) c"
  using second first by (induction rule: shell_run.induct) (auto intro: shell_run.snoc)

lemma slow_shell_phase:
  fixes h r d :: nat
  assumes h: "4 \<le> h" and r: "0 < r" and d: "0 < d"
  shows "shell_run (r*h) (r*d*2^(2*h)) (r*d) (r*h) (r*d*2^h)"
proof -
  let ?T = "r*d*2^(2*h)"
  have block: "shell_run (r*h) ?T (r*(2^i*d)) j ((r+j)*(2^i*d))" if i: "i<h" and j: "j\<le>r" for i j
    using j
  proof (induction j)
    case 0 show ?case by (simp add: shell_run.empty)
  next
    case (Suc j)
    have prev: "shell_run (r*h) ?T (r*(2^i*d)) j ((r+j)*(2^i*d))" using Suc by simp
    note step = slow_shell_step[OF h r d i, of j]
    have "shell_run (r*h) ?T (r*(2^i*d)) (Suc j) ((r+j)*(2^i*d) + (2^i*d))"
      by (rule shell_run.snoc[OF prev]) (use Suc.prems step in auto)
    then show ?case by (simp add: add.commute)
  qed
  have phases: "shell_run (r*h) ?T (r*d) (i*r) (r*d*2^i)" if "i\<le>h" for i
    using that
  proof (induction i)
    case 0 show ?case by (simp add: shell_run.empty)
  next
    case (Suc i)
    have old: "shell_run (r*h) ?T (r*d) (i*r) (r*(2^i*d))"
      using Suc by (simp add: algebra_simps)
    have new: "shell_run (r*h) ?T (r*(2^i*d)) r ((r+r)*(2^i*d))"
      by (rule block) (use Suc.prems in auto)
    show ?case using shell_run_append[OF old new] by (simp add: mult_2 algebra_simps)
  qed
  show ?thesis using phases[of h] by (simp add: mult.commute)
qed

lemma slow_shell_phases:
  fixes q L A :: nat
  assumes L: "2^(q+2) dvd L" "0<L" and A: "L dvd A" "0<A"
  shows "shell_run L (A*2^(2^(q+2))) A (q*L) (A*2^(2^(q+2)-4))"
  using L A
proof (induction q arbitrary: L A)
  case 0 show ?case by (simp add: shell_run.empty)
next
  case (Suc q)
  let ?h = "(2::nat)^(q+2)"
  have h: "4 \<le> ?h" by (simp add: power_add)
  have dv: "?h dvd L" using Suc.prems(1) by (simp add: dvd_trans[of _ "2*?h" L])
  obtain r where l: "L = ?h*r" using dv by (elim dvdE)
  have r: "0<r" using l Suc.prems(2) by auto
  have "r dvd A" using l Suc.prems(3) by (meson dvd_triv_right dvd_trans)
  then obtain d where a: "A=r*d" by (elim dvdE)
  have d: "0<d" using a Suc.prems(4) by auto
  have first: "shell_run L (A*2^(2*?h)) A L (A*2^?h)"
    using slow_shell_phase[OF h r d] by (simp only: a l mult.commute)
  have suffix: "shell_run L ((A*2^?h)*2^?h) (A*2^?h) (q*L) ((A*2^?h)*2^(?h-4))"
    by (rule Suc.IH[OF dv Suc.prems(2)]) (use Suc.prems in auto)
  have total: "(A*2^?h)*2^?h=A*2^(2*?h)" by (simp add: mult_2 power_add mult.assoc)
  have ex: "?h+(?h-4) = 2*?h-4" using h by arith
  have finish: "(A*2^?h)*2^(?h-4)= A*2^(2*?h-4)" by (simp only: mult.assoc power_add[symmetric] ex)
  show ?case using shell_run_append[OF first suffix[unfolded total], unfolded finish]
    by (simp add: finish add.commute)
qed

text \<open>A run is a sequence of masses on which every test fails.\<close>

lemma shell_run_profile:
  assumes "shell_run L T a k z"
  shows "\<exists>s. s 0 = a \<and> s k = z \<and>
    (\<forall>i<k. s i < s (Suc i) \<and> \<not> dy_shell L T s i \<and> 8 * s (Suc i) < T)"
  using assms
proof (induction rule: shell_run.induct)
  case (empty a)
  show ?case by (intro exI[of _ "\<lambda>_. a"]) simp
next
  case (snoc a k s g)
  obtain f where f: "f 0 = a" "f k = s"
    "\<forall>i<k. f i < f (Suc i) \<and> \<not> dy_shell L T f i \<and> 8 * f (Suc i) < T"
    using snoc.IH by blast
  let ?f = "\<lambda>i. if i \<le> k then f i else s+g"
  have g: "0 < g" using snoc.hyps(2) by arith
  have last: "\<not> dy_shell L T ?f k"
    using snoc.hyps(2) f(2) by (simp add: dy_shell_def)
  have "\<forall>i<Suc k. ?f i < ?f (Suc i) \<and> \<not> dy_shell L T ?f i \<and> 8 * ?f (Suc i) < T"
  proof (intro allI impI)
    fix i assume "i < Suc k"
    then consider "i < k" | "i = k" by arith
    then show "?f i < ?f (Suc i) \<and> \<not> dy_shell L T ?f i \<and> 8 * ?f (Suc i) < T"
    proof cases
      case 1
      then show ?thesis using f(3) by (simp add: dy_shell_def)
    next
      case 2
      then show ?thesis using last g f(2) snoc.hyps(3) by simp
    qed
  qed
  then show ?case using f(1) by (intro exI[of _ ?f]) simp
qed

text \<open>Writing \<open>L = 2^(q+3)\<close>, the number of consecutive failed tests is
  \<open>q L = L (log2 L - 3)\<close>, with \<open>T = 2^L\<close>, and the profile starts at
  \<open>2^(L/2)\<close>.\<close>

theorem shell_mass_lower_bound:
  fixes q L :: nat
  assumes L: "L = 2^(q+3)"
  shows "\<exists>s. s 0 = 2^(L div 2) \<and>
    (\<forall>i<q*L. s i < s (Suc i) \<and> \<not> dy_shell L (2^L) s i \<and> 8 * s (Suc i) < 2^L)"
proof -
  let ?h = "(2::nat)^(q+2)"
  let ?a = "(2::nat)^?h"
  have H: "L=2*?h" using L by (simp add: power_add)
  have e: "q+3 \<le> ?h" using less_exp[of "q+2"] by arith
  have dv: "L dvd ?a" unfolding L by (rule le_imp_power_dvd[OF e])
  have T: "?a*2^?h = 2^L" by (simp add: H mult_2 power_add)
  have run: "shell_run L (2^L) ?a (q*L) (?a*2^(?h-4))"
    using slow_shell_phases[of q L ?a] dv H T by auto
  have start: "?a = 2^(L div 2)" using H by simp
  show ?thesis using shell_run_profile[OF run] unfolding start by blast
qed

end
