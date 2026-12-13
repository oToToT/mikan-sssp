section \<open>Shell tests on blocks\<close>
theory Band_Search
  imports "Mikan_Math.Ball_Budget"
begin

text \<open>
  A band reaches \<open>G\<close> shells to either side of a cut. Its mass has to be small too, not only
  the mass of the one shell that becomes the pad. The search therefore tests blocks of \<open>4G\<close>
  consecutive shells first. A block is light when it adds at most \<open>2G\<close> times what a single
  shell may add. Then one of its \<open>2G\<close> middle shells is light by counting, and the band of
  that shell lies inside the block. A block that fails multiplies the mass by more than a
  failed shell does, so the number of shells searched grows only by a constant factor.

  All lemmas are about a monotone sequence \<open>s\<close>. Index \<open>i\<close> is the ball of radius number \<open>i\<close>.
\<close>

lemma seq_mono:
  fixes s :: "nat \<Rightarrow> nat"
  assumes "\<And>i. s i \<le> s (Suc i)" "i \<le> j"
  shows "s i \<le> s j"
  using assms by (rule lift_Suc_mono_le)

lemma bits_mono: "x \<le> y \<Longrightarrow> bits x \<le> bits y"
proof (rule ccontr)
  assume le: "x \<le> y" and "\<not> bits x \<le> bits y"
  then have step: "bits y \<le> bits x - 1" by arith
  have pos: "0 < x" using \<open>\<not> bits x \<le> bits y\<close> by (cases "x = 0") auto
  have "(2::nat) ^ bits y \<le> 2 ^ (bits x - 1)" by (intro power_increasing step) simp
  also have "\<dots> \<le> x" by (rule two_power_bits_le[OF pos])
  finally show False using less_two_power_bits[of y] le by arith
qed

subsection \<open>A light block has a light shell in its middle\<close>

lemma middle_shell:
  fixes s :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i. s i \<le> s (Suc i)"
    and block: "s (a + 4*G) - s a < 2*G*Suc q"
  shows "\<exists>i. a + G \<le> i \<and> i < a + 3*G \<and> s (Suc i) - s i \<le> q"
proof (rule ccontr)
  assume no: "\<not> (\<exists>i. a + G \<le> i \<and> i < a + 3*G \<and> s (Suc i) - s i \<le> q)"
  have grow: "s (a + G) + l * Suc q \<le> s (a + G + l)" if "l \<le> 2*G" for l
    using that
  proof (induction l)
    case 0 then show ?case by simp
  next
    case (Suc l)
    have "\<not> s (Suc (a + G + l)) - s (a + G + l) \<le> q" using no Suc.prems by auto
    then have "s (a + G + l) + Suc q \<le> s (Suc (a + G + l))" by arith
    moreover have "s (a + G) + l * Suc q \<le> s (a + G + l)" using Suc by simp
    ultimately show ?case by simp
  qed
  have "s (a + G) + 2*G*Suc q \<le> s (a + G + 2*G)" using grow[of "2*G"] by simp
  moreover have "s (a + G + 2*G) \<le> s (a + 4*G)" by (rule seq_mono[where s = s, OF mono]) simp
  moreover have "s a \<le> s (a + G)" by (rule seq_mono[where s = s, OF mono]) simp
  ultimately show False using block by linarith
qed

lemma band_in_block:
  fixes s :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i. s i \<le> s (Suc i)" and i: "a + G \<le> i" "i < a + 3*G"
  shows "s (i + G) - s (i - G) \<le> s (a + 4*G) - s a"
proof -
  have "s (i + G) \<le> s (a + 4*G)" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  moreover have "s a \<le> s (i - G)" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  ultimately show ?thesis by arith
qed

text \<open>The allowance of a block of \<open>4G\<close> shells is below \<open>2G\<close> allowances of one shell plus \<open>2G\<close>.\<close>

lemma block_allowance:
  fixes x :: nat
  assumes D: "0 < D" and G: "0 < G"
  shows "x * G div D < 2*G*Suc (x div (2*D))"
proof -
  let ?S = "Suc (x div (2*D))"
  have a: "x < (2*D) * ?S" using D by (simp add: dividend_less_times_div)
  have "x*G < ((2*D) * ?S)*G" by (rule mult_less_mono1[OF a G])
  also have "\<dots> = (2*G*?S)*D" by (simp only: mult_ac)
  finally show ?thesis by (subst div_less_iff_less_mult[OF D])
qed

subsection \<open>The search with dyadic deficits\<close>

text \<open>
  In the residual the allowance of a shell at mass \<open>s\<close> is \<open>s \<delta> / (24 L)\<close> with the deficit
  \<open>\<delta> = bits (T div s) - 1\<close>. A block uses the deficit at its end, the smallest in the block,
  and may add \<open>s \<delta> G / (12 L)\<close>. The search stops at the first block that is light or
  whose end is heavy.
\<close>

definition deficit :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "deficit T x = bits (T div x) - 1"

definition dy_shell :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "dy_shell L T s i \<longleftrightarrow> s (Suc i) - s i \<le> s i * deficit T (s i) div (24*L)"

definition dy_block :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "dy_block L T G s k \<longleftrightarrow>
     s (4*G*Suc k) - s (4*G*k) \<le> s (4*G*k) * (deficit T (s (4*G*Suc k)) * G) div (12*L)"

lemma deficit_antimono: "0 < x \<Longrightarrow> x \<le> y \<Longrightarrow> deficit T y \<le> deficit T x"
  unfolding deficit_def by (intro diff_le_mono bits_mono div_le_mono2) simp_all

lemma deficit_ge:
  assumes "0 < x" "x * 2^h \<le> T"
  shows "h \<le> deficit T x"
proof -
  have "2^h \<le> T div x" using assms by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
  then have "(2::nat)^h < 2^bits (T div x)" using less_two_power_bits[of "T div x"] by arith
  then show ?thesis unfolding deficit_def by (simp add: power_strict_increasing_iff)
qed

text \<open>A light block: a light shell in the middle, with a light band.\<close>

lemma dy_block_shell:
  fixes s :: "nat \<Rightarrow> nat"
  assumes G: "0 < G" and L: "0 < L" and pos: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
    and light: "dy_block L T G s k"
  shows "\<exists>i. 4*G*k + G \<le> i \<and> i < 4*G*k + 3*G \<and> dy_shell L T s i
     \<and> s (i + G) - s (i - G) \<le> s i * (deficit T (s i) * G) div (12*L)"
proof -
  let ?a = "4*G*k"
  let ?e = "deficit T (s (?a + 4*G))"
  let ?q = "s ?a * ?e div (24*L)"
  have eq: "4*G*Suc k = ?a + 4*G" by simp
  have blk: "s (?a + 4*G) - s ?a \<le> s ?a * (?e*G) div (12*L)"
    using light unfolding dy_block_def eq .
  have "s ?a * ?e * G div (12*L) < 2*G*Suc (s ?a * ?e div (2*(12*L)))"
    by (rule block_allowance) (use L G in simp_all)
  then have small: "s (?a + 4*G) - s ?a < 2*G*Suc ?q" using blk by (simp add: mult.assoc)
  obtain i where i: "?a + G \<le> i" "i < ?a + 3*G" "s (Suc i) - s i \<le> ?q"
    using middle_shell[where s = s, OF mono small] by blast
  have si: "s ?a \<le> s i" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  have ie: "s i \<le> s (?a + 4*G)" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  have ipos: "0 < s i" using pos seq_mono[where s = s and i = 0 and j = i, OF mono] by simp
  have de: "?e \<le> deficit T (s i)" by (rule deficit_antimono[OF ipos ie])
  have "?q \<le> s i * deficit T (s i) div (24*L)" by (intro div_le_mono mult_le_mono si de)
  then have shell: "dy_shell L T s i" using i(3) unfolding dy_shell_def by simp
  have "s (i + G) - s (i - G) \<le> s (?a + 4*G) - s ?a" by (rule band_in_block[where s = s, OF mono i(1,2)])
  also have "\<dots> \<le> s ?a * (?e*G) div (12*L)" by (rule blk)
  also have "\<dots> \<le> s i * (deficit T (s i) * G) div (12*L)"
    by (intro div_le_mono mult_le_mono si de) simp
  finally show ?thesis using i(1,2) shell by (intro exI[of _ i]) simp
qed

text \<open>
  We prove the phase bound even when a block must also pass the doubling
  cap. A block rejected by that extra test more than doubles the mass.
  On failure of the ordinary test at a deficit of at least \<open>h\<close> bits the block adds more than
  \<open>s h G / (12 L)\<close>. Within \<open>h + 12 L / G\<close> failed blocks the deficit falls from at most
  \<open>2h\<close> bits to at most \<open>h\<close> bits.
\<close>

definition capped_block where
  "capped_block L T G s k \<longleftrightarrow> dy_block L T G s k \<and>
     s (4*G*Suc k) \<le> 2 * s (4*G*k)"

lemma capped_phase:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "1 \<le> L" and G: "0 < G" and h: "1 \<le> h" and mono: "\<And>i. s i \<le> s (Suc i)"
    and start: "1 \<le> s (4*G*j)" and initial: "T \<le> s (4*G*j) * 2^(2*h)"
    and n: "h + 12*L div G \<le> n"
    and fail: "\<And>k. j \<le> k \<Longrightarrow> k < j + n \<Longrightarrow> \<not> capped_block L T G s k"
  shows "T \<le> s (4*G*(j + n)) * 2^h"
proof (rule ccontr)
  assume bad: "\<not> T \<le> s (4*G*(j + n)) * 2^h"
  let ?c = "\<lambda>k. s (4*G*k)"
  let ?D = "12*L"
  let ?m = "Suc (?D div (h*G))"
  have hG: "0 < h*G" using h G by simp
  have den: "?D < ?m*(h*G)" using div_less_iff_less_mult[of "h*G" ?D ?m] hG by simp
  have cmono: "?c a \<le> ?c b" if "a \<le> b" for a b by (rule seq_mono[where s = s, OF mono]) (use that in simp)
  have "(?D div (h*G)) * (h*G) \<le> ?D" by simp
  then have "(h * (?D div (h*G))) * G \<le> ?D" by (simp add: mult_ac)
  then have "h * (?D div (h*G)) \<le> ?D div G" using G by (simp add: less_eq_div_iff_mult_less_eq)
  then have length: "h*?m \<le> n" using n by simp
  have step: "?c (j + i) + (?c (j + i) + ?m - 1) div ?m \<le> ?c (j + Suc i)" if i: "i < h*?m" for i
  proof -
    let ?s = "?c (j + i)"
    let ?e = "?c (Suc (j + i))"
    let ?gain = "?e - ?s"
    have inrange: "i < n" using i length by arith
    have spos: "0 < ?s" using cmono[of j "j + i"] start by simp
    have epos: "0 < ?e" using cmono[of "j + i" "Suc (j + i)"] spos by simp
    have "?e * 2^h \<le> ?c (j + n) * 2^h" by (intro mult_le_mono1 cmono) (use inrange in simp)
    then have "?e * 2^h \<le> T" using bad by linarith
    then have bits: "h \<le> deficit T ?e" by (rule deficit_ge[OF epos])
    have "?s < ?gain * ?m"
    proof (cases "2 * ?s < ?e")
      case True
      have "?gain \<le> ?gain * ?m" by simp
      then show ?thesis using True by linarith
    next
      case False
      have no: "\<not> dy_block L T G s (j+i)"
        using fail[of "j+i"] inrange False by (simp add: capped_block_def)
      have "?s * (h*G) div ?D \<le> ?s * (deficit T ?e * G) div ?D"
        by (intro div_le_mono mult_le_mono2 mult_le_mono1 bits)
      also have "\<dots> < ?gain" using no by (simp add: dy_block_def)
      finally have prod: "?s * (h*G) < ?gain * ?D" using L by (simp add: div_less_iff_less_mult)
      have "?gain * ?D \<le> ?gain * (?m*(h*G))" by (rule mult_le_mono2[OF less_imp_le[OF den]])
      with prod have "?s * (h*G) < ?gain * (?m*(h*G))" by (rule less_le_trans)
      then have "?s * (h*G) < (?gain * ?m) * (h*G)" by (simp only: mult.assoc)
      then show "?s < ?gain * ?m" by (rule mult_less_cancel2[THEN iffD1, THEN conjunct2])
    qed
    then have "?s + ?m - 1 < Suc ?gain * ?m" by simp
    then have "(?s + ?m - 1) div ?m \<le> ?gain" by (simp flip: less_Suc_eq_le add: div_less_iff_less_mult)
    then show ?thesis using cmono[of "j + i" "Suc (j + i)"] by simp
  qed
  have exact: "(h*?m) div ?m = h" by (rule nonzero_mult_div_cancel_right) simp
  have grow: "2^h * ?c j \<le> ?c (j + h*?m)"
    using shell_doubling[where m = "?m" and k = "h*?m" and s = "\<lambda>i. ?c (j + i)", OF _ step]
    by (simp only: exact add_0_right; simp)
  have "?c (j + h*?m) \<le> ?c (j + n)" by (rule cmono) (use length in simp)
  then have "?c j * 2^h \<le> ?c (j + n)" using grow by (simp add: mult.commute)
  then have "(?c j * 2^h) * 2^h \<le> ?c (j + n) * 2^h" by (rule mult_le_mono1)
  moreover have "T \<le> (?c j * 2^h) * 2^h" using initial by (simp only: mult_2 power_add mult.assoc)
  ultimately show False using bad by linarith
qed

subsection \<open>The number of wide blocks\<close>

text \<open>At high deficit a failed block multiplies the ball mass by a power of
  two. Counting each such failure as a single doubling loses a logarithm.
  The tail uses the original dyadic argument, starting at its actual deficit.\<close>

lemma capped_tail:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and mono: "\<And>i. s i \<le> s (Suc i)"
    and pos: "0 < s (4*G*j)" and start: "T \<le> s (4*G*j) * 2^(2^e)"
    and fail: "\<And>k. j \<le> k \<Longrightarrow> k < j + (2^e - 1 + e*(12*L div G)) \<Longrightarrow> \<not> capped_block L T G s k"
  shows "T \<le> 2 * s (4*G*(j + (2^e - 1 + e*(12*L div G))))"
  using pos start fail
proof (induction e arbitrary: j)
  case 0 then show ?case by simp
next
  case (Suc e)
  let ?h = "(2::nat)^e"
  let ?u = "12*L div G"
  let ?j = "j + (?h + ?u)"
  have hp: "0 < ?h" by simp
  have eq: "j + (2^(Suc e) - 1 + Suc e * ?u) = ?j + (?h - 1 + e * ?u)"
    using hp by (simp add: algebra_simps; arith)
  have mid: "T \<le> s (4*G*?j) * 2^?h"
  proof (rule capped_phase[where s=s, OF _ G _ mono _ _ order_refl])
    show "1 \<le> L" using L by simp
    show "1 \<le> ?h" by simp
    show "1 \<le> s (4*G*j)" using Suc.prems(1) by simp
    show "T \<le> s (4*G*j) * 2^(2*?h)" using Suc.prems(2) by simp
    fix k assume bounds: "j \<le> k" "k < ?j"
    show "\<not> capped_block L T G s k" by (rule Suc.prems(3)) (use eq bounds in linarith)+
  qed
  have "s (4*G*j) \<le> s (4*G*?j)" by (intro seq_mono[where s=s, OF mono] mult_le_mono2) simp
  then have p: "0 < s (4*G*?j)" using Suc.prems(1) by simp
  show ?case unfolding eq
  proof (rule Suc.IH[OF p mid])
    fix k assume bounds: "?j \<le> k" "k < ?j + (?h - 1 + e * ?u)"
    show "\<not> capped_block L T G s k" by (rule Suc.prems(3)) (use eq bounds in linarith)+
  qed
qed

lemma band_high_deficit:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and mono: "\<And>i. s i \<le> s (Suc i)"
    and pos: "0 < s 0" and T: "T \<le> 2^L"
    and jump: "2^b * (12*L) \<le> (2^e)*G" and steps: "L \<le> b*q"
    and fail: "\<And>k. k < q \<Longrightarrow> \<not> dy_block L T G s k"
  shows "T \<le> s (4*G*q) * 2^(2^e)"
proof (rule ccontr)
  assume bad: "\<not> T \<le> s (4*G*q) * 2^(2^e)"
  let ?c = "\<lambda>k. s (4*G*k)"
  have cm: "?c i \<le> ?c j" if "i \<le> j" for i j
    by (intro seq_mono[where s=s, OF mono] mult_le_mono2 that)
  have step: "?c k * 2^b \<le> ?c (Suc k)" if k: "k < q" for k
  proof -
    have ep: "0 < ?c (Suc k)" using cm[of 0 "Suc k"] pos by simp
    have last: "?c (Suc k) * 2^(2^e) \<le> ?c q * 2^(2^e)"
      by (intro mult_le_mono1 cm) (use k in simp)
    have d: "2^e \<le> deficit T (?c (Suc k))" by (rule deficit_ge[OF ep]) (use last bad in linarith)
    have "?c k * 2^b * (12*L) \<le> ?c k * (deficit T (?c (Suc k)) * G)"
      using mult_le_mono2[OF order_trans[OF jump mult_le_mono1[OF d]], of "?c k"] by (simp only: mult.assoc)
    also have "\<dots> < (?c (Suc k) - ?c k) * (12*L)"
      using fail[OF k] L by (simp add: dy_block_def not_le div_less_iff_less_mult)
    finally have "?c k * 2^b < ?c (Suc k) - ?c k" using L by simp
    then show ?thesis by arith
  qed
  have grow: "(2::nat)^(b*i) \<le> ?c i" if "i \<le> q" for i
    using that
  proof (induction i)
    case 0 then show ?case using pos by simp
  next
    case (Suc i)
    have "(2::nat)^(b*i) * 2^b \<le> ?c i * 2^b"
      by (intro mult_le_mono1 Suc.IH) (use Suc.prems in simp)
    also have "\<dots> \<le> ?c (Suc i)" by (rule step) (use Suc.prems in simp)
    finally show ?case by (simp add: power_add mult.commute)
  qed
  have "(2::nat)^L \<le> 2^(b*q)" by (rule power_increasing[OF steps]) simp
  then have "T \<le> ?c q" using T grow[of q] by arith
  moreover have "?c q * 1 \<le> ?c q * 2^(2^e)" by (rule mult_le_mono2) simp
  ultimately show False using bad by linarith
qed

definition band_blocks :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "band_blocks L G b e = Suc (L div b) + 2^e + e*(12*L div G)"

theorem band_block_found:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and b: "0 < b" and T: "T \<le> 2^L"
    and pos: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
    and jump: "2^b * (12*L) \<le> (2^e)*G"
  shows "\<exists>k<band_blocks L G b e. dy_block L T G s k \<or> (T+7) div 8 \<le> s (4*G*Suc k)"
proof (rule ccontr)
  let ?q = "Suc (L div b)"
  let ?p = "?q + (2^e - 1 + e*(12*L div G))"
  assume no: "\<not> (\<exists>k<band_blocks L G b e. dy_block L T G s k \<or> (T+7) div 8 \<le> s (4*G*Suc k))"
  have p: "?p < band_blocks L G b e" unfolding band_blocks_def using zero_less_power[of "2::nat" e] by arith
  have steps: "L \<le> b*?q" using dividend_less_times_div[OF b, of L] by simp
  have mid: "T \<le> s (4*G*?q) * 2^(2^e)"
    by (rule band_high_deficit[OF L G mono pos T jump steps]) (use no p in auto)
  have "s 0 \<le> s (4*G*?q)" by (rule seq_mono[where s=s, OF mono]) simp
  then have positive: "0 < s (4*G*?q)" using pos by simp
  have "T \<le> 2*s (4*G*?p)" by (rule capped_tail[OF L G mono positive mid]) (use no p in \<open>auto simp: capped_block_def\<close>)
  moreover have "s (4*G*?p) \<le> s (4*G*Suc ?p)" by (rule seq_mono[where s=s, OF mono]) simp
  moreover have "\<not> (T+7) div 8 \<le> s (4*G*Suc ?p)" using no p by blast
  ultimately show False by presburger
qed

subsection \<open>Deterministic selection\<close>

datatype band_choice = Heavy_Block nat | Light_Cut nat nat

definition band_cut_test where
  "band_cut_test L T G s i \<longleftrightarrow> dy_shell L T s i \<and>
    s (i+G) - s (i-G) \<le> s i * (deficit T (s i) * G) div (12*L)"

definition choose_band where
  "choose_band L T G s n = Option.bind
     (List.find (\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k) [0..<n])
     (\<lambda>k. if (T+7) div 8 \<le> s (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k)
         (List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G]))"

theorem choose_band_total:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and b: "0 < b" and T: "T \<le> 2^L"
    and pos: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
    and jump: "2^b * (12*L) \<le> (2^e)*G"
  defines "n \<equiv> band_blocks L G b e"
  shows "\<exists>z. choose_band L T G s n = Some z \<and> (case z of
      Heavy_Block k \<Rightarrow> k<n \<and> (T+7) div 8 \<le> s (4*G*Suc k)
    | Light_Cut k i \<Rightarrow> k<n \<and> s (4*G*Suc k) < (T+7) div 8 \<and>
        4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L T G s i)"
proof -
  let ?heavy = "\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k)"
  let ?test = "\<lambda>k. ?heavy k \<or> dy_block L T G s k"
  have "\<exists>k<n. ?test k" unfolding n_def
    using band_block_found[OF L G b T pos mono jump] by blast
  then obtain k where found: "List.find ?test [0..<n] = Some k"
    by (cases "List.find ?test [0..<n]") (auto simp: find_None_iff)
  have ok: "k<n" "?test k" using found by (auto dest: find_Some_iff[THEN iffD1])
  show ?thesis
  proof (cases "?heavy k")
    case True
    then show ?thesis using found ok(1) by (simp add: choose_band_def)
  next
    case False
    then have light: "dy_block L T G s k" using ok by simp
    let ?xs = "[4*G*k+G..<4*G*k+3*G]"
    have "\<exists>i\<in>set ?xs. band_cut_test L T G s i"
      using dy_block_shell[OF G L pos mono light] unfolding band_cut_test_def by auto
    then obtain i where cut: "List.find (band_cut_test L T G s) ?xs = Some i"
      by (cases "List.find (band_cut_test L T G s) ?xs") (auto simp: find_None_iff)
    have "i \<in> set ?xs" "band_cut_test L T G s i"
      using cut by (auto dest: find_Some_iff[THEN iffD1])
    then show ?thesis using found ok(1) cut False by (simp add: choose_band_def)
  qed
qed

subsection \<open>Choosing the block size\<close>

lemma band_count_price:
  fixes L G b e :: nat
  assumes "b \<le> L" "b * 2^e \<le> L" "b * e \<le> 7*G"
  shows "b * band_blocks L G b e \<le> 87*L"
proof -
  let ?u = "12*L div G"
  have "b*e*?u \<le> 7*G*?u" by (rule mult_le_mono1[OF assms(3)])
  also have "\<dots> \<le> 7*(12*L)"
  proof -
    have "G*?u \<le> 12*L" by simp
    then show ?thesis by (simp only: mult.assoc; rule mult_le_mono2)
  qed
  finally have tail: "b*e*?u \<le> 84*L" by simp
  have head: "b*(L div b) \<le> L" by simp
  show ?thesis unfolding band_blocks_def using assms(1,2) tail head
    by (simp only: distrib_left mult_Suc_right mult.assoc[symmetric]; linarith)
qed

lemma band_parameter_bounds:
  fixes b :: nat
  assumes x_def: "x = (2::nat)^b" and L_def: "L = x^8" and G_def: "G = 16*x^2" and e_def: "e = 7*b"
  shows "2^b * (12*L) \<le> 2^e * G"
    "b * band_blocks L G b e \<le> 87*L"
    "G^2 \<le> 256*L" "b*G*x^4 \<le> 16*L"
proof -
  have bx: "b \<le> x" unfolding x_def by (rule less_imp_le[OF less_exp])
  have xp: "1 \<le> x" by (simp add: x_def)
  have seven: "(2::nat)^e = x^7"
    unfolding e_def x_def by (simp add: power_mult mult.commute)
  have inc: "x^i \<le> x^j" if "i \<le> j" for i j
    by (rule power_increasing[OF that xp])
  have prod: "x*x^7 = L" unfolding L_def by (simp add: power_eq_if)
  have small: "x \<le> L" using inc[of 1 8] by (simp add: L_def)
  show "2^b * (12*L) \<le> 2^e * G" unfolding seven G_def L_def x_def[symmetric]
    by (simp add: power_eq_if algebra_simps)
  show "b * band_blocks L G b e \<le> 87*L"
  proof (rule band_count_price)
    show "b \<le> L" by (rule order_trans[OF bx small])
    show "b*2^e \<le> L" unfolding seven prod[symmetric] by (rule mult_le_mono1[OF bx])
    have "b*b \<le> x*x" by (rule mult_le_mono[OF bx bx])
    then show "b*e \<le> 7*G" by (simp add: e_def G_def power2_eq_square algebra_simps)
  qed
  show "G^2 \<le> 256*L" using inc[of 4 8] unfolding G_def L_def by (simp add: power_mult_distrib power_mult[symmetric])
  have "b*G*x^4 \<le> x*G*x^4" by (intro mult_le_mono1 bx)
  also have "\<dots> = 16*x^7" unfolding G_def by (simp add: power_eq_if algebra_simps)
  also have "\<dots> \<le> 16*L" unfolding L_def by (rule mult_le_mono2[OF inc]) simp
  finally show "b*G*x^4 \<le> 16*L" .
qed

end
