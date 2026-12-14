section \<open>A shell with two light bands\<close>
theory Nested_Block
  imports Batch_Blocks
begin

text \<open>Only the block test changes its denominator. For the wide grid the
  middle half of a block is a disjoint union of blocks of the smaller
  width. One of them meets the old block allowance, with the starting
  mass and the ending deficit of the full block. The argument applies
  before any rounding of the allowances.\<close>

lemma nested_middle:
  fixes s :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i. s i \<le> s (Suc i)" and pos: "0 < g" "0 < L" "0 < q"
    and ratio: "G = 2*g*q"
    and light: "s (a+4*G) - s a \<le> A * G div (24*L)"
  shows "\<exists>i. a+G \<le> i \<and> i < a+3*G \<and> s (Suc i) - s i \<le> A div (24*L)
    \<and> s (i+g) - s (i-g) \<le> A * g div (12*L)"
proof -
  let ?j = "\<lambda>k. a + G + 4*g*k"
  let ?f = "\<lambda>k. s (?j k)"
  have up: "s x \<le> s y" if "x \<le> y" for x y by (rule seq_mono[where s=s, OF mono that])
  have step: "?f k \<le> ?f (Suc k)" for k by (intro up) simp
  have width: "4*g*q = 2*G" using ratio by simp
  have sum: "?f q - ?f 0 \<le> A * G div (24*L)"
  proof -
    have "?f q \<le> s (a+4*G)" "s a \<le> ?f 0" by (intro up; simp add: width)+
    then show ?thesis using light by arith
  qed
  have strict: "A * G div (24*L) < q * Suc (A * g div (12*L))"
  proof -
    have less: "A*g < 12*L * Suc (A*g div (12*L))"
      by (rule lt_mult_suc_div) (use pos in simp)
    have "A*G = A*g * (2*q)" by (simp add: ratio mult_ac)
    also have "\<dots> < (12*L * Suc (A*g div (12*L))) * (2*q)"
      by (rule mult_less_mono1[OF less]) (use pos in simp)
    also have "\<dots> = q * Suc (A*g div (12*L)) * (24*L)" by (simp add: algebra_simps)
    finally show ?thesis by (subst div_less_iff_less_mult) (use pos in simp_all)
  qed
  obtain k where k: "k < q" "?f (Suc k) - ?f k \<le> A * g div (12*L)"
    using small_step[where f="?f", OF step le_less_trans[OF sum strict]] by blast
  have last: "4*g*Suc k \<le> 2*G" unfolding width[symmetric]
    by (rule mult_le_mono2) (use k in simp)
  have step_eq: "?j (Suc k) = ?j k + 4*g" by simp
  have block: "s (?j k + 4*g) - s (?j k) \<le> A * g div (12*L)"
    using k(2) unfolding step_eq .
  have "A * g div (12*L) < 2*g*Suc (A div (2*(12*L)))"
    by (rule block_allowance) (use pos in simp_all)
  then have few: "s (?j k + 4*g) - s (?j k) < 2*g*Suc (A div (24*L))"
    using block by simp
  obtain i where i: "?j k+g \<le> i" "i < ?j k+3*g" "s (Suc i)-s i \<le> A div (24*L)"
    using middle_shell[where s=s, OF mono few] by blast
  have peel: "s (i+g) - s (i-g) \<le> A * g div (12*L)"
    by (rule order_trans[OF band_in_block[where s=s, OF mono i(1,2)] block])
  have len: "4*g*k+4*g \<le> 2*G" using last by simp
  have bounds: "a+G \<le> i" "i < a+3*G" using len i(1,2) by linarith+
  show ?thesis by (intro exI[of _ i] conjI bounds i(3) peel)
qed

lemma nested_block_shell:
  fixes s :: "nat \<Rightarrow> nat"
  assumes pos: "0 < g" "0 < L" "0 < q" and ratio: "G = 2*g*q"
    and start: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
    and light: "dy_block (2*L) T G s k"
  shows "\<exists>i. 4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L T g s i"
    and "\<And>i. 4*G*k+G \<le> i \<Longrightarrow> i < 4*G*k+3*G \<Longrightarrow> band_cut_test L T g s i
      \<Longrightarrow> band_cut_test L T G s i"
proof -
  let ?a = "4*G*k"
  let ?A = "s ?a * deficit T (s (?a+4*G))"
  have end_eq: "4*G*Suc k = ?a+4*G" by simp
  have gain: "s (?a+4*G) - s ?a \<le> ?A * G div (24*L)"
    using light unfolding dy_block_def end_eq by (simp add: mult.assoc)
  have up: "s x \<le> s y" if "x \<le> y" for x y by (rule seq_mono[where s=s, OF mono that])
  have allow: "?A \<le> s i * deficit T (s i)" if "?a+G \<le> i" "i < ?a+3*G" for i
    by (intro mult_le_mono deficit_antimono less_le_trans[OF start] up) (use that in arith)+
  show "\<exists>i. ?a+G \<le> i \<and> i < ?a+3*G \<and> band_cut_test L T g s i"
  proof -
    obtain i where i: "?a+G \<le> i" "i < ?a+3*G" "s (Suc i) - s i \<le> ?A div (24*L)"
      "s (i+g) - s (i-g) \<le> ?A * g div (12*L)"
      using nested_middle[where s=s, OF mono pos ratio gain] by blast
    have le: "?A \<le> s i * deficit T (s i)" by (rule allow[OF i(1,2)])
    show ?thesis unfolding band_cut_test_def dy_shell_def mult.assoc[symmetric]
      by (intro exI[of _ i] conjI i(1,2) order_trans[OF i(3)] order_trans[OF i(4)]
          div_le_mono mult_le_mono1 le)
  qed
  fix i assume i: "?a+G \<le> i" "i < ?a+3*G" "band_cut_test L T g s i"
  have "s (i+G) - s (i-G) \<le> ?A * G div (24*L)"
    by (rule order_trans[OF band_in_block[where s=s, OF mono i(1,2)] gain])
  also have "\<dots> \<le> ?A * G div (12*L)" by (rule div_le_mono2) (use pos in simp_all)
  also have "\<dots> \<le> s i * deficit T (s i) * G div (12*L)"
    by (intro div_le_mono mult_le_mono1 allow[OF i(1,2)])
  finally show "band_cut_test L T G s i" using i(3) by (simp add: band_cut_test_def mult.assoc)
qed

definition nested_pick where
  "nested_pick L T G g s heavy n = Option.bind
    (List.find (\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block (2*L) T G s k) [0..<n])
    (\<lambda>k. if heavy (s (4*G*Suc k)) then Some (Heavy_Block k)
      else map_option (Light_Cut k)
        (List.find (band_cut_test L T g s) [4*G*k+G..<4*G*k+3*G]))"

theorem nested_pick_total:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and g: "0 < g" "0 < r" and ratio: "G = 2*g*r" and pos: "0 < s 0"
    and mono: "\<And>i. s i \<le> s (Suc i)" and start: "T \<le> s 0 * 2^(2^e)"
    and room: "capped_count (2*L) G e \<le> n" and cap: "\<And>z. T \<le> 2*z \<Longrightarrow> heavy z"
  shows "\<exists>z. nested_pick L T G g s heavy n = Some z \<and> (case z of
      Heavy_Block k \<Rightarrow> k<n \<and> heavy (s (4*G*Suc k))
    | Light_Cut k i \<Rightarrow> k<n \<and> \<not> heavy (s (4*G*Suc k)) \<and>
        4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L T g s i \<and>
        band_cut_test L T G s i \<and> s (4*G*Suc k) \<le> 2 * s i)"
proof -
  have G: "0 < G" and D: "0 < 2*L" using ratio g L by simp_all
  let ?test = "\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block (2*L) T G s k"
  let ?q = "2^e - 1 + e * (12*(2*L) div G)"
  have q: "?q < n" using room zero_less_power[of "2::nat" e] unfolding capped_count_def by arith
  have "\<exists>k<n. ?test k"
  proof (rule ccontr)
    assume bad: "\<not> (\<exists>k<n. ?test k)"
    have "T \<le> 2 * s (4*G*(0+?q))"
      by (rule capped_tail[where s=s and j=0 and e=e, OF D G mono])
        (use pos start q bad in auto)
    moreover have "s (4*G*?q) \<le> s (4*G*Suc ?q)"
      by (rule seq_mono[where s=s, OF mono]) simp
    ultimately have "heavy (s (4*G*Suc ?q))" by (intro cap) (simp; linarith)
    then show False using bad q by blast
  qed
  then obtain k where found: "List.find ?test [0..<n] = Some k"
    by (cases "List.find ?test [0..<n]") (auto simp: find_None_iff)
  have ok: "k<n" "?test k" using found by (auto dest: find_Some_iff[THEN iffD1])
  show ?thesis
  proof (cases "heavy (s (4*G*Suc k))")
    case True
    then show ?thesis using found ok(1) by (simp add: nested_pick_def)
  next
    case False
    then have light: "dy_block (2*L) T G s k" "s (4*G*Suc k) \<le> 2 * s (4*G*k)"
      using ok unfolding capped_block_def by auto
    let ?xs = "[4*G*k+G..<4*G*k+3*G]"
    have "\<exists>i\<in>set ?xs. band_cut_test L T g s i"
      using nested_block_shell(1)[OF g(1) L g(2) ratio pos mono light(1)] by auto
    then obtain i where cut: "List.find (band_cut_test L T g s) ?xs = Some i"
      by (cases "List.find (band_cut_test L T g s) ?xs") (auto simp: find_None_iff)
    have i: "i \<in> set ?xs" "band_cut_test L T g s i"
      using cut by (auto dest: find_Some_iff[THEN iffD1])
    have wide: "band_cut_test L T G s i"
      by (rule nested_block_shell(2)[OF g(1) L g(2) ratio pos mono light(1)]) (use i in auto)
    have "s (4*G*k) \<le> s i" by (rule seq_mono[where s=s, OF mono]) (use i in simp)
    then have "s (4*G*Suc k) \<le> 2 * s i" using light(2) by arith
    then show ?thesis using found ok(1) cut False i wide by (simp add: nested_pick_def)
  qed
qed

end
