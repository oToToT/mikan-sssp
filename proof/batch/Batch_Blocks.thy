section \<open>Paying for the end of the accepted block\<close>
theory Batch_Blocks
  imports "Mikan_Band.Band_Bill"
begin

text \<open>Charge a completed search to the core even if the accepted
  block ends well beyond the cut. The extra test can cause rejection
  only when the mass has already more than doubled. We use the dyadic
  phases from the start, including at high deficit.\<close>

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
    using shells.doubling[where m = "?m" and k = "h*?m" and s = "\<lambda>i. ?c (j + i)", OF _ step]
    by (simp only: exact add_0_right; simp)
  have "?c (j + h*?m) \<le> ?c (j + n)" by (rule cmono) (use length in simp)
  then have "?c j * 2^h \<le> ?c (j + n)" using grow by (simp add: mult.commute)
  then have "(?c j * 2^h) * 2^h \<le> ?c (j + n) * 2^h" by (rule mult_le_mono1)
  moreover have "T \<le> (?c j * 2^h) * 2^h" using initial by (simp only: mult_2 power_add mult.assoc)
  ultimately show False using bad by linarith
qed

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

definition capped_count :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "capped_count L G e = 2^e + e * (12*L div G)"

definition capped_pick where
  "capped_pick L T G s heavy n = Option.bind
    (List.find (\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block L T G s k) [0..<n])
    (\<lambda>k. if heavy (s (4*G*Suc k)) then Some (Heavy_Block k)
      else map_option (Light_Cut k)
        (List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G]))"

theorem capped_pick_total:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and pos: "0 < s 0"
    and mono: "\<And>i. s i \<le> s (Suc i)" and start: "T \<le> s 0 * 2^(2^e)"
    and room: "capped_count L G e \<le> n" and cap: "\<And>z. T \<le> 2*z \<Longrightarrow> heavy z"
  shows "\<exists>z. capped_pick L T G s heavy n = Some z \<and> (case z of
      Heavy_Block k \<Rightarrow> k<n \<and> heavy (s (4*G*Suc k))
    | Light_Cut k i \<Rightarrow> k<n \<and> \<not> heavy (s (4*G*Suc k)) \<and>
        4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L T G s i \<and>
        s (4*G*Suc k) \<le> 2 * s i)"
proof -
  let ?test = "\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block L T G s k"
  let ?q = "2^e - 1 + e * (12*L div G)"
  have q: "?q < n" using room zero_less_power[of "2::nat" e] unfolding capped_count_def by arith
  have "\<exists>k<n. ?test k"
  proof (rule ccontr)
    assume bad: "\<not> (\<exists>k<n. ?test k)"
    have "T \<le> 2 * s (4*G*(0+?q))"
      by (rule capped_tail[where s=s and j=0 and e=e, OF L G mono])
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
    then show ?thesis using found ok(1) by (simp add: capped_pick_def)
  next
    case False
    then have light: "dy_block L T G s k" "s (4*G*Suc k) \<le> 2 * s (4*G*k)"
      using ok unfolding capped_block_def by auto
    let ?xs = "[4*G*k+G..<4*G*k+3*G]"
    have "\<exists>i\<in>set ?xs. band_cut_test L T G s i"
      using dy_block_shell[OF G L pos mono light(1)] unfolding band_cut_test_def by auto
    then obtain i where cut: "List.find (band_cut_test L T G s) ?xs = Some i"
      by (cases "List.find (band_cut_test L T G s) ?xs") (auto simp: find_None_iff)
    have i: "i \<in> set ?xs" "band_cut_test L T G s i"
      using cut by (auto dest: find_Some_iff[THEN iffD1])
    have "s (4*G*k) \<le> s i" by (rule seq_mono[where s=s, OF mono]) (use i in simp)
    then have "s (4*G*Suc k) \<le> 2 * s i" using light(2) by arith
    then show ?thesis using found ok(1) cut False i by (simp add: capped_pick_def)
  qed
qed

end
