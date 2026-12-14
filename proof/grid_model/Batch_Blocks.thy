section \<open>Paying for the end of the accepted block\<close>
theory Batch_Blocks
  imports "Mikan_Band.Band_Bill"
begin

text \<open>Charge a completed search to the core even if the accepted
  block ends well beyond the cut. The extra test can cause rejection
  only when the mass has already more than doubled. We use the dyadic
  phases from the start, including at high deficit.\<close>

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
