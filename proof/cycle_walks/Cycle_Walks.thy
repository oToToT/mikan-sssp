section \<open>A negative simple cycle from a failed test on reduced costs\<close>
theory Cycle_Walks
  imports "Mikan_Public_Words.Public_Words"
begin
hide_const (open) Correctness.cost

abbreviation "vwalk \<equiv> Correctness.walk"
abbreviation "vweight \<equiv> Correctness.cost"
abbreviation "hops xs \<equiv> int (length xs - 1)"

definition closed_walk where
  "closed_walk E xs \<longleftrightarrow> vwalk E xs \<and> 2 \<le> length xs \<and> hd xs = last xs"

definition simple_loop where
  "simple_loop E xs \<longleftrightarrow> closed_walk E xs \<and> distinct (tl xs)"

lemma simple_loop_size:
  assumes c: "simple_loop E xs" and endp: "E \<subseteq> V \<times> V" and f: "finite V"
  shows "0 < hops xs" "hops xs \<le> int (card V)"
proof -
  have w: "vwalk E xs" "2 \<le> length xs" "distinct (tl xs)"
    using c by (auto simp: simple_loop_def closed_walk_def)
  show "0 < hops xs" using w by simp
  have sub: "set (tl xs) \<subseteq> V" using walk_set_E[OF w(1,2) endp] by (cases xs) auto
  have "length (tl xs) \<le> card V" using card_mono[OF f sub] distinct_card[OF w(3)] by simp
  then show "hops xs \<le> int (card V)" by simp
qed

lemma simple_lower:
  fixes a :: int
  assumes low: "\<And>cs. simple_loop E cs \<Longrightarrow> a * hops cs \<le> vweight c cs"
    and closed: "closed_walk E xs"
  shows "a * hops xs \<le> vweight c xs"
  using closed
proof (induction xs rule: length_induct)
  case (1 xs)
  show ?case
  proof (cases "distinct (tl xs)")
    case True show ?thesis by (rule low) (use 1(2) True in \<open>simp add: simple_loop_def\<close>)
  next
    case False
    obtain x ys where X: "xs = x # ys" using 1(2) by (cases xs) (auto simp: closed_walk_def)
    have "\<not>distinct ys" using False X by simp
    then obtain l y m r where Y: "ys = l @ [y] @ m @ [y] @ r"
      using not_distinct_decomp by blast
    let ?u = "x#l" and ?v = "y#m"
    let ?A = "?v @ [y]" and ?B = "?u @ y#r"
    have eq: "xs = ?u @ y # (m @ y#r)" using X Y by simp
    have w1: "vwalk E (?u@[y])" "vwalk E (?v @ y#r)"
      using 1(2) walk_append[of E ?u y "m@y#r"] unfolding closed_walk_def eq by auto
    have w2: "vwalk E ?A" "vwalk E (y#r)"
      using w1(2) walk_append[of E ?v y r] by auto
    have w: "vwalk E ?B" using w1(1) w2(2) walk_append[of E ?u y r] by blast
    have small: "length ?A < length xs" "length ?B < length xs" by (simp_all add: eq)
    have ca: "closed_walk E ?A" using w2(1) by (simp add: closed_walk_def)
    have cb: "closed_walk E ?B" using 1(2) w unfolding closed_walk_def eq by simp
    have cost: "vweight c xs = vweight c ?B + vweight c ?A"
      using cost_append[of c ?u y "m@y#r"] cost_append[of c ?v y r] cost_append[of c ?u y r]
      unfolding eq by simp
    have len: "hops xs = hops ?A + hops ?B" by (simp add: eq)
    show ?thesis using 1(1)[rule_format, OF small(1) ca] 1(1)[rule_format, OF small(2) cb]
      unfolding cost len distrib_left by linarith
  qed
qed

lemma simple_short:
  assumes bad: "closed_walk E xs" "vweight c xs < a * hops xs"
  obtains ys where "simple_loop E ys" "vweight c ys < a * hops ys"
  by (metis bad simple_lower not_le)

lemma shifted_cycle:
  assumes closed: "closed_walk E xs"
  shows "vweight (\<lambda>u v. q u v + h + p u - p v) xs = vweight q xs + h*hops xs"
proof -
  have w: "xs \<noteq> []" "hd xs = last xs" using closed by (auto simp: closed_walk_def)
  have e: "(\<lambda>u v. q u v + h + p u - p v) = (\<lambda>u v. (q u v + h) + (p u - p v))"
    by (simp add: fun_eq_iff)
  show ?thesis by (simp only: e cost_add cost_const cost_telescope[OF w(1)] w(2) diff_self add_0_right)
qed

lemma clipped_short_loop:
  assumes fin: "finite V" and ends: "E \<subseteq> V \<times> V"
    and low: "\<And>u v. (u,v) \<in> E \<Longrightarrow> -2 \<le> c u v"
    and c: "\<And>u v. c u v = min (4 * int (card V) + 4) (q u v + h - 2 + p u - p v)"
    and failed: "\<not>restricted E c"
  obtains xs where "simple_loop E xs" "vweight q xs + h*hops xs < 3*hops xs"
proof -
  obtain ys where bad: "closed_walk E ys" "vweight c ys < 1*hops ys"
    using failed by (auto simp: closed_walk_def restricted_def)
  obtain xs where x: "simple_loop E xs" "vweight c xs < 1*hops xs"
    by (rule simple_short[OF bad])
  note size = simple_loop_size[OF x(1) ends fin]
  have walk: "closed_walk E xs" using x(1) by (simp only: simple_loop_def; blast)
  have edges: "set (edges_of xs) \<subseteq> E" using walk by (simp add: closed_walk_def Correctness.walk_def)
  have val: "c u v = q u v + (h-2) + p u - p v" if e: "(u,v)\<in>set (edges_of xs)" for u v
  proof -
    have "c u v < 4 * int (card V) + 4"
    proof (rule ccontr)
      assume "\<not>c u v < 4 * int (card V) + 4"
      then have "4 * int (card V) + 4 \<le> c u v" by simp
      then have "4 * int (card V) + 4 + (-2) * int (length xs - 2) \<le> vweight c xs"
        by (rule cost_one_big[OF e]) (use low edges in blast)
      then show False using x(2) size by linarith
    qed
    then show ?thesis unfolding c by (simp add: min_def split: if_splits)
  qed
  have z: "vweight c xs = vweight q xs + (h-2)*hops xs"
    by (rule trans[OF cost_cong shifted_cycle[OF walk]], rule val)
  have less: "vweight q xs + h*hops xs < 3*hops xs"
    using x(2) z unfolding left_diff_distrib by linarith
  show thesis by (rule that[OF x(1) less])
qed

end
