section \<open>Closing the trace after each kind of failure\<close>
theory Witness_Cases
  imports Witness_Trace "Mikan_Scaling_Model.Word_Scaling"
begin

text \<open>A simple cycle repeats only its first vertex, at the end.\<close>

definition simple_cycle :: "('v \<times> 'v) set \<Rightarrow> 'v list \<Rightarrow> bool" where
  "simple_cycle E C \<longleftrightarrow> Correctness.walk E C \<and> 2 \<le> length C \<and> hd C = last C \<and> distinct (tl C)"

text \<open>The trace from \<open>v\<^sub>0\<close> \<^emph>\<open>closes\<close> when its labels are supported and at
  most zero, and a path it returns has a walk back, anywhere in the graph,
  whose positive length is less than the number of vertices on the path.
  Either way some simple cycle then costs less than its number of edges.\<close>

definition closes :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> 'v \<Rightarrow> bool" where
  "closes E c P l v0 \<longleftrightarrow> supported E c P l \<and> (\<forall>v\<in>P. l v \<le> 0) \<and> v0 \<in> P \<and> l v0 < 0 \<and>
     (\<forall>p. trace E c P l v0 = Trace_Path p \<longrightarrow>
        (\<exists>R. Correctness.walk E R \<and> hd R = last p \<and> last R = hd p \<and> posc c R < length p))"

theorem closes_cycle:
  assumes fin: "finite P" and cl: "closes E c P l v0"
  shows "\<exists>C. simple_cycle E C \<and> cost c C < int (length C - 1)"
proof -
  have sup: "supported E c P l" and nonpos: "\<forall>v\<in>P. l v \<le> 0" and v0: "v0 \<in> P" "l v0 < 0"
    using cl by (simp_all add: closes_def)
  note tc = trace_correct[OF fin sup nonpos v0]
  show ?thesis
  proof (cases "trace E c P l v0")
    case (Trace_Cycle C)
    then have "Correctness.walk E C" "2 \<le> length C" "hd C = last C" "distinct (tl C)" "cost c C \<le> 0"
      using tc by auto
    then show ?thesis unfolding simple_cycle_def by (intro exI[of _ C]) auto
  next
    case (Trace_Path p)
    then have p: "Correctness.walk E p" "cost c p < 0" using tc v0(2) by auto
    obtain R where "Correctness.walk E R" "hd R = last p" "last R = hd p" "posc c R < length p"
      using cl Trace_Path unfolding closes_def by blast
    from close_path[OF p this] show ?thesis unfolding simple_cycle_def by blast
  qed
qed

subsection \<open>A path in the domain\<close>

lemma path_length:
  assumes "finite P" "distinct p" "set p \<subseteq> P"
  shows "length p \<le> card P"
  using distinct_card[OF assms(2)] card_mono[OF assms(1,3)] by simp

lemma path_floor:
  assumes lower: "\<forall>(u, v)\<in>E. -2 \<le> c u v" and p: "Correctness.walk E p"
  shows "-2 * int (length p - 1) \<le> cost c p"
  by (rule cost_lower) (use p lower in \<open>auto simp: Correctness.walk_def\<close>)

lemma trace_path:
  assumes "finite P" "supported E c P l" "\<forall>v\<in>P. l v \<le> 0" "v0 \<in> P" "l v0 < 0"
    and "trace E c P l v0 = Trace_Path p"
  shows "Correctness.walk E p" "distinct p" "set p \<subseteq> P" "l (hd p) = 0" "last p = v0" "cost c p \<le> l v0"
    "length p \<le> card P"
proof -
  note tc = trace_correct[OF assms(1-5)]
  show w: "Correctness.walk E p" "distinct p" "set p \<subseteq> P" "l (hd p) = 0" "last p = v0" "cost c p \<le> l v0"
    using tc assms(6) by auto
  show "length p \<le> card P" by (rule path_length[OF assms(1) w(2,3)])
qed

text \<open>A path has a start other than its end once its cost is negative.\<close>

lemma path_ends:
  assumes "Correctness.walk E p" "cost c p < 0"
  shows "2 \<le> length p"
proof (rule ccontr)
  assume "\<not> 2 \<le> length p"
  then obtain z where "p = [z]" using assms(1) by (cases p rule: list.exhaust; cases "tl p") auto
  then show False using assms(2) by simp
qed

subsection \<open>A label below the floor\<close>

text \<open>A simple path costs at least \<open>-2\<close> per edge, so it cannot explain a
  label below \<open>-2|U|\<close>: the trace is a cycle.\<close>

lemma floor_closes:
  assumes fin: "finite P" and sup: "supported E c P l" and nonpos: "\<forall>v\<in>P. l v \<le> 0" and v0: "v0 \<in> P"
    and lower: "\<forall>(u, v)\<in>E. -2 \<le> c u v" and below: "l v0 < -2 * int (card P)"
  shows "closes E c P l v0"
proof -
  have neg: "l v0 < 0" using below by simp
  have "trace E c P l v0 \<noteq> Trace_Path p" for p
  proof
    assume tp: "trace E c P l v0 = Trace_Path p"
    note tr = trace_path[OF fin sup nonpos v0 neg tp]
    have "-2 * int (length p - 1) \<le> cost c p" by (rule path_floor[OF lower tr(1)])
    moreover have "1 \<le> length p" using tr(1) by (cases p) auto
    ultimately show False using tr(6,7) below by linarith
  qed
  then show ?thesis using sup nonpos v0 neg unfolding closes_def by blast
qed

subsection \<open>A decrease in the last of \<open>|U|\<close> passes\<close>

text \<open>Before the last pass every walk with at most \<open>|U|\<close> vertices is
  accounted for, simple paths included.\<close>

lemma pass_closes:
  assumes fin: "finite P" and sup: "supported E c P l" and nonpos: "\<forall>v\<in>P. l v \<le> 0" and v0: "v0 \<in> P"
    and dec: "l v0 < lb"
    and before: "\<And>W. Correctness.walk E W \<Longrightarrow> set W \<subseteq> P \<Longrightarrow> length W \<le> card P \<Longrightarrow> last W = v0
      \<Longrightarrow> lb \<le> cost c W"
  shows "closes E c P l v0"
proof -
  have "1 \<le> card P" using fin v0 by (simp add: Suc_le_eq card_gt_0_iff) blast
  then have "lb \<le> 0" using before[of "[v0]"] v0 by simp
  then have neg: "l v0 < 0" using dec by simp
  have "trace E c P l v0 \<noteq> Trace_Path p" for p
  proof
    assume tp: "trace E c P l v0 = Trace_Path p"
    note tr = trace_path[OF fin sup nonpos v0 neg tp]
    have "lb \<le> cost c p" by (rule before[OF tr(1,3,7,5)])
    then show False using tr(6) dec by simp
  qed
  then show ?thesis using sup nonpos v0 neg unfolding closes_def by blast
qed

subsection \<open>A decrease in the second pass, with \<open>\<Delta> < 2\<close>\<close>

text \<open>Every walk with at most one edge is accounted for before the second
  pass, so the path has at least two edges. The call invariant then gives a
  walk back of positive length at most one.\<close>

lemma second_pass_closes:
  assumes fin: "finite P" and sup: "supported E c P l" and nonpos: "\<forall>v\<in>P. l v \<le> 0" and v0: "v0 \<in> P"
    and dec: "l v0 < lb"
    and before: "\<And>W. Correctness.walk E W \<Longrightarrow> set W \<subseteq> P \<Longrightarrow> length W \<le> 2 \<Longrightarrow> last W = v0
      \<Longrightarrow> lb \<le> cost c W"
    and inv: "call_inv E c X d" and X: "P \<subseteq> X" "finite X" and d: "d < 2"
  shows "closes E c P l v0"
proof -
  have "lb \<le> 0" using before[of "[v0]"] v0 by simp
  then have neg: "l v0 < 0" using dec by simp
  have "\<exists>R. Correctness.walk E R \<and> hd R = last p \<and> last R = hd p \<and> posc c R < length p"
    if tp: "trace E c P l v0 = Trace_Path p" for p
  proof -
    note tr = trace_path[OF fin sup nonpos v0 neg tp]
    have three: "3 \<le> length p"
    proof (rule ccontr)
      assume "\<not> 3 \<le> length p"
      then have "lb \<le> cost c p" using before[OF tr(1,3) _ tr(5)] by simp
      then show False using tr(6) dec by simp
    qed
    have "card X \<ge> 3" using tr(7) three card_mono[OF X(2,1)] by simp
    then have "wd_le E c X d" using inv d unfolding call_inv_def by auto
    moreover have "p \<noteq> []" using three by auto
    then have "hd p \<in> X" "last p \<in> X" using hd_in_set last_in_set tr(3) X(1) by blast+
    ultimately obtain R where "Correctness.walk E R" "hd R = last p" "last R = hd p" "posc c R \<le> d"
      unfolding wd_le_def by blast
    then show ?thesis using d three by (intro exI[of _ R]) auto
  qed
  then show ?thesis using sup nonpos v0 neg unfolding closes_def by blast
qed

subsection \<open>A merge out of rounds\<close>

text \<open>The closure before the last sweep accounts for every walk with at
  most \<open>K\<close> segments. The path beats that closure, so it needs more segments
  than \<open>K\<close>. Then \<open>K\<close> is not \<open>|U|\<close>, and the crossing argument gives
  \<open>2\<Delta> \<le> B t \<le> c\<^sup>+(\<pi>) < 2|\<pi>|\<close>: the call invariant gives a walk back of
  positive length at most \<open>\<Delta> < |\<pi>|\<close>.\<close>

lemma merge_cap_closes:
  assumes fin: "finite P" and sup: "supported E c P l" and nonpos: "\<forall>v\<in>P. l v \<le> 0" and v0: "v0 \<in> P"
    and lower: "\<forall>(u, v)\<in>E. -2 \<le> c u v"
    and run: "rounds E c P cs K L M" and K: "K = min B (card P)" "1 \<le> K"
    and dec: "l v0 < M (K - 1) v0"
    and cov: "covers P cs" and bc: "breaks_cost E c P cs t" and cap: "2 * d \<le> B * t"
    and inv: "call_inv E c X d" and X: "P \<subseteq> X" "finite X"
  shows "closes E c P l v0"
proof -
  have "M 0 (last [v0]) \<le> L 0 (hd [v0]) + cost c [v0]"
    using run segment_single[OF cov v0] v0 unfolding rounds_def closure_ok_def
    by (metis K(2) One_nat_def Suc_le_lessD Correctness.walk_simps(2) empty_subsetI insert_subset list.set(1,2))
  moreover have "L 0 v0 = 0" using run v0 unfolding rounds_def by blast
  moreover have "M (K - 1) v0 \<le> M 0 v0" by (rule rounds_mono_le[OF run cov _ _ v0]) (use K(2) in simp_all)
  ultimately have neg: "l v0 < 0" using dec by simp
  have "\<exists>R. Correctness.walk E R \<and> hd R = last p \<and> last R = hd p \<and> posc c R < length p"
    if tp: "trace E c P l v0 = Trace_Path p" for p
  proof -
    note tr = trace_path[OF fin sup nonpos v0 neg tp]
    have np: "p \<noteq> []" using tr(1) by (simp add: Correctness.walk_def)
    have beats: "\<not> k \<le> K" if "nseg cs p k Y" for k Y
    proof
      assume kK: "k \<le> K"
      have "M (k - 1) (last p) \<le> cost c p" by (rule rounds_nseg[OF run that tr(1,3) kK])
      moreover have "M (K - 1) v0 \<le> M (k - 1) v0"
        by (rule rounds_mono_le[OF run cov _ _ v0]) (use kK K(2) in simp_all)
      ultimately show False using tr(5,6) dec by simp
    qed
    obtain k Y where kY: "nseg cs p k Y" "(k - 1) * t + posc c Y \<le> posc c p"
      using nseg_by_cost[OF bc cov tr(1,3)] by blast
    obtain Y' where "nseg cs p (length p) Y'" using nseg_trivial[OF cov np tr(3)] by blast
    then have "K < length p" using beats by fastforce
    then have KB: "K = B" using K(1) tr(7) by simp
    have "B \<le> k - 1" using beats[OF kY(1)] KB by simp
    then have "B * t \<le> (k - 1) * t" by (rule mult_right_mono) simp
    then have "2 * d \<le> posc c p" using kY(2) cap by linarith
    moreover have "int (posc c p) \<le> cost c p + 2 * int (length p - 1)"
      by (rule len_cost_pos) (use tr(1) lower in \<open>auto simp: Correctness.walk_def\<close>)
    ultimately have dp: "d < length p - 1" using tr(6) neg by linarith
    have "card P \<le> card X" by (rule card_mono[OF X(2,1)])
    then have "\<not> 2 * (card X - 1) \<le> d" using dp tr(7) by linarith
    then have "wd_le E c X d" using inv unfolding call_inv_def by blast
    moreover have "hd p \<in> X" "last p \<in> X" using hd_in_set[OF np] last_in_set[OF np] tr(3) X(1) by blast+
    ultimately obtain R where "Correctness.walk E R" "hd R = last p" "last R = hd p" "posc c R \<le> d"
      unfolding wd_le_def by blast
    then show ?thesis using dp by (intro exI[of _ R]) auto
  qed
  then show ?thesis using sup nonpos v0 neg unfolding closes_def by blast
qed

subsection \<open>From the scaled costs to the weights\<close>

text \<open>The argument of \<open>scaled_restricted\<close>, applied to one simple cycle.
  A capped edge would make the cycle cost at least its length. Without
  one, rounding loses less than one per edge and the shift gains two, so a
  cycle with \<open>c(C) < |C|\<close> has negative weight.\<close>

theorem scaled_negative:
  fixes W :: "'v \<Rightarrow> 'v \<Rightarrow> int" and pr :: "'v \<Rightarrow> int" and limit :: int
  assumes V: "finite V" "E \<subseteq> V \<times> V"
    and c: "\<And>u v. c u v = min limit (W u v div 2 ^ j + 2 + pr u - pr v)"
    and lower: "\<And>u v. (u, v) \<in> E \<Longrightarrow> -2 \<le> c u v"
    and lim: "3 * int (card V) \<le> limit + 2"
    and C: "simple_cycle E C" and cheap: "cost c C < int (length C - 1)"
  shows "cost W C < 0"
proof (rule ccontr)
  assume "\<not> cost W C < 0"
  then have nonneg: "0 \<le> cost W C" by simp
  have w: "Correctness.walk E C" "2 \<le> length C" "hd C = last C" "distinct (tl C)"
    using C by (simp_all add: simple_cycle_def)
  obtain x0 T where CT: "C = x0 # T" using w(2) by (cases C) auto
  have "set T \<subseteq> V" using walk_set_E[OF w(1,2) V(2)] CT by auto
  then have lenT: "length T \<le> card V" using w(4) CT V(1) by (metis card_mono distinct_card list.sel(3))
  have "int (length C - 1) \<le> cost c C"
  proof (cases "\<forall>(u, v) \<in> set (edges_of C). W u v div 2 ^ j + 2 + pr u - pr v \<le> limit")
    case True
    then have "cost c C = cost (\<lambda>u v. W u v div 2 ^ j) C + cost (\<lambda>u v. 2) C + cost (\<lambda>u v. pr u - pr v) C"
      by (subst cost_cong[where g = "\<lambda>u v. W u v div 2 ^ j + 2 + (pr u - pr v)"])
        (auto simp: c cost_add)
    also have "cost (\<lambda>u v. pr u - pr v) C = 0" using cost_telescope[of C pr] w(3) CT by simp
    also have "cost (\<lambda>u v. 2) C = 2 * int (length C - 1)" by (simp add: cost_const)
    finally have eq: "cost c C = cost (\<lambda>u v. W u v div 2 ^ j) C + 2 * int (length C - 1)" by simp
    have a: "- int (length C - 1) * (2 ^ j - 1) \<le> 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) C"
      using cost_div_lower[of W C j] nonneg by linarith
    have "0 < int (length C - 1)" using w(2) by simp
    then have "2 ^ j * (- int (length C - 1)) < - int (length C - 1) * (2 ^ j - 1)"
      by (simp add: algebra_simps)
    then have "(2::int) ^ j * (- int (length C - 1)) < 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) C"
      using a by linarith
    moreover have "(0::int) < 2 ^ j" by simp
    ultimately have "- int (length C - 1) < cost (\<lambda>u v. W u v div 2 ^ j) C"
      using mult_less_cancel_left_pos by blast
    then show ?thesis using eq by linarith
  next
    case False
    then obtain u0 v0 where e0: "(u0, v0) \<in> set (edges_of C)" "limit \<le> c u0 v0" by (auto simp: c)
    have "limit + (-2) * int (length C - 2) \<le> cost c C"
      using cost_one_big[of u0 v0 C limit c "-2"] e0 lower w(1) unfolding Correctness.walk_def by auto
    moreover have "length C - 1 \<le> card V" using lenT CT by simp
    ultimately show ?thesis using lim w(2) by linarith
  qed
  then show False using cheap by simp
qed

text \<open>Dropping the part of a walk between two visits of a vertex keeps its
  ends, so breadth-first search may as well return a simple path.\<close>

lemma simple_walk:
  assumes "Correctness.walk E q"
  shows "\<exists>q'. Correctness.walk E q' \<and> distinct q' \<and> hd q' = hd q \<and> last q' = last q"
  using assms
proof (induction "length q" arbitrary: q rule: less_induct)
  case less
  show ?case
  proof (cases "distinct q")
    case True then show ?thesis using less.prems by blast
  next
    case False
    obtain as y bs zs where q: "q = as @ [y] @ bs @ [y] @ zs" using not_distinct_decomp[OF False] by blast
    define q' where "q' = as @ y # zs"
    have q2: "q = as @ y # (bs @ y # zs)" using q by simp
    have w1: "Correctness.walk E (as @ [y])" "Correctness.walk E (y # bs @ y # zs)"
      using less.prems walk_append[of E as y "bs @ y # zs"] q2 by simp_all
    have w2: "Correctness.walk E (y # zs)" using w1(2) walk_append[of E "y # bs" y zs] by simp
    have w: "Correctness.walk E q'" using w1(1) w2 walk_append[of E as y zs] by (simp add: q'_def)
    have "hd q' = hd q" by (cases as) (simp_all add: q q'_def)
    moreover have "last q' = last q" by (cases zs rule: rev_cases) (simp_all add: q q'_def)
    moreover have "length q' < length q" by (simp add: q q'_def)
    ultimately show ?thesis using less.hyps[OF _ w] by metis
  qed
qed

context word_scaling
begin

text \<open>At scale \<open>j\<close> the costs are \<open>capped j p\<close>, and the prices \<open>p\<close> of the
  previous scale satisfy \<open>red (Suc j) p\<close>. A simple cycle that costs less
  than its number of edges has negative weight.\<close>

theorem cheap_cycle_negative:
  assumes r: "red (Suc j) p" and C: "simple_cycle E C" and cheap: "cost (capped j p) C < int (length C - 1)"
  shows "cost w C < 0"
proof -
  have "cost sw C < 0"
    by (rule scaled_negative[OF finite ends, where W = sw and j = j and pr = "\<lambda>u. 2 * p u" and limit = cap,
          OF _ low[OF r] _ C cheap]) (simp_all add: capped_def)
  moreover have "cost sw C = cost w C * 2 ^ shift_bits"
    by (induction C rule: induct_list012) (simp_all add: algebra_simps)
  ultimately show ?thesis by (simp add: mult_less_0_iff)
qed

text \<open>The reduced graph is the part of the input that the source reaches.
  A closing trace at scale \<open>j\<close> therefore gives a simple path from the
  source and a simple cycle of negative weight that starts at its end.\<close>

theorem source_negative_cycle:
  assumes r: "red (Suc j) p" and P: "finite P" and cl: "closes E (capped j p) P l v0"
    and reach: "\<And>v. v \<in> V \<Longrightarrow> \<exists>q. Correctness.walk E q \<and> hd q = s \<and> last q = v"
  shows "\<exists>q C. Correctness.walk E q \<and> distinct q \<and> hd q = s \<and> simple_cycle E C \<and> hd C = last q
    \<and> cost w C < 0"
proof -
  obtain C where C: "simple_cycle E C" "cost (capped j p) C < int (length C - 1)"
    using closes_cycle[OF P cl] by blast
  have neg: "cost w C < 0" by (rule cheap_cycle_negative[OF r C])
  have "set C \<subseteq> V" using walk_set_E[OF _ _ ends] C(1) by (simp add: simple_cycle_def)
  moreover have "C \<noteq> []" using C(1) by (auto simp: simple_cycle_def)
  ultimately have "hd C \<in> V" by auto
  then obtain q where q: "Correctness.walk E q" "hd q = s" "last q = hd C" using reach by blast
  obtain q' where "Correctness.walk E q'" "distinct q'" "hd q' = s" "last q' = hd C"
    using simple_walk[OF q(1)] q(2,3) by metis
  then show ?thesis using C(1) neg by (intro exI[of _ q'] exI[of _ C]) simp
qed

end

end
