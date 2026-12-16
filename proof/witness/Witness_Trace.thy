section \<open>Tracing a failed call back along tight edges\<close>
theory Witness_Trace
  imports "Mikan_Math.Correctness"
begin

text \<open>When a call of \<open>potential\<close> fails, its labels are at most zero, and
  every negative label was lowered along some edge. So a vertex with a
  negative label has an incoming edge \<open>(u, v)\<close> of the domain with
  \<open>l u + c u v \<le> l v\<close>, a \<^emph>\<open>tight\<close> edge. Following tight edges
  backwards from a negative label either repeats a vertex, which closes a
  simple cycle of cost at most zero, or reaches a label of zero, which
  gives a simple path whose cost is at most the label where the trace
  started. Each step reads one list of incoming edges, so the trace takes
  linear time.\<close>

definition tight :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "tight E c P l u v \<longleftrightarrow> u \<in> P \<and> (u, v) \<in> E \<and> l u + c u v \<le> l v"

definition supported :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> bool" where
  "supported E c P l \<longleftrightarrow> (\<forall>v\<in>P. l v < 0 \<longrightarrow> (\<exists>u. tight E c P l u v))"

text \<open>Lowering one label along an edge keeps the support: the new label
  is tight for its edge, and the other edges only gain slack.\<close>

lemma supported_lower:
  assumes s: "supported E c P l" and le: "\<forall>v\<in>P. l' v \<le> l v"
    and new: "\<forall>v\<in>P. l' v < l v \<longrightarrow> (\<exists>u. tight E c P l' u v)"
  shows "supported E c P l'"
  unfolding supported_def
proof (intro ballI impI)
  fix v assume v: "v \<in> P" and neg: "l' v < 0"
  show "\<exists>u. tight E c P l' u v"
  proof (cases "l' v < l v")
    case True then show ?thesis using new v by blast
  next
    case False
    then have eq: "l' v = l v" using le v by force
    then obtain u where u: "tight E c P l u v" using s v neg unfolding supported_def by auto
    then have "l' u \<le> l u" using le by (simp add: tight_def)
    then have "tight E c P l' u v" using u eq by (simp add: tight_def)
    then show ?thesis by blast
  qed
qed

lemma supported_zero: "supported E c P (\<lambda>_. 0)"
  by (simp add: supported_def)

subsection \<open>The trace\<close>

definition tight_pred :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> 'v \<Rightarrow> 'v" where
  "tight_pred E c P l v = (if l v < 0 then (SOME u. tight E c P l u v) else v)"

definition seq :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> 'v" where
  "seq E c P l v0 i = (tight_pred E c P l ^^ i) v0"

datatype 'v trace = Trace_Cycle "'v list" | Trace_Path "'v list"

text \<open>The trace stops at the first index whose vertex has label zero or
  was seen before. Read forwards, the visited vertices form the cycle or
  the path.\<close>

definition stop :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> 'v \<Rightarrow> nat" where
  "stop E c P l v0 = (LEAST i. l (seq E c P l v0 i) = 0 \<or> seq E c P l v0 i \<in> seq E c P l v0 ` {..<i})"

definition trace :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> 'v \<Rightarrow> 'v trace" where
  "trace E c P l v0 = (let x = seq E c P l v0; k = stop E c P l v0 in
     if l (x k) = 0 then Trace_Path (rev (map x [0..<Suc k]))
     else Trace_Cycle (rev (map x [(LEAST a. x a = x k)..<Suc k])))"

context
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and P :: "'v set" and l :: "'v \<Rightarrow> int" and v0 :: 'v
  assumes fin: "finite P" and sup: "supported E c P l" and nonpos: "\<forall>v\<in>P. l v \<le> 0"
    and v0: "v0 \<in> P" "l v0 < 0"
begin

private abbreviation "x \<equiv> seq E c P l v0"
private abbreviation "k \<equiv> stop E c P l v0"

private lemma x_Suc: "x (Suc i) = tight_pred E c P l (x i)"
  by (simp add: seq_def)

private lemma x_step:
  assumes "x i \<in> P" "l (x i) < 0"
  shows "tight E c P l (x (Suc i)) (x i)"
proof -
  have "\<exists>u. tight E c P l u (x i)" using sup assms unfolding supported_def by blast
  then have "tight E c P l (SOME u. tight E c P l u (x i)) (x i)" by (rule someI_ex)
  then show ?thesis using assms(2) unfolding x_Suc tight_pred_def by simp
qed

private lemma x_in: "x i \<in> P"
proof (induction i)
  case 0 show ?case using v0 by (simp add: seq_def)
next
  case (Suc i)
  show ?case
  proof (cases "l (x i) < 0")
    case True then show ?thesis using x_step[OF Suc] by (simp add: tight_def)
  next
    case False then show ?thesis using Suc by (simp add: x_Suc tight_pred_def)
  qed
qed

private lemma stop_exists: "\<exists>i. l (x i) = 0 \<or> x i \<in> x ` {..<i}"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have inj: "inj_on x {..<Suc (card P)}"
    by (intro inj_onI) (metis lessThan_iff linorder_neqE_nat image_eqI)
  have "x ` {..<Suc (card P)} \<subseteq> P" using x_in by blast
  then have "card (x ` {..<Suc (card P)}) \<le> card P" by (rule card_mono[OF fin])
  then show False using card_image[OF inj] by simp
qed

private lemma stop_prop: "l (x k) = 0 \<or> x k \<in> x ` {..<k}"
  unfolding stop_def by (rule LeastI_ex[OF stop_exists])

private lemma before_stop:
  assumes "i < k"
  shows "l (x i) < 0" "x i \<notin> x ` {..<i}"
proof -
  have "\<not> (l (x i) = 0 \<or> x i \<in> x ` {..<i})" using not_less_Least[of i] assms unfolding stop_def by blast
  then show "l (x i) < 0" "x i \<notin> x ` {..<i}" using nonpos x_in[of i] by force+
qed

private lemma distinct_upto:
  assumes "j \<le> k"
  shows "distinct (map x [0..<j])"
  using assms
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  have "x j \<notin> set (map x [0..<j])" using before_stop(2)[of j] Suc.prems by auto
  then show ?case using Suc by simp
qed

text \<open>Reading the trace forwards gives a walk whose cost is at most the
  difference of the labels at its ends.\<close>

private lemma back_walk:
  assumes "a \<le> b" "b \<le> k"
  shows "Correctness.walk E (rev (map x [a..<Suc b])) \<and>
    cost c (rev (map x [a..<Suc b])) \<le> l (x a) - l (x b)"
  using assms
proof (induction b)
  case 0 then show ?case by (simp add: Correctness.walk_def edges_of_def)
next
  case (Suc b)
  show ?case
  proof (cases "a = Suc b")
    case True then show ?thesis by (simp add: Correctness.walk_def edges_of_def)
  next
    case False
    then have ab: "a \<le> b" using Suc.prems by simp
    note ih = Suc.IH[OF ab Suc_leD[OF Suc.prems(2)]]
    have t: "tight E c P l (x (Suc b)) (x b)" using x_step[OF x_in before_stop(1)] Suc.prems by simp
    have eq: "rev (map x [a..<Suc (Suc b)]) = x (Suc b) # rev (map x [a..<Suc b])"
      using ab by (simp add: upt_Suc_append)
    have ne: "rev (map x [a..<Suc b]) \<noteq> []" using ab by simp
    have hd: "hd (rev (map x [a..<Suc b])) = x b" using ab by (simp add: hd_rev last_map)
    obtain r where r: "rev (map x [a..<Suc b]) = x b # r" using ne hd by (cases "rev (map x [a..<Suc b])") auto
    have w: "Correctness.walk E (x b # r)" "cost c (x b # r) \<le> l (x a) - l (x b)"
      using conjunct1[OF ih(1)] conjunct2[OF ih(1)] unfolding r by simp_all
    have "Correctness.walk E (x (Suc b) # x b # r)"
      using w t by (simp add: tight_def)
    moreover have "cost c (x (Suc b) # x b # r) \<le> l (x a) - l (x (Suc b))"
      using w t by (simp add: tight_def)
    ultimately show ?thesis unfolding eq r by blast
  qed
qed

theorem trace_correct:
  "(\<exists>C. trace E c P l v0 = Trace_Cycle C \<and> Correctness.walk E C \<and> 2 \<le> length C \<and> hd C = last C
      \<and> distinct (tl C) \<and> set C \<subseteq> P \<and> cost c C \<le> 0)
   \<or> (\<exists>p. trace E c P l v0 = Trace_Path p \<and> Correctness.walk E p \<and> distinct p \<and> set p \<subseteq> P
      \<and> l (hd p) = 0 \<and> last p = v0 \<and> cost c p \<le> l v0)"
proof (cases "l (x k) = 0")
  case True
  let ?p = "rev (map x [0..<Suc k])"
  have tr: "trace E c P l v0 = Trace_Path ?p" using True by (simp add: trace_def Let_def)
  have bw: "Correctness.walk E ?p" "cost c ?p \<le> l (x 0) - l (x k)" using back_walk[of 0 k] by simp_all
  have k0: "k \<noteq> 0" using True v0 by (cases k) (auto simp: seq_def)
  have "x k \<notin> x ` {..<k}"
  proof
    assume "x k \<in> x ` {..<k}"
    then obtain i where "i < k" "x k = x i" by blast
    then show False using before_stop(1)[of i] True by simp
  qed
  then have "distinct (map x [0..<Suc k])" using distinct_upto[of k] by auto
  moreover have "set ?p \<subseteq> P" using x_in by auto
  moreover have "hd ?p = x k" by (simp add: hd_rev last_map)
  moreover have "last ?p = v0" by (simp add: last_rev hd_map seq_def)
  ultimately show ?thesis using tr bw True by (simp add: seq_def)
next
  case False
  then obtain a where a: "a < k" "x k = x a" using stop_prop by blast
  define a0 where "a0 = (LEAST a. x a = x k)"
  have a0: "x a0 = x k" "a0 \<le> a" using a unfolding a0_def by (auto intro: LeastI Least_le)
  have a0k: "a0 < k" using a0 a by simp
  let ?C = "rev (map x [a0..<Suc k])"
  have tr: "trace E c P l v0 = Trace_Cycle ?C" using False by (simp add: trace_def Let_def a0_def)
  have bw: "Correctness.walk E ?C" "cost c ?C \<le> l (x a0) - l (x k)" using back_walk[of a0 k] a0k by simp_all
  have len: "2 \<le> length ?C" using a0k by simp
  have ends: "hd ?C = x k" "last ?C = x a0" using a0k by (simp_all add: hd_rev last_rev hd_map upt_conv_Cons)
  have "tl ?C = rev (map x [a0..<k])"
    using a0k by (simp add: upt_Suc_append)
  moreover have "distinct (map x [a0..<k])"
  proof -
    have "distinct (map x [0..<k])" by (rule distinct_upto) simp
    moreover have "[0..<k] = [0..<a0] @ [a0..<k]" using a0k upt_add_eq_append[of 0 a0 "k - a0"] by simp
    ultimately show ?thesis by simp
  qed
  ultimately have "distinct (tl ?C)" by simp
  moreover have "set ?C \<subseteq> P" using x_in by auto
  ultimately show ?thesis using tr bw len ends a0(1) by simp
qed

end

subsection \<open>A closed walk that costs less than its length\<close>

text \<open>Erasing simple cycles from such a walk leaves one that also costs
  less than its length, since lengths and costs both add up.\<close>

lemma cheap_cycle:
  assumes "Correctness.walk E W" "2 \<le> length W" "hd W = last W" "cost c W < int (length W - 1)"
  shows "\<exists>C. Correctness.walk E C \<and> 2 \<le> length C \<and> hd C = last C \<and> distinct (tl C)
    \<and> set C \<subseteq> set W \<and> cost c C < int (length C - 1)"
  using assms
proof (induction "length W" arbitrary: W rule: less_induct)
  case less
  obtain x0 T where W: "W = x0 # T" using less.prems(2) by (cases W) auto
  show ?case
  proof (cases "distinct T")
    case True then show ?thesis using less.prems W by (intro exI[of _ W]) simp
  next
    case False
    obtain as y bs zs where T: "T = as @ [y] @ bs @ [y] @ zs" using not_distinct_decomp[OF False] by blast
    define Cl where "Cl = y # bs @ [y]"
    define Op where "Op = x0 # as @ y # zs"
    have W': "W = (x0 # as) @ y # (bs @ y # zs)" using W T by simp
    have wO1: "Correctness.walk E ((x0 # as) @ [y])" and wR: "Correctness.walk E (y # bs @ y # zs)"
      using less.prems(1) walk_append[of E "x0 # as" y "bs @ y # zs"] W' by simp_all
    have wI: "Correctness.walk E Cl" and wZ: "Correctness.walk E (y # zs)"
      using wR walk_append[of E "y # bs" y zs] by (simp_all add: Cl_def)
    have wO: "Correctness.walk E Op"
      using wO1 wZ walk_append[of E "x0 # as" y zs] by (simp add: Op_def)
    have cW: "cost c W = cost c Op + cost c Cl"
      using cost_append[of c "x0 # as" y "bs @ y # zs"] cost_append[of c "y # bs" y zs]
        cost_append[of c "x0 # as" y zs] W' by (simp add: Op_def Cl_def)
    have lW: "length W - 1 = (length Op - 1) + (length Cl - 1)" using W T by (simp add: Op_def Cl_def)
    have last: "last W = last Op" using W T by (cases zs) (simp_all add: Op_def)
    have closedO: "hd Op = last Op" using less.prems(3) last W by (simp add: Op_def)
    have shorter: "length Cl < length W" "length Op < length W" using W T by (simp_all add: Op_def Cl_def)
    show ?thesis
    proof (cases "cost c Cl < int (length Cl - 1)")
      case True
      obtain C where "Correctness.walk E C \<and> 2 \<le> length C \<and> hd C = last C \<and> distinct (tl C)
          \<and> set C \<subseteq> set Cl \<and> cost c C < int (length C - 1)"
        using less.hyps[OF shorter(1) wI _ _ True] by (auto simp: Cl_def)
      moreover have "set Cl \<subseteq> set W" using W T by (auto simp: Cl_def)
      ultimately show ?thesis by blast
    next
      case False
      then have "cost c Op < int (length Op - 1)" using less.prems(4) cW lW by linarith
      moreover have "2 \<le> length Op" by (simp add: Op_def)
      ultimately obtain C where "Correctness.walk E C \<and> 2 \<le> length C \<and> hd C = last C \<and> distinct (tl C)
          \<and> set C \<subseteq> set Op \<and> cost c C < int (length C - 1)"
        using less.hyps[OF shorter(2) wO _ closedO] by blast
      moreover have "set Op \<subseteq> set W" using W T by (auto simp: Op_def)
      ultimately show ?thesis by blast
    qed
  qed
qed

text \<open>A path of negative cost from \<open>z\<close> to \<open>v\<close> and a walk back of positive
  length less than the length of the path close a walk that costs less
  than its length.\<close>

lemma close_path:
  assumes p: "Correctness.walk E p" "cost c p < 0"
    and r: "Correctness.walk E r" "hd r = last p" "last r = hd p" "posc c r < length p"
  shows "\<exists>C. Correctness.walk E C \<and> 2 \<le> length C \<and> hd C = last C \<and> distinct (tl C)
    \<and> set C \<subseteq> set p \<union> set r \<and> cost c C < int (length C - 1)"
proof -
  note g = glue_walk[OF p(1) r(1) r(2)[symmetric]]
  let ?W = "p @ tl r"
  have np: "p \<noteq> []" using p(1) by (simp add: Correctness.walk_def)
  have nr: "r \<noteq> []" using r(1) by (simp add: Correctness.walk_def)
  have lp: "2 \<le> length p"
  proof (rule ccontr)
    assume "\<not> 2 \<le> length p"
    then obtain z where "p = [z]" using np by (cases p rule: list.exhaust; cases "tl p") auto
    then show False using p(2) by simp
  qed
  have len: "length ?W - 1 = (length p - 1) + (length r - 1)" using nr np by (cases p; cases r) auto
  have "cost c ?W = cost c p + cost c r" by (rule g(2))
  also have "\<dots> \<le> cost c p + int (posc c r)" using cost_le_posc[of c r] by simp
  also have "\<dots> < int (length p - 1)" using p(2) r(4) lp by linarith
  finally have "cost c ?W < int (length ?W - 1)" using len by linarith
  moreover have "hd ?W = last ?W" using g(3) r(3) np by simp
  moreover have "2 \<le> length ?W" using lp by simp
  ultimately obtain C where "Correctness.walk E C \<and> 2 \<le> length C \<and> hd C = last C \<and> distinct (tl C)
      \<and> set C \<subseteq> set ?W \<and> cost c C < int (length C - 1)"
    using cheap_cycle[OF g(1)] by blast
  then show ?thesis using g(4) by blast
qed

end
