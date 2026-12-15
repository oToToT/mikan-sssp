section \<open>Labels that certify themselves\<close>
theory Queue_Certificate
  imports "Mikan_Spec.SSSP_Spec"
begin

text \<open>A label-correcting scan keeps two facts. Every marked vertex carries the weight of
  some walk from the source, and the source's label is at most zero. Once the queue is
  empty, every arc leaving a marked vertex is also satisfied: its head is marked and its
  label is at most the tail's label plus the weight. Then the marks are exactly the
  reachable vertices, no reachable cycle is negative, and every label is the shortest
  distance. This is the certificate behind the pre-check in front of the solver.\<close>

definition attained :: "arc list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> int list \<Rightarrow> bool" where
  "attained A s mk lab \<longleftrightarrow> (\<forall>v < length mk. mk ! v \<longrightarrow>
     (\<exists>ws. is_arc_walk A s ws v \<and> walk_weight ws = lab ! v))"

definition satisfied :: "arc list \<Rightarrow> bool list \<Rightarrow> int list \<Rightarrow> bool" where
  "satisfied A mk lab \<longleftrightarrow> (\<forall>(u,v,z) \<in> set A. mk ! u \<longrightarrow> mk ! v \<and> lab ! v \<le> lab ! u + z)"

definition scan_labels :: "bool list \<Rightarrow> int list \<Rightarrow> int option list" where
  "scan_labels mk lab = map (\<lambda>v. if mk ! v then Some (lab ! v) else None) [0..<length mk]"

lemma qc_weight_Cons: "walk_weight ((u,v,z) # ws) = z + walk_weight ws"
  by (simp add: walk_weight_def)

lemma qc_weight_snoc: "walk_weight (ws @ [(u,v,z)]) = walk_weight ws + z"
  by (simp add: walk_weight_def)

lemma qc_walk_snoc:
  "is_arc_walk A x ws u \<Longrightarrow> (u,v,z) \<in> set A \<Longrightarrow> is_arc_walk A x (ws @ [(u,v,z)]) v"
proof (induction ws arbitrary: x)
  case Nil then show ?case by simp
next
  case (Cons a ws)
  obtain p q w where a: "a = (p,q,w)" by (cases a)
  show ?case using Cons unfolding a by auto
qed

lemma qc_satisfied_walk:
  assumes S: "satisfied A mk lab" and W: "is_arc_walk A x ws v" and X: "mk ! x"
  shows "mk ! v \<and> lab ! v \<le> lab ! x + walk_weight ws"
  using W X
proof (induction ws arbitrary: x)
  case Nil then show ?case by (simp add: walk_weight_def)
next
  case (Cons a ws)
  obtain p q w where a: "a = (p,q,w)" by (cases a)
  have arc: "(x,q,w) \<in> set A" and rest: "is_arc_walk A q ws v"
    using Cons.prems(1) unfolding a by auto
  have q: "mk ! q" "lab ! q \<le> lab ! x + w" using S arc Cons.prems(2) unfolding satisfied_def by auto
  have "mk ! v \<and> lab ! v \<le> lab ! q + walk_weight ws" by (rule Cons.IH[OF rest q(1)])
  then show ?case using q(2) unfolding a qc_weight_Cons by simp
qed

theorem scan_certificate:
  assumes n: "length mk = n" "length lab = n"
    and src: "mk ! s" "lab ! s \<le> 0"
    and att: "attained A s mk lab" and sat: "satisfied A mk lab"
  shows "correct_shortest_paths n A s (Distances (scan_labels mk lab))"
proof -
  have walk: "mk ! v \<and> lab ! v \<le> walk_weight ws" if "is_arc_walk A s ws v" for ws v
    using qc_satisfied_walk[OF sat that src(1)] src(2) by simp
  have reach: "mk ! v" if "reachable A s v" for v
    using that walk unfolding reachable_def by blast
  have nocycle: "\<not> reachable_negative_cycle A s"
  proof
    assume "reachable_negative_cycle A s"
    then obtain v c where v: "reachable A s v" "is_arc_walk A v c v" "walk_weight c < 0"
      unfolding reachable_negative_cycle_def by blast
    have "lab ! v \<le> lab ! v + walk_weight c" using qc_satisfied_walk[OF sat v(2) reach[OF v(1)]] by simp
    then show False using v(3) by simp
  qed
  have label: "correct_distance_label A s v (scan_labels mk lab ! v)" if v: "v < n" for v
  proof (cases "mk ! v")
    case True
    obtain ws where ws: "is_arc_walk A s ws v" "walk_weight ws = lab ! v"
      using att True v n(1) unfolding attained_def by blast
    have "is_shortest_distance A s v (lab ! v)"
      unfolding is_shortest_distance_def using ws walk by blast
    then show ?thesis using True v n(1) by (simp add: scan_labels_def correct_distance_label_def)
  next
    case False
    have "\<not> reachable A s v" using reach False by blast
    then show ?thesis using False v n(1) by (simp add: scan_labels_def correct_distance_label_def)
  qed
  show ?thesis unfolding correct_shortest_paths_def using nocycle label n(1)
    by (simp add: scan_labels_def)
qed

text \<open>The contract determines the answer, so a certified scan agrees with every other
  correct solver, in particular with the one the main proof follows.\<close>

theorem correct_unique:
  assumes "correct_shortest_paths n A s r1" "correct_shortest_paths n A s r2"
  shows "r1 = r2"
proof (cases r1)
  case Negative_Cycle
  then show ?thesis using assms by (cases r2) (simp_all add: correct_shortest_paths_def)
next
  case (Distances xs)
  then obtain ys where r2: "r2 = Distances ys"
    using assms by (cases r2) (simp_all add: correct_shortest_paths_def)
  have len: "length xs = n" "length ys = n"
    using assms unfolding Distances r2 correct_shortest_paths_def by simp_all
  have each: "xs ! v = ys ! v" if v: "v < n" for v
  proof -
    have a: "correct_distance_label A s v (xs ! v)" "correct_distance_label A s v (ys ! v)"
      using assms v unfolding Distances r2 correct_shortest_paths_def by simp_all
    show ?thesis
    proof (cases "xs ! v")
      case None
      then have "\<not> reachable A s v" using a(1) by (simp add: correct_distance_label_def)
      then show ?thesis using None a(2)
        by (cases "ys ! v") (auto simp: correct_distance_label_def is_shortest_distance_def reachable_def)
    next
      case (Some d)
      then obtain wd where wd: "is_arc_walk A s wd v" "walk_weight wd = d"
        "\<And>ws. is_arc_walk A s ws v \<Longrightarrow> d \<le> walk_weight ws"
        using a(1) by (auto simp: correct_distance_label_def is_shortest_distance_def)
      have r: "reachable A s v" using wd(1) unfolding reachable_def by blast
      then obtain e where e: "ys ! v = Some e"
        using a(2) by (cases "ys ! v") (simp_all add: correct_distance_label_def)
      obtain we where we: "is_arc_walk A s we v" "walk_weight we = e"
        "\<And>ws. is_arc_walk A s ws v \<Longrightarrow> e \<le> walk_weight ws"
        using a(2) e by (auto simp: correct_distance_label_def is_shortest_distance_def)
      have "d \<le> e" using wd(3)[OF we(1)] we(2) by simp
      moreover have "e \<le> d" using we(3)[OF wd(1)] wd(2) by simp
      ultimately show ?thesis using Some e by simp
    qed
  qed
  show ?thesis unfolding Distances r2 using len each by (simp add: list_eq_iff_nth_eq)
qed

end
