section \<open>The contract agrees with the Isabelle Graph Library\<close>
theory Library_Agreement
  imports "Mikan_Spec.SSSP_Spec" Graph_Algorithms_Dev.Bellman_Ford
begin

text \<open>
  A reader has to check the contract in \<open>SSSP_Spec\<close> by eye. This theory compares it with
  definitions that others wrote: the Isabelle Graph Library
  (\<^url>\<open>https://github.com/mabdula/Isabelle-Graph-Library\<close>) has its own verified
  Bellman--Ford, with its own notions of paths, path weights and optimal paths. The theorem
  \<open>contract_matches_library\<close> at the end shows:

  \<^item> The source reaches a negative cycle exactly when the library's weight function gives
    some closed vertex list a negative weight.
  \<^item> A vertex other than the source is reachable exactly when it is one of the library's
    vertices.
  \<^item> If the source reaches no negative cycle, every reachable vertex other than the source
    has a distance, and \<open>is_shortest_distance\<close> holds exactly for the label that the library's
    Bellman--Ford computes.

  The library's graph differs from the contract's in three ways, and the translation below
  bridges each one:

  \<^item> The library has one cost per pair of vertices, while the contract allows parallel arcs.
    The library gets the cheapest arc of each pair, the only one a shortest walk uses.
  \<^item> The library assumes that no closed vertex list anywhere has a negative weight, while the
    contract only cares about cycles that the source reaches. The library gets only the arcs
    whose tail the source reaches, which are exactly the arcs that walks from the source use.
  \<^item> The library needs at least one vertex, and its vertices are the endpoints of its arcs.
    So the source needs an outgoing arc (locale \<open>source_graph\<close>). Without one, the source
    reaches only itself.

  \<open>graph_answer_iff\<close> extends this comparison to complete answers, including
  the source and vertices outside the library's graph.
  \<open>library_cycleI\<close> turns a negative closed walk of arcs into a closed vertex list of
  negative weight in the library.
\<close>

subsection \<open>The library's view of the input\<close>

definition arc_ends :: "arc \<Rightarrow> nat \<times> nat" where
  "arc_ends = (\<lambda>(a, b, _). (a, b))"

text \<open>The library's arcs: the vertex pairs of arcs whose tail the source reaches.\<close>

definition lib_es :: "arc list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "lib_es es s = remdups (map arc_ends (filter (\<lambda>(a, _, _). SSSP_Spec.reachable es s a) es))"

definition lib_vs :: "arc list \<Rightarrow> nat \<Rightarrow> nat list" where
  "lib_vs es s = remdups (concat (map (\<lambda>(a, b). [a, b]) (lib_es es s)))"

text \<open>A pair costs the weight of its cheapest arc, and \<open>\<infinity>\<close> if the library has no arc for it.\<close>

definition lib_cost :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ereal" where
  "lib_cost es s u v =
     (if (u, v) \<in> set (lib_es es s) then ereal (of_int (Min {w. (u, v, w) \<in> set es})) else PInfty)"

text \<open>The library's maps are an abstract datatype. Plain partial functions implement it.\<close>

lemma fun_map: "Map Map.empty (\<lambda>v x m. m(v \<mapsto> x)) (\<lambda>v m. m(v := None)) (\<lambda>m. m) (\<lambda>_. True)"
  by unfold_locales auto

subsection \<open>Walks in the contract\<close>

lemma walk_append:
  "is_arc_walk es u (p @ q) v \<longleftrightarrow> (\<exists>x. is_arc_walk es u p x \<and> is_arc_walk es x q v)"
proof (induction p arbitrary: u)
  case (Cons e p)
  then show ?case by (cases e) auto
qed simp

lemma weight_Cons [simp]: "walk_weight ((a, b, w) # p) = w + walk_weight p"
  by (simp add: walk_weight_def)

lemma weight_Nil [simp]: "walk_weight [] = 0"
  by (simp add: walk_weight_def)

lemma reachable_source: "SSSP_Spec.reachable es s s"
  unfolding SSSP_Spec.reachable_def by (rule exI[of _ "[]"]) simp

lemma reachable_arc:
  assumes "SSSP_Spec.reachable es s a" "(a, b, w) \<in> set es"
  shows "SSSP_Spec.reachable es s b"
proof -
  from assms(1) obtain p where "is_arc_walk es s p a"
    unfolding SSSP_Spec.reachable_def by blast
  with assms(2) have "is_arc_walk es s (p @ [(a, b, w)]) b"
    by (auto simp: walk_append)
  then show ?thesis
    unfolding SSSP_Spec.reachable_def by blast
qed

text \<open>The vertices a walk visits: its start, then the head of each arc.\<close>

definition walk_verts :: "nat \<Rightarrow> arc list \<Rightarrow> nat list" where
  "walk_verts u p = u # map (\<lambda>(_, b, _). b) p"

lemma walk_verts_Cons [simp]: "walk_verts u ((a, b, w) # p) = u # walk_verts b p"
  by (simp add: walk_verts_def)

lemma walk_verts_Nil [simp]: "walk_verts u [] = [u]"
  by (simp add: walk_verts_def)

lemma walk_verts_not_Nil [simp]: "walk_verts u p \<noteq> []"
  by (simp add: walk_verts_def)

lemma hd_walk_verts [simp]: "hd (walk_verts u p) = u"
  by (simp add: walk_verts_def)

lemma length_walk_verts: "p \<noteq> [] \<Longrightarrow> 2 \<le> length (walk_verts u p)"
  by (cases p) (auto simp: walk_verts_def)

lemma last_walk_verts: "is_arc_walk es u p v \<Longrightarrow> last (walk_verts u p) = v"
proof (induction p arbitrary: u)
  case (Cons e p)
  then show ?case by (cases e) auto
qed simp

lemma last_in_walk_verts: "last (walk_verts u p) \<in> set (walk_verts u p)"
  by (rule last_in_set) (simp add: walk_verts_def)

lemma ereal_sum_finite:
  fixes x y :: ereal
  assumes "x + y < PInfty" "MInfty < x" "MInfty < y"
  shows "x < PInfty \<and> y < PInfty"
  using assms by (cases x; cases y) auto

subsection \<open>The library's Bellman--Ford on the part the source reaches\<close>

locale source_graph =
  fixes es :: "arc list" and s :: nat
  assumes source_arc: "\<exists>v w. (s, v, w) \<in> set es"
begin

abbreviation E where "E \<equiv> lib_es es s"
abbreviation V where "V \<equiv> lib_vs es s"
abbreviation c where "c \<equiv> lib_cost es s"

lemma in_E: "(a, b) \<in> set E \<longleftrightarrow> SSSP_Spec.reachable es s a \<and> (\<exists>w. (a, b, w) \<in> set es)"
  by (force simp: lib_es_def arc_ends_def)

lemma in_V: "v \<in> set V \<longleftrightarrow> (\<exists>a b. (a, b) \<in> set E \<and> (v = a \<or> v = b))"
  unfolding lib_vs_def set_remdups
  by (induction E) (auto split: prod.splits)

lemma arc_in_V:
  assumes "SSSP_Spec.reachable es s a" "(a, b, w) \<in> set es"
  shows "a \<in> set V" "b \<in> set V"
  using assms by (auto simp: in_V in_E)

lemma V_reachable: "v \<in> set V \<Longrightarrow> SSSP_Spec.reachable es s v"
  by (auto simp: in_V in_E intro: reachable_arc)

lemma source_in_V: "s \<in> set V"
  using source_arc arc_in_V(1)[OF reachable_source] by blast

lemma finite_arc_weights: "finite {w. (u, v, w) \<in> set es}"
  by (rule finite_subset[of _ "(\<lambda>(_, _, w). w) ` set es"]) force+

lemma cost_attained:
  assumes "(a, b) \<in> set E"
  obtains w where "(a, b, w) \<in> set es" "c a b = ereal (of_int w)"
proof -
  from assms have "{w. (a, b, w) \<in> set es} \<noteq> {}"
    by (auto simp: in_E)
  with finite_arc_weights have "Min {w. (a, b, w) \<in> set es} \<in> {w. (a, b, w) \<in> set es}"
    by (rule Min_in)
  then have "(a, b, Min {w. (a, b, w) \<in> set es}) \<in> set es"
    by simp
  moreover have "c a b = ereal (of_int (Min {w. (a, b, w) \<in> set es}))"
    using assms by (simp add: lib_cost_def)
  ultimately show ?thesis
    by (rule that)
qed

lemma cost_le:
  assumes "SSSP_Spec.reachable es s a" "(a, b, w) \<in> set es"
  shows "c a b \<le> ereal (of_int w)"
proof -
  have "(a, b) \<in> set E"
    using assms by (auto simp: in_E)
  moreover have "Min {w. (a, b, w) \<in> set es} \<le> w"
    by (intro Min_le finite_arc_weights) (simp add: assms(2))
  ultimately show ?thesis
    by (simp add: lib_cost_def)
qed

lemma cost_finite: "c a b < PInfty \<Longrightarrow> (a, b) \<in> set E"
  by (auto simp: lib_cost_def split: if_splits)

lemma dVs_E: "set V = dVs (set E)"
  by (auto simp: lib_vs_def dVs_def)

sublocale lib: bellman_ford
  where connection_update = "\<lambda>v x m. m(v \<mapsto> x)"
    and connection_empty = Map.empty
    and connection_lookup = "\<lambda>m. m"
    and connection_invar = "\<lambda>_. True"
    and connection_delete = "\<lambda>v m. m(v := None)"
    and es = E and vs = V and edge_costs = c
proof (intro bellman_ford.intro bellman_ford_spec.intro bellman_ford_axioms.intro)
  show "Map Map.empty (\<lambda>v x m. m(v \<mapsto> x)) (\<lambda>v m. m(v := None)) (\<lambda>m. m) (\<lambda>_. True)"
    by (rule fun_map)
  show "MInfty < c u v" for u v
    by (simp add: lib_cost_def)
  show "c u v < PInfty \<Longrightarrow> (u, v) \<in> set E" for u v
    by (rule cost_finite)
  show "V \<noteq> []"
    using source_in_V by auto
  show "set V = dVs (set E)"
    by (rule dVs_E)
  show "distinct V" "distinct E"
    by (simp_all add: lib_vs_def lib_es_def)
qed

text \<open>The label that the library's Bellman--Ford computes for a vertex.\<close>

definition bf_label :: "nat \<Rightarrow> ereal" where
  "bf_label v = snd (the (lib.bellman_ford (length V - 1) (lib.bellman_ford_init s) v))"

subsection \<open>Translating walks\<close>

text \<open>A walk from a reachable vertex becomes a vertex list that weighs no more.\<close>

lemma walk_verts_weight:
  assumes "is_arc_walk es u p v" "SSSP_Spec.reachable es s u"
  shows "lib.weight (walk_verts u p) \<le> ereal (of_int (walk_weight p))"
  using assms
proof (induction p arbitrary: u)
  case Nil
  then show ?case by (simp add: zero_ereal_def)
next
  case (Cons e p)
  obtain a b w where e: "e = (a, b, w)"
    by (cases e)
  with Cons.prems have arc: "(u, b, w) \<in> set es" and rest: "is_arc_walk es b p v"
    by auto
  have "lib.weight (walk_verts u (e # p)) = c u b + lib.weight (walk_verts b p)"
    by (simp add: e walk_verts_def)
  also have "\<dots> \<le> ereal (of_int w) + ereal (of_int (walk_weight p))"
    using cost_le[OF Cons.prems(2) arc] Cons.IH[OF rest reachable_arc[OF Cons.prems(2) arc]]
    by (rule add_mono)
  also have "\<dots> = ereal (of_int (walk_weight (e # p)))"
    by (simp add: e)
  finally show ?case .
qed

lemma walk_verts_in_V:
  assumes "is_arc_walk es u p v" "SSSP_Spec.reachable es s u" "p \<noteq> []"
  shows "set (walk_verts u p) \<subseteq> set V"
  using assms
proof (induction p arbitrary: u)
  case (Cons e p)
  obtain a b w where e: "e = (a, b, w)"
    by (cases e)
  with Cons.prems have arc: "(u, b, w) \<in> set es" and rest: "is_arc_walk es b p v"
    by auto
  have "u \<in> set V" "b \<in> set V"
    using arc_in_V[OF Cons.prems(2) arc] by auto
  moreover have "p \<noteq> [] \<Longrightarrow> set (walk_verts b p) \<subseteq> set V"
    using Cons.IH[OF rest reachable_arc[OF Cons.prems(2) arc]] .
  ultimately show ?case
    by (cases p) (auto simp: e)
qed simp

lemma walk_vs_path:
  assumes "is_arc_walk es s p v" "v \<noteq> s"
  shows "lib.vs_path s v (walk_verts s p)"
proof -
  from assms have "p \<noteq> []"
    by (cases p) auto
  then show ?thesis
    using walk_verts_in_V[OF assms(1) reachable_source] length_walk_verts last_walk_verts[OF assms(1)]
    by (simp add: lib.vs_path_def)
qed

text \<open>A vertex list of finite weight becomes a walk of the same weight from a reachable vertex.\<close>

lemma verts_to_walk:
  assumes "lib.weight P < PInfty" "2 \<le> length P"
  obtains p where "is_arc_walk es (hd P) p (last P)"
    "ereal (of_int (walk_weight p)) = lib.weight P" "SSSP_Spec.reachable es s (hd P)"
proof -
  have "\<exists>p. is_arc_walk es (hd P) p (last P)
          \<and> ereal (of_int (walk_weight p)) = lib.weight P \<and> SSSP_Spec.reachable es s (hd P)"
    using assms
  proof (induction P rule: lib.weight.induct)
    case (3 x y xs)
    have "c x y + lib.weight (y # xs) < PInfty"
      using "3.prems"(1) by simp
    then have fin: "c x y < PInfty" "lib.weight (y # xs) < PInfty"
      using ereal_sum_finite lib.no_MInfty_costs lib.weight_not_MInfty by blast+
    have xy: "(x, y) \<in> set E"
      using fin(1) by (rule cost_finite)
    then obtain w where w: "(x, y, w) \<in> set es" "c x y = ereal (of_int w)"
      by (rule cost_attained)
    have reach_x: "SSSP_Spec.reachable es s x"
      using xy by (simp add: in_E)
    show ?case
    proof (cases xs)
      case Nil
      show ?thesis
        using w reach_x Nil by (auto intro!: exI[of _ "[(x, y, w)]"])
    next
      case (Cons z zs)
      then have "2 \<le> length (y # xs)"
        by simp
      from "3.IH"[OF fin(2) this] obtain q where q: "is_arc_walk es y q (last (y # xs))"
        "ereal (of_int (walk_weight q)) = lib.weight (y # xs)"
        by auto
      show ?thesis
        using w reach_x q(1) q(2)[symmetric] by (auto intro!: exI[of _ "(x, y, w) # q"])
    qed
  qed simp_all
  with that show ?thesis
    by blast
qed

subsection \<open>Agreement\<close>

theorem negative_cycle_iff:
  "reachable_negative_cycle es s \<longleftrightarrow> (\<exists>C. lib.weight C < 0 \<and> hd C = last C)"
proof
  assume "reachable_negative_cycle es s"
  then obtain v C where C: "SSSP_Spec.reachable es s v" "is_arc_walk es v C v"
    "walk_weight C < 0"
    unfolding reachable_negative_cycle_def by blast
  have "lib.weight (walk_verts v C) \<le> ereal (of_int (walk_weight C))"
    using C(2,1) by (rule walk_verts_weight)
  also have "\<dots> < 0"
    using C(3) by (simp add: zero_ereal_def)
  finally have "lib.weight (walk_verts v C) < 0" .
  moreover have "hd (walk_verts v C) = last (walk_verts v C)"
    using last_walk_verts[OF C(2)] by simp
  ultimately show "\<exists>C. lib.weight C < 0 \<and> hd C = last C"
    by blast
next
  assume "\<exists>C. lib.weight C < 0 \<and> hd C = last C"
  then obtain C where C: "lib.weight C < 0" "hd C = last C"
    by blast
  have len: "2 \<le> length C"
    using C(1) by (cases C rule: lib.weight.cases) auto
  have fin: "lib.weight C < PInfty"
    using C(1) by (cases "lib.weight C") auto
  obtain p where p: "is_arc_walk es (hd C) p (last C)"
    "ereal (of_int (walk_weight p)) = lib.weight C" "SSSP_Spec.reachable es s (hd C)"
    by (rule verts_to_walk[OF fin len])
  have "ereal (of_int (walk_weight p)) < 0"
    using p(2) C(1) by simp
  then have "walk_weight p < 0"
    by (simp add: zero_ereal_def)
  with p C(2) show "reachable_negative_cycle es s"
    unfolding reachable_negative_cycle_def by auto
qed

theorem reachable_iff:
  assumes "v \<noteq> s"
  shows "SSSP_Spec.reachable es s v \<longleftrightarrow> v \<in> set V"
proof
  assume "SSSP_Spec.reachable es s v"
  then obtain p where p: "is_arc_walk es s p v"
    unfolding SSSP_Spec.reachable_def by blast
  then have "set (walk_verts s p) \<subseteq> set V" "last (walk_verts s p) = v"
    using walk_vs_path[OF p assms] by (auto simp: lib.vs_path_def)
  then show "v \<in> set V"
    using last_in_walk_verts by blast
qed (rule V_reachable)

context
  assumes no_negative_cycle: "\<not> reachable_negative_cycle es s"
begin

lemma library_no_negative_cycle: "\<nexists>C. lib.weight C < 0 \<and> hd C = last C"
  using no_negative_cycle negative_cycle_iff by blast

lemma opt_path_shape:
  assumes "lib.opt_vs_path s v P"
  shows "2 \<le> length P" "hd P = s" "last P = v"
  using assms by (auto simp: lib.opt_vs_path_def lib.vs_path_def)

lemma opt_path_walk:
  assumes "lib.opt_vs_path s v P" "lib.weight P < PInfty"
  obtains q where "is_arc_walk es s q v" "ereal (of_int (walk_weight q)) = lib.weight P"
proof -
  obtain q where "is_arc_walk es (hd P) q (last P)"
    "ereal (of_int (walk_weight q)) = lib.weight P"
    using verts_to_walk[OF assms(2) opt_path_shape(1)[OF assms(1)]] by blast
  moreover have "hd P = s" "last P = v"
    using opt_path_shape[OF assms(1)] by auto
  ultimately show ?thesis
    using that by auto
qed

theorem distance_iff:
  assumes "v \<noteq> s"
  shows "is_shortest_distance es s v d \<longleftrightarrow> (\<exists>P. lib.opt_vs_path s v P \<and> lib.weight P = ereal (of_int d))"
proof
  assume "is_shortest_distance es s v d"
  then obtain p0 where p0: "is_arc_walk es s p0 v" "walk_weight p0 = d"
    and least: "\<And>p. is_arc_walk es s p v \<Longrightarrow> d \<le> walk_weight p"
    unfolding is_shortest_distance_def by blast
  have "v \<in> set V"
    using p0(1) reachable_iff[OF assms] unfolding SSSP_Spec.reachable_def by blast
  then obtain P where P: "lib.opt_vs_path s v P"
    using lib.optpath_exists[OF library_no_negative_cycle assms[symmetric] source_in_V] by blast
  have "lib.weight P \<le> lib.weight (walk_verts s p0)"
    using P walk_vs_path[OF p0(1) assms] by (auto simp: lib.opt_vs_path_def)
  also have "\<dots> \<le> ereal (of_int d)"
    using walk_verts_weight[OF p0(1) reachable_source] p0(2) by simp
  finally have upper: "lib.weight P \<le> ereal (of_int d)" .
  then have "lib.weight P < PInfty"
    by (rule le_less_trans) simp
  with P obtain q where q: "is_arc_walk es s q v"
    "ereal (of_int (walk_weight q)) = lib.weight P"
    by (rule opt_path_walk)
  have "ereal (of_int d) \<le> lib.weight P"
    using least[OF q(1)] q(2)[symmetric] by simp
  with upper have "lib.weight P = ereal (of_int d)"
    by (rule order.antisym)
  with P show "\<exists>P. lib.opt_vs_path s v P \<and> lib.weight P = ereal (of_int d)"
    by blast
next
  assume "\<exists>P. lib.opt_vs_path s v P \<and> lib.weight P = ereal (of_int d)"
  then obtain P where P: "lib.opt_vs_path s v P" "lib.weight P = ereal (of_int d)"
    by blast
  have "lib.weight P < PInfty"
    using P(2) by simp
  with P(1) obtain q where q: "is_arc_walk es s q v"
    "ereal (of_int (walk_weight q)) = lib.weight P"
    by (rule opt_path_walk)
  have "d \<le> walk_weight p" if p: "is_arc_walk es s p v" for p
  proof -
    have "ereal (of_int d) \<le> lib.weight (walk_verts s p)"
      using P walk_vs_path[OF p assms] by (auto simp: lib.opt_vs_path_def)
    also have "\<dots> \<le> ereal (of_int (walk_weight p))"
      using p reachable_source by (rule walk_verts_weight)
    finally show ?thesis
      by simp
  qed
  with q P(2) show "is_shortest_distance es s v d"
    unfolding is_shortest_distance_def by auto
qed

theorem distance_exists:
  assumes "v \<in> set V" "v \<noteq> s"
  shows "\<exists>d. is_shortest_distance es s v d"
proof -
  obtain p where p: "is_arc_walk es s p v"
    using V_reachable[OF assms(1)] unfolding SSSP_Spec.reachable_def by blast
  obtain P where P: "lib.opt_vs_path s v P"
    using lib.optpath_exists[OF library_no_negative_cycle assms(2)[symmetric] source_in_V assms(1)]
    by blast
  have "lib.weight P \<le> lib.weight (walk_verts s p)"
    using P walk_vs_path[OF p assms(2)] by (auto simp: lib.opt_vs_path_def)
  also have "\<dots> \<le> ereal (of_int (walk_weight p))"
    using p reachable_source by (rule walk_verts_weight)
  finally have "lib.weight P < PInfty"
    by (rule le_less_trans) simp
  with P obtain q where q: "is_arc_walk es s q v"
    "ereal (of_int (walk_weight q)) = lib.weight P"
    by (rule opt_path_walk)
  have "is_shortest_distance es s v (walk_weight q)"
    unfolding distance_iff[OF assms(2)] using P q(2) by auto
  then show ?thesis ..
qed

theorem bf_label_iff:
  assumes "v \<in> set V" "v \<noteq> s"
  shows "is_shortest_distance es s v d \<longleftrightarrow> bf_label v = ereal (of_int d)"
proof -
  obtain P where P: "lib.opt_vs_path s v P" "lib.weight P = bf_label v"
    unfolding bf_label_def
    by (rule lib.bellman_ford_computes_length_of_optpath[OF library_no_negative_cycle
        assms(2)[symmetric] source_in_V assms(1)])
  have "lib.weight Q = lib.weight P" if "lib.opt_vs_path s v Q" for Q
    using that P(1) by (auto simp: lib.opt_vs_path_def intro: order.antisym)
  then show ?thesis
    unfolding distance_iff[OF assms(2)] using P by metis
qed

end

theorem contract_matches_library:
  shows "reachable_negative_cycle es s \<longleftrightarrow> (\<exists>C. lib.weight C < 0 \<and> hd C = last C)"
    and "v \<noteq> s \<Longrightarrow> SSSP_Spec.reachable es s v \<longleftrightarrow> v \<in> set V"
    and "\<not> reachable_negative_cycle es s \<Longrightarrow> v \<in> set V \<Longrightarrow> v \<noteq> s \<Longrightarrow>
           \<exists>d. is_shortest_distance es s v d"
    and "\<not> reachable_negative_cycle es s \<Longrightarrow> v \<in> set V \<Longrightarrow> v \<noteq> s \<Longrightarrow>
           is_shortest_distance es s v d \<longleftrightarrow> bf_label v = ereal (of_int d)"
  using negative_cycle_iff reachable_iff distance_exists bf_label_iff by blast+

subsection \<open>Whole answers, including the source and unreachable vertices\<close>

definition library_answer where
  "library_answer n r \<longleftrightarrow> (case r of
     Negative_Cycle \<Rightarrow> (\<exists>C. lib.weight C < 0 \<and> hd C = last C)
   | Overflow \<Rightarrow> False
   | Distances ds \<Rightarrow> (\<nexists>C. lib.weight C < 0 \<and> hd C = last C) \<and> length ds = n \<and>
       (\<forall>v<n. case ds ! v of
          None \<Rightarrow> v \<notin> set V
        | Some d \<Rightarrow> v \<in> set V \<and> (if v = s then d = 0 else bf_label v = ereal (of_int d))))"

lemma library_label:
  assumes nc: "\<not> reachable_negative_cycle es s"
  shows "correct_distance_label (\<lambda>_. True) es s v x \<longleftrightarrow>
    (case x of None \<Rightarrow> v \<notin> set V
     | Some d \<Rightarrow> v \<in> set V \<and> (if v = s then d = 0 else bf_label v = ereal (of_int d)))"
proof (cases "v = s")
  case True
  have low: "is_arc_walk es s p s \<Longrightarrow> 0 \<le> walk_weight p" for p
    using nc reachable_source[of es s] unfolding reachable_negative_cycle_def by force
  have zero: "is_shortest_distance es s s d \<longleftrightarrow> d = 0" for d
    using low is_arc_walk.simps(1)[of es s s] weight_Nil
    unfolding is_shortest_distance_def by (metis order_antisym)
  show ?thesis using True source_in_V by (cases x) (simp_all add: correct_distance_label_def zero reachable_source)
next
  case False
  have reach: "SSSP_Spec.reachable es s v \<longleftrightarrow> v \<in> set V" by (rule reachable_iff[OF False])
  have distance: "is_shortest_distance es s v d \<longleftrightarrow> v \<in> set V \<and> bf_label v = ereal (of_int d)" for d
  proof (cases "v \<in> set V")
    case True then show ?thesis using bf_label_iff[OF nc True False] by simp
  next
    case False then show ?thesis using reach unfolding SSSP_Spec.reachable_def is_shortest_distance_def by blast
  qed
  show ?thesis by (cases x) (simp_all add: correct_distance_label_def reach distance False)
qed

theorem library_answer_iff:
  "correct_unbounded_shortest_paths n es s r \<longleftrightarrow> library_answer n r"
  by (cases r; cases "reachable_negative_cycle es s")
    (simp_all add: correct_shortest_paths_def library_answer_def negative_cycle_iff[symmetric] library_label)

end

text \<open>The library takes its vertices from the edge endpoints. If the source
  has no outgoing arc, the only walk from it is the empty walk.\<close>

definition graph_answer where
  "graph_answer n es s r \<longleftrightarrow>
    (if \<exists>v w. (s,v,w) \<in> set es then source_graph.library_answer es s n r
     else \<exists>ds. r = Distances ds \<and> length ds = n \<and>
       (\<forall>v<n. ds ! v = (if v = s then Some 0 else None)))"

theorem graph_answer_iff:
  "correct_unbounded_shortest_paths n es s r \<longleftrightarrow> graph_answer n es s r"
proof (cases "\<exists>v w. (s,v,w) \<in> set es")
  case True
  interpret G: source_graph es s by unfold_locales (rule True)
  show ?thesis by (simp add: graph_answer_def True G.library_answer_iff)
next
  case False
  have walk: "is_arc_walk es s p v \<longleftrightarrow> p = [] \<and> s = v" for p v
  proof (cases p)
    case (Cons a ps) then show ?thesis using False by (cases a) auto
  qed simp
  have reach: "SSSP_Spec.reachable es s v \<longleftrightarrow> s = v" for v
    by (simp add: SSSP_Spec.reachable_def walk)
  have nc: "\<not> reachable_negative_cycle es s"
    by (auto simp: reachable_negative_cycle_def reach walk)
  have label: "correct_distance_label (\<lambda>_. True) es s v x \<longleftrightarrow> x = (if v = s then Some 0 else None)" for v x
    by (cases x) (auto simp: correct_distance_label_def is_shortest_distance_def reach walk)
  show ?thesis by (cases r) (simp_all add: correct_shortest_paths_def graph_answer_def False nc label)
qed

subsection \<open>A reported cycle in the library's terms\<close>

text \<open>A negative closed walk from a reachable vertex is given as a list of arcs. Its
  vertices form a closed list of negative library weight, all of them library vertices.
  The library weighs a pair by its cheapest arc, so the vertex list weighs no more than
  the arcs. Such a walk also forces an arc out of the source, which is all the library
  needs to have a graph.\<close>

definition (in source_graph) closed_in_library :: "nat list \<Rightarrow> bool" where
  "closed_in_library C \<longleftrightarrow> lib.weight C < 0 \<and> hd C = last C \<and> set C \<subseteq> set V"

lemma (in source_graph) cycle_closed_in_library:
  assumes reach: "SSSP_Spec.reachable es s v" and walk: "is_arc_walk es v zs v"
    and neg: "walk_weight zs < 0"
  shows "closed_in_library (walk_verts v zs)"
proof -
  have "lib.weight (walk_verts v zs) \<le> ereal (of_int (walk_weight zs))"
    by (rule walk_verts_weight[OF walk reach])
  also have "\<dots> < 0" using neg by (simp add: zero_ereal_def)
  finally have light: "lib.weight (walk_verts v zs) < 0" .
  have closed: "hd (walk_verts v zs) = last (walk_verts v zs)"
    using last_walk_verts[OF walk] by simp
  have "zs \<noteq> []" using neg by auto
  then have inside: "set (walk_verts v zs) \<subseteq> set V" by (rule walk_verts_in_V[OF walk reach])
  show ?thesis unfolding closed_in_library_def using light closed inside by blast
qed

lemma cycle_source_arc:
  assumes reach: "SSSP_Spec.reachable es s v" and walk: "is_arc_walk es v zs v"
    and neg: "walk_weight zs < 0"
  shows "\<exists>b w. (s, b, w) \<in> set es"
proof -
  obtain p where p: "is_arc_walk es s p v"
    using reach unfolding SSSP_Spec.reachable_def by blast
  have whole: "is_arc_walk es s (p @ zs) v" using p walk by (auto simp: walk_append)
  have "zs \<noteq> []" using neg by auto
  then obtain e q where split: "p @ zs = e # q" by (cases "p @ zs") auto
  obtain a b w where e: "e = (a, b, w)" by (cases e)
  show ?thesis using whole unfolding split e by auto
qed

definition library_cycle :: "arc list \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "library_cycle es s zs \<longleftrightarrow> (\<exists>b w. (s, b, w) \<in> set es) \<and>
     (\<exists>v. source_graph.closed_in_library es s (walk_verts v zs))"

theorem library_cycleI:
  assumes reach: "SSSP_Spec.reachable es s v" and walk: "is_arc_walk es v zs v"
    and neg: "walk_weight zs < 0"
  shows "library_cycle es s zs"
proof -
  have arc: "\<exists>b w. (s, b, w) \<in> set es" by (rule cycle_source_arc[OF reach walk neg])
  interpret G: source_graph es s by unfold_locales (rule arc)
  show ?thesis unfolding library_cycle_def
    using arc G.cycle_closed_in_library[OF reach walk neg] by blast
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms source_graph.contract_matches_library graph_answer_iff library_cycleI})
  then () else error "Unexpected oracle in the Graph Library comparison"
\<close>

end
