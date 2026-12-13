section \<open>Reachable vertices and the compact graph\<close>
theory Input_Graph
  imports Dijkstra_Model
begin

text \<open>Vertex 0 in the compact graph names the source. DFS collects the reachable
  names, and edge construction retains the minimum weight for each ordered pair. The
  two edge conditions below suffice even with parallel edges and self-loops.\<close>

locale compact_graph =
  fixes n :: nat and A :: "arc list" and source :: nat and names :: "nat list" and C :: "arc list"
  assumes original: "valid_input_graph n A" and source: "source < n"
    and names: "distinct names" "names \<noteq> []" "names ! 0 = source"
    and live: "\<And>i. i < length names \<Longrightarrow> reachable A source (names ! i)"
    and lift_edge: "\<And>i j w. (i,j,w) \<in> set C \<Longrightarrow>
             i < length names \<and> j < length names \<and> (names ! i,names ! j,w) \<in> set A"
    and min_edge: "\<And>i v w. i < length names \<Longrightarrow> (names ! i,v,w) \<in> set A \<Longrightarrow>
             \<exists>j w'. (i,j,w') \<in> set C \<and> names ! j = v \<and> w' \<le> w"
begin

abbreviation "N \<equiv> length names"

lemma lower_walk:
  assumes "is_arc_walk A x p y" "x = names ! i" "i < N"
  shows "\<exists>j q. j < N \<and> names ! j = y \<and> is_arc_walk C i q j \<and> walk_weight q \<le> walk_weight p"
  using assms
proof (induction p arbitrary: i x)
  case Nil then show ?case by (intro exI[of _ i] exI[of _ "[]"]) simp
next
  case (Cons e p)
  obtain a v w where e: "e = (a,v,w)" by (cases e)
  have step: "(names ! i,v,w) \<in> set A" "is_arc_walk A v p y" using Cons.prems by (auto simp: e)
  obtain k w' where h: "(i,k,w') \<in> set C" "names ! k = v" "w' \<le> w"
    using min_edge[OF Cons.prems(3) step(1)] by blast
  have k: "k < N" using lift_edge[OF h(1)] by simp
  obtain j q where q: "j < N" "names ! j = y" "is_arc_walk C k q j" "walk_weight q \<le> walk_weight p"
    using Cons.IH[OF step(2) h(2)[symmetric] k] by blast
  show ?case using q h by (intro exI[of _ j] exI[of _ "(i,k,w') # q"]) (auto simp: e weight_Cons)
qed

lemma name_unique: "i < N \<Longrightarrow> j < N \<Longrightarrow> names ! i = names ! j \<Longrightarrow> i = j"
  using names(1) by (simp add: nth_eq_iff_index_eq)

lemma reach_name:
  assumes "reachable A source v"
  shows "\<exists>j<N. names ! j = v \<and> reachable C 0 j"
proof -
  obtain p where p: "is_arc_walk A source p v" using assms unfolding reachable_def by blast
  have z: "0 < N" using names(2) by simp
  show ?thesis using lower_walk[OF p names(3)[symmetric] z] unfolding reachable_def by blast
qed

lemma all_compact_reachable: "i < N \<Longrightarrow> reachable C 0 i"
  using reach_name live name_unique by metis

definition restore :: "shortest_path_result \<Rightarrow> shortest_path_result" where
  "restore r = (case r of Distances ds \<Rightarrow>
     Distances (map (\<lambda>v. Option.bind (map_of (zip names [0..<N]) v) ((!) ds)) [0..<n])
    | Negative_Cycle \<Rightarrow> Negative_Cycle | Overflow \<Rightarrow> Overflow)"

end

subsection \<open>Depth-first search\<close>

datatype dfs_event = Discover nat | Finish nat
type_synonym dfs_state = "dfs_event list \<times> nat list \<times> nat list"

fun discoveries where
  "discoveries [] = {}"
| "discoveries (Discover v # xs) = insert v (discoveries xs)"
| "discoveries (Finish v # xs) = discoveries xs"

fun finishes where
  "finishes [] = []"
| "finishes (Discover v # xs) = finishes xs"
| "finishes (Finish v # xs) = v # finishes xs"

lemma dfs_events [simp]:
  "discoveries (map Discover vs @ xs) = set vs \<union> discoveries xs"
  "finishes (map Discover vs @ xs) = finishes xs"
  by (induction vs) auto

locale dfs_data =
  fixes n :: nat and es :: "arc list" and source :: nat
begin

definition heads :: "nat \<Rightarrow> nat list" where
  "heads u = map (\<lambda>(_,v,_). v) (filter (\<lambda>(x,_,_). x = u) es)"

definition dfs_start :: dfs_state where
  "dfs_start = (map Discover (heads source) @ [Finish source], [source], [])"

fun dfs_step :: "dfs_state \<Rightarrow> dfs_state" where
  "dfs_step (Discover v # xs, seen, ord) =
     (if v \<in> set seen then (xs,seen,ord)
      else (map Discover (heads v) @ Finish v # xs, v # seen, ord))"
| "dfs_step (Finish v # xs, seen, ord) = (xs,seen,v # ord)"
| "dfs_step ([],seen,ord) = ([],seen,ord)"

definition dfs where "dfs = while_option (\<lambda>s. fst s \<noteq> []) dfs_step dfs_start"

end

locale input_graph = dfs_data +
  assumes wf: "valid_input_graph n es" and valid: "source < n"
begin

lemma head_iff: "v \<in> set (heads u) \<longleftrightarrow> (\<exists>w. (u,v,w) \<in> set es)"
  by (auto simp: heads_def image_iff split: prod.splits)

lemma head_valid: "v \<in> set (heads u) \<Longrightarrow> v < n"
  using wf unfolding head_iff valid_input_graph_def by fastforce

lemma live_head: "reachable es x u \<Longrightarrow> v \<in> set (heads u) \<Longrightarrow> reachable es x v"
  unfolding reachable_def head_iff using walk_snoc_arc by blast

definition dfs_inv :: "dfs_state \<Rightarrow> bool" where
  "dfs_inv s \<longleftrightarrow> (case s of (xs,seen,ord) \<Rightarrow>
     distinct seen \<and> seen \<noteq> [] \<and> last seen = source \<and> source \<in> set seen
     \<and> (\<forall>v \<in> set seen \<union> discoveries xs. reachable es source v \<and> v < n)
     \<and> (\<forall>u\<in>set seen. set (heads u) \<subseteq> set seen \<union> discoveries xs)
     \<and> distinct (ord @ finishes xs) \<and> set (ord @ finishes xs) = set seen)"

lemma dfs_initial: "dfs_inv dfs_start"
proof -
  have r: "reachable es source source" unfolding reachable_def by (intro exI[of _ "[]"]) simp
  show ?thesis using r valid live_head[OF r] head_valid by (auto simp: dfs_inv_def dfs_start_def)
qed

lemma dfs_step_inv:
  assumes I: "dfs_inv s"
  shows "dfs_inv (dfs_step s)"
proof -
  obtain xs seen ord where s: "s = (xs,seen,ord)" by (cases s)
  show ?thesis
  proof (cases xs)
    case Nil then show ?thesis using I by (simp add: s)
  next
    case (Cons ev tl)
    show ?thesis using I unfolding s Cons by (cases ev)
      (auto simp: dfs_inv_def subset_iff split: if_splits intro: live_head head_valid)
  qed
qed

text \<open>Each as-yet undiscovered vertex pays for its outgoing discovery events and
  its finish event. Each event processed decreases the remaining work by at least one.\<close>

definition dfs_fuel :: "dfs_state \<Rightarrow> nat" where
  "dfs_fuel s = (case s of (xs, seen, ord) \<Rightarrow>
     length xs + (\<Sum>v\<in>{..<n} - set seen. Suc (length (heads v))))"

lemma dfs_progress:
  assumes "dfs_inv s" "fst s \<noteq> []"
  shows "dfs_fuel (dfs_step s) < dfs_fuel s"
proof -
  obtain ev xs seen ord where s: "s = (ev # xs,seen,ord)"
    using assms(2) by (cases s; cases "fst s") auto
  show ?thesis
  proof (cases ev)
    case (Finish v) then show ?thesis by (simp add: s dfs_fuel_def)
  next
    case (Discover v)
    show ?thesis
    proof (cases "v \<in> set seen")
      case True then show ?thesis by (simp add: s Discover dfs_fuel_def)
    next
      case False
      have v: "v \<in> {..<n} - set seen" using False assms(1) by (simp add: dfs_inv_def s Discover)
      have eq: "{..<n} - insert v (set seen) = ({..<n} - set seen) - {v}" by blast
      have sum: "(\<Sum>u\<in>{..<n} - set seen. Suc (length (heads u))) =
        Suc (length (heads v)) + (\<Sum>u\<in>({..<n} - set seen) - {v}. Suc (length (heads u)))"
        by (rule sum.remove) (use v in auto)
      show ?thesis using False sum by (simp add: s Discover dfs_fuel_def eq)
    qed
  qed
qed

lemma dfs_final:
  obtains seen ord where "dfs = Some ([],seen,ord)" "dfs_inv ([],seen,ord)"
proof -
  let ?g = "\<lambda>s::dfs_state. fst s \<noteq> []"
  have wf: "wf {(t,s). (dfs_inv s \<and> ?g s) \<and> t = dfs_step s}"
    by (rule wf_subset[OF wf_measure[of dfs_fuel]]) (auto intro!: dfs_progress)
  obtain s where run: "while_option ?g dfs_step dfs_start = Some s"
    using wf_while_option_Some[OF wf _ dfs_initial] dfs_step_inv by blast
  have I: "dfs_inv s" using while_option_rule[of dfs_inv ?g dfs_step] run dfs_initial dfs_step_inv by blast
  have "fst s = []" using while_option_stop[OF run] by simp
  then show thesis using I run that by (cases s) (auto simp: dfs_def)
qed

lemma dfs_reachable:
  assumes I: "dfs_inv ([],seen,ord)"
  shows "distinct seen" "distinct ord" "set ord = set seen" "seen \<noteq> []" "last seen = source"
    "set seen = {v. reachable es source v}"
proof -
  show "distinct seen" "distinct ord" "set ord = set seen" "seen \<noteq> []" "last seen = source"
    using I by (simp_all add: dfs_inv_def)
  have live: "\<And>v. v \<in> set seen \<Longrightarrow> reachable es source v" and src: "source \<in> set seen"
    and closed: "\<And>u v w. u \<in> set seen \<Longrightarrow> (u,v,w) \<in> set es \<Longrightarrow> v \<in> set seen"
    using I by (auto simp: dfs_inv_def subset_iff head_iff)
  have ends: "v \<in> set seen" if "is_arc_walk es u p v" "u \<in> set seen" for u p v
    using that
  proof (induction p arbitrary: u)
    case Nil then show ?case by simp
  next
    case (Cons e p)
    obtain a b w where e: "e = (a,b,w)" by (cases e)
    have step: "(u,b,w) \<in> set es" "is_arc_walk es b p v" using Cons.prems(1) by (auto simp: e)
    show ?case by (rule Cons.IH[OF step(2) closed[OF Cons.prems(2) step(1)]])
  qed
  show "set seen = {v. reachable es source v}" using live src ends unfolding reachable_def by blast
qed

end

subsection \<open>From the input edge list to compact rows\<close>

definition compact_id where "compact_id ns v = the (map_of (zip ns [0..<length ns]) v)"

lemma compact_id_nth:
  assumes "distinct ns" "i < length ns"
  shows "compact_id ns (ns ! i) = i"
  using map_of_zip_nth[of ns "[0..<length ns]" i] assms by (simp add: compact_id_def)

lemma compact_id_member:
  assumes "distinct ns" "v \<in> set ns"
  shows "compact_id ns v < length ns" "ns ! compact_id ns v = v"
proof -
  obtain i where i: "i < length ns" "ns ! i = v" using assms(2) by (auto simp: in_set_conv_nth)
  show "compact_id ns v < length ns" "ns ! compact_id ns v = v"
    using compact_id_nth[OF assms(1) i(1)] i by simp_all
qed

context input_graph
begin

definition weights_between where
  "weights_between u v = image (\<lambda>(_,_,w). w) {e \<in> set es. fst e = u \<and> fst (snd e) = v}"

lemma weights_between_iff: "w \<in> weights_between u v \<longleftrightarrow> (u,v,w) \<in> set es"
  by (auto simp: weights_between_def image_iff)

definition records :: "nat list \<Rightarrow> arc list" where
  "records ns = concat (map (\<lambda>i. map (\<lambda>v. (i, compact_id ns v, Min (weights_between (ns ! i) v)))
                      (rev (remdups (rev (heads (ns ! i)))))) [0..<length ns])"

lemma record_iff: "(i,j,w) \<in> set (records ns) \<longleftrightarrow>
    i < length ns \<and> (\<exists>v\<in>set (heads (ns ! i)). j = compact_id ns v \<and> w = Min (weights_between (ns ! i) v))"
  by (auto simp: records_def)

lemma least_edge:
  assumes "v \<in> set (heads u)"
  shows "(u,v,Min (weights_between u v)) \<in> set es"
    "(u,v,w) \<in> set es \<Longrightarrow> Min (weights_between u v) \<le> w"
proof -
  have f: "finite (weights_between u v)" by (simp add: weights_between_def)
  have ne: "weights_between u v \<noteq> {}" using assms unfolding head_iff by (metis weights_between_iff empty_iff)
  show "(u,v,Min (weights_between u v)) \<in> set es" using Min_in[OF f ne] unfolding weights_between_iff .
  show "(u,v,w) \<in> set es \<Longrightarrow> Min (weights_between u v) \<le> w" by (rule Min_le[OF f]) (simp add: weights_between_iff)
qed

lemma records_rep:
  assumes distinct: "distinct ns" and nz: "ns \<noteq> []" "ns ! 0 = source"
    and live: "set ns = {v. reachable es source v}"
  shows "compact_graph n es source ns (records ns)"
proof -
  have closed: "v \<in> set ns" if "i < length ns" "v \<in> set (heads (ns ! i))" for v i
    using live_head[of source "ns ! i" v] nth_mem[OF that(1)] live that(2) by blast
  show ?thesis
  proof unfold_locales
    show "valid_input_graph n es" "source < n" by (rule wf, rule valid)
    show "distinct ns" "ns \<noteq> []" "ns ! 0 = source" by (rule distinct, rule nz(1), rule nz(2))
    show "\<And>i. i < length ns \<Longrightarrow> reachable es source (ns ! i)" using live nth_mem by blast
    show "i < length ns \<and> j < length ns \<and> (ns ! i, ns ! j,w) \<in> set es"
      if rec: "(i,j,w) \<in> set (records ns)" for i j w
    proof -
      obtain v where h: "i < length ns" "v \<in> set (heads (ns ! i))" "j = compact_id ns v" "w = Min (weights_between (ns ! i) v)"
        using rec by (auto simp: record_iff)
      show ?thesis using compact_id_member[OF distinct closed[OF h(1,2)]] h least_edge(1)[OF h(2)] by simp
    qed
    show "\<exists>j w'. (i,j,w') \<in> set (records ns) \<and> ns ! j = v \<and> w' \<le> w"
      if i: "i < length ns" and e: "(ns ! i,v,w) \<in> set es" for i v w
    proof -
      have h: "v \<in> set (heads (ns ! i))" using e by (auto simp: head_iff)
      have rec: "(i,compact_id ns v,Min (weights_between (ns ! i) v)) \<in> set (records ns)"
        using i h by (auto simp: record_iff)
      show ?thesis using rec compact_id_member(2)[OF distinct closed[OF i h]] least_edge(2)[OF h e] by blast
    qed
  qed
qed

lemma record_keys:
  assumes "distinct ns" "set ns = {v. reachable es source v}"
  shows "distinct (map (\<lambda>(u,v,w). (u,v)) (records ns))"
proof -
  have closed: "v \<in> set ns" if "i < length ns" "v \<in> set (heads (ns ! i))" for v i
    using live_head[of source "ns ! i" v] nth_mem[OF that(1)] assms(2) that(2) by blast
  have inj: "inj_on (compact_id ns) (set (heads (ns ! i)))" if i: "i < length ns" for i
    by (rule inj_onI) (metis compact_id_member(2)[OF assms(1)] closed[OF i])
  let ?vs = "\<lambda>i. rev (remdups (rev (heads (ns ! i))))"
  let ?row = "\<lambda>i. map (\<lambda>v. (i, compact_id ns v)) (?vs i)"
  have eq: "map (\<lambda>(u,v,w). (u,v)) (records ns) = concat (map ?row [0..<length ns])"
    by (simp add: records_def map_concat comp_def)
  show ?thesis unfolding eq
  proof (rule distinct_flat_rows)
    show "distinct [0..<length ns]" by simp
    fix i assume "i \<in> set [0..<length ns]"
    then have I: "inj_on (compact_id ns) (set (?vs i))" using inj[of i] by simp
    show "distinct (?row i)" using I by (simp add: distinct_map inj_on_def)
  next
    fix i j :: nat assume "i \<noteq> j"
    then show "set (?row i) \<inter> set (?row j) = {}" by auto
  qed
qed

end

locale adjacency =
  fixes N :: nat and key other :: "nat list"
  assumes lens: "length other = length key"
    and kr: "\<And>i. i < length key \<Longrightarrow> key ! i < N"
    and vr: "\<And>i. i < length key \<Longrightarrow> other ! i < N"
begin
abbreviation "rows \<equiv> edge_rows N key"
abbreviation "ids \<equiv> concat rows"
abbreviation "st \<equiv> offsets rows"
abbreviation "dest \<equiv> map ((!) other) ids"

lemma id_len: "length ids = length key" by (rule edge_ids(2)[OF kr])
lemma id_range: "e < length ids \<Longrightarrow> ids ! e < length key"
  using nth_mem[of _ ids] edge_ids(1)[OF kr] by auto
lemma layout: "length st = Suc N" "st ! 0 = 0" "sorted st" "st ! N = length dest" "length ids = length dest"
  using offsets_properties[of rows] by (simp_all add: edge_rows_def)
lemma heads: "e < length dest \<Longrightarrow> dest ! e < N \<and> ids ! e < length key"
  using id_range vr by simp
lemma member: "u < N \<Longrightarrow> e \<in> set (out_edges st u) \<Longrightarrow> key ! (ids ! e) = u \<and> other ! (ids ! e) = dest ! e"
proof -
  assume u: "u < N" and e: "e \<in> set (out_edges st u)"
  have v: "ids ! e \<in> image ((!) ids) (set (out_edges st u))" using e by blast
  have key: "key ! (ids ! e) = u" using v row_member[OF u, of key] by simp
  have csr: "csr N st dest (replicate (length ids) 0)" unfolding csr_def using layout(1-4) heads by (simp only: length_replicate length_map) blast
  have idx: "e < length dest" by (rule out_edges_bound[OF csr u e])
  show ?thesis using idx key by simp
qed
lemma covers: "i < length key \<Longrightarrow> \<exists>e\<in>set (out_edges st (key ! i)). ids ! e = i"
proof -
  assume i: "i < length key"
  have "i \<in> image ((!) ids) (set (out_edges st (key ! i)))"
    unfolding row_member[OF kr[OF i], of key] using i by simp
  then show ?thesis by blast
qed
end

abbreviation tails :: "arc list \<Rightarrow> nat list" where "tails cs \<equiv> map fst cs"
abbreviation targets :: "arc list \<Rightarrow> nat list" where "targets cs \<equiv> map (fst \<circ> snd) cs"
abbreviation weights :: "arc list \<Rightarrow> int list" where "weights cs \<equiv> map (snd \<circ> snd) cs"

end
