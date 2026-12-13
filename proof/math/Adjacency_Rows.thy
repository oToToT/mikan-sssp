section \<open>Compressed sparse rows\<close>
theory Adjacency_Rows
  imports "Mikan_Spec.SSSP_Spec"
begin

text \<open>
  A graph in compressed sparse rows: the edges of vertex \<open>u\<close> are \<open>[st ! u, st ! (u + 1))\<close>,
  with heads \<open>to\<close> and weights \<open>w\<close>. This is the compacted graph of \<open>src/mikan.cpp\<close>, whose out-edges of a vertex are consecutive edge ids.
\<close>

definition csr :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool" where
  "csr n st to w \<longleftrightarrow> length st = Suc n \<and> st ! 0 = 0 \<and> sorted st \<and> st ! n = length to
     \<and> length w = length to \<and> (\<forall>e<length to. to ! e < n)"

definition out_edges :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "out_edges st u = [st ! u..<st ! Suc u]"

definition arcs :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> arc list" where
  "arcs n st to w = concat (map (\<lambda>u. map (\<lambda>e. (u, to ! e, w ! e)) (out_edges st u)) [0..<n])"

lemma in_arcs:
  "(a, b, c) \<in> set (arcs n st to w) \<longleftrightarrow> (\<exists>e. a < n \<and> e \<in> set (out_edges st a) \<and> b = to ! e \<and> c = w ! e)"
  unfolding arcs_def by auto

lemma walk_snoc_arc: "is_arc_walk A u p v \<Longrightarrow> (v, x, c) \<in> set A \<Longrightarrow> is_arc_walk A u (p @ [(v, x, c)]) x"
  by (induction p arbitrary: u) auto

lemma weight_snoc: "walk_weight (p @ [(v, x, c)]) = walk_weight p + c"
  by (simp add: walk_weight_def)

definition deg :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "deg st u = length (out_edges st u)"

lemma out_edges_bound:
  assumes "csr n st to w" "u < n" "e \<in> set (out_edges st u)"
  shows "e < length to"
proof -
  have c: "sorted st" "length st = Suc n" "st ! n = length to"
    using assms(1) unfolding csr_def by auto
  have "st ! Suc u \<le> st ! n"
    using assms(2) c by (intro sorted_nth_mono) auto
  then show ?thesis
    using assms(3) c(3) unfolding out_edges_def by auto
qed

lemma deg_sum_all:
  assumes "csr n st to w"
  shows "sum_list (map (deg st) [0..<n]) = length to"
proof -
  have "sum_list (map (deg st) [0..<k]) = st ! k" if "k \<le> n" for k
    using that
  proof (induction k)
    case 0
    then show ?case using assms unfolding csr_def by simp
  next
    case (Suc k)
    have c: "sorted st" "length st = Suc n"
      using assms unfolding csr_def by auto
    have "st ! k \<le> st ! Suc k"
      using Suc.prems c by (intro sorted_nth_mono) auto
    then show ?case
      using Suc by (simp add: deg_def out_edges_def)
  qed
  then show ?thesis
    using assms unfolding csr_def by simp
qed

definition edge_row where
  "edge_row keys u = filter (\<lambda>i. keys ! i = u) [0..<length keys]"

definition edge_rows where
  "edge_rows n keys = map (edge_row keys) [0..<n]"

definition offsets :: "'a list list \<Rightarrow> nat list" where
  "offsets rows = map (\<lambda>i. length (concat (take i rows))) [0..<Suc (length rows)]"

lemma offset_nth:
  "i \<le> length rows \<Longrightarrow> offsets rows ! i = length (concat (take i rows))"
  by (simp del: upt_Suc add: offsets_def)

lemma offsets_properties:
  "length (offsets rows) = Suc (length rows)" "offsets rows ! 0 = 0"
  "sorted (offsets rows)" "offsets rows ! length rows = length (concat rows)"
proof -
  show "length (offsets rows) = Suc (length rows)" "offsets rows ! 0 = 0"
    "offsets rows ! length rows = length (concat rows)" by (simp_all del: upt_Suc add: offsets_def)
  show "sorted (offsets rows)"
    unfolding sorted_iff_nth_Suc
    by (auto simp del: upt_Suc simp: offsets_def take_Suc_conv_app_nth)
qed

lemma row_positions:
  assumes i: "i < length rows"
  shows "map ((!) (concat rows)) (out_edges (offsets rows) i) = rows ! i"
proof -
  define p where "p = concat (take i rows)"
  have decomp: "concat rows = p @ rows ! i @ concat (drop (Suc i) rows)"
    using arg_cong[OF id_take_nth_drop[OF i], of concat] by (simp add: p_def)
  have lo: "offsets rows ! i = length p" using i by (simp add: offset_nth p_def)
  have hi: "offsets rows ! Suc i = length p + length (rows ! i)"
    using i by (simp add: offset_nth take_Suc_conv_app_nth p_def)
  show ?thesis unfolding out_edges_def lo hi
    by (rule nth_equalityI) (simp_all add: decomp nth_append)
qed

lemma distinct_flat_rows:
  assumes "distinct vs" "\<And>i. i \<in> set vs \<Longrightarrow> distinct (row i)"
    "\<And>i j. i \<in> set vs \<Longrightarrow> j \<in> set vs \<Longrightarrow> i \<noteq> j \<Longrightarrow> set (row i) \<inter> set (row j) = {}"
  shows "distinct (concat (map row vs))"
  using assms by (induction vs) (auto simp: disjoint_iff)

lemma distinct_edge_ids: "distinct (concat (edge_rows n keys))"
  unfolding edge_rows_def by (rule distinct_flat_rows) (auto simp: edge_row_def)

lemma edge_ids:
  assumes range: "\<And>i. i < length keys \<Longrightarrow> keys ! i < n"
  shows "set (concat (edge_rows n keys)) = {..<length keys}" "length (concat (edge_rows n keys)) = length keys"
proof -
  have eq: "set (concat (edge_rows n keys)) = {..<length keys}"
    using range by (auto simp: edge_rows_def edge_row_def)
  have "card (set (concat (edge_rows n keys))) = length (concat (edge_rows n keys))" by (rule distinct_card[OF distinct_edge_ids])
  then show "length (concat (edge_rows n keys)) = length keys" using eq by simp
  show "set (concat (edge_rows n keys)) = {..<length keys}" by (rule eq)
qed

lemma row_member:
  assumes "u < n"
  shows "image ((!) (concat (edge_rows n keys))) (set (out_edges (offsets (edge_rows n keys)) u)) =
         {i. i < length keys \<and> keys ! i = u}"
proof -
  have u: "u < length (edge_rows n keys)" using assms by (simp add: edge_rows_def)
  note r = arg_cong[OF row_positions[OF u], of set]
  show ?thesis using r assms by (simp add: edge_rows_def edge_row_def)
qed

end
