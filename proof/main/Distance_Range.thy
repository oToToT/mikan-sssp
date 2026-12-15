section \<open>The range of the returned distances\<close>
theory Distance_Range
  imports "Mikan_LLVM_Run.Witness_ABI" "Mikan_Math.Dijkstra_Model"
begin

text \<open>When no reachable cycle is negative, a shortest distance is the weight of a walk with
  fewer than n arcs. Its magnitude is therefore at most n-1 times \<open>mag A\<close>, the largest
  endpoint or absolute weight. On the inputs of the native library, where n + \<open>mag A\<close> is
  below 2^32, this product is below 2^62. So every returned distance fits a signed 64-bit
  integer, which is what the C interface hands back.\<close>

lemma walk_weight_mag:
  "is_arc_walk A x p y \<Longrightarrow> \<bar>walk_weight p\<bar> \<le> int (length p * mag A)"
proof (induction p arbitrary: x)
  case Nil
  then show ?case by (simp add: walk_weight_def)
next
  case (Cons e p)
  obtain a b c where e: "e = (a,b,c)" by (cases e)
  have arc: "(a,b,c) \<in> set A" and rest: "is_arc_walk A b p y"
    using Cons.prems unfolding e by auto
  have "mag (a,b,c) \<le> mag A" by (rule mag_list_elem[OF arc])
  then have "nat \<bar>c\<bar> \<le> mag A" by simp
  then have c: "\<bar>c\<bar> \<le> int (mag A)" by linarith
  have tail: "\<bar>walk_weight p\<bar> \<le> int (length p * mag A)" by (rule Cons.IH[OF rest])
  have w: "walk_weight (e # p) = c + walk_weight p" by (simp add: e walk_weight_def)
  have len: "int (length (e # p) * mag A) = int (mag A) + int (length p * mag A)" by simp
  have "\<bar>c + walk_weight p\<bar> \<le> \<bar>c\<bar> + \<bar>walk_weight p\<bar>" by (rule abs_triangle_ineq)
  then show ?case unfolding w len using c tail by linarith
qed

theorem distance_mag:
  assumes ok: "correct_shortest_paths n A s (Distances ds)" and v: "valid_input n A s"
    and d: "Some d \<in> set ds"
  shows "\<bar>d\<bar> \<le> int ((n - 1) * mag A)"
proof -
  obtain u where u: "u < length ds" "ds ! u = Some d" using d by (auto simp: in_set_conv_nth)
  have nocycle: "\<not> reachable_negative_cycle A s"
    and label: "correct_distance_label A s u (ds ! u)"
    using ok u(1) unfolding correct_shortest_paths_def by auto
  obtain p where p: "is_arc_walk A s p u" "walk_weight p = d"
    and least: "\<And>q. is_arc_walk A s q u \<Longrightarrow> d \<le> walk_weight q"
    using label u(2) unfolding correct_distance_label_def is_shortest_distance_def by auto
  have s: "s < n" and heads: "\<forall>(a,b,c) \<in> set A. b < n"
    using v unfolding valid_input_def list_all_iff by auto
  have nn: "\<forall>z q. SSSP_Spec.reachable A s z \<longrightarrow> is_arc_walk A z q z \<longrightarrow> 0 \<le> walk_weight q"
    using nocycle unfolding reachable_negative_cycle_def by (auto simp: not_less)
  obtain q where q: "is_arc_walk A s q u" "length q < n" "walk_weight q \<le> walk_weight p"
    using short_walk_le[OF p(1) s heads nn] by blast
  have eq: "walk_weight q = d" using least[OF q(1)] q(3) p(2) by simp
  have "length q * mag A \<le> (n - 1) * mag A" using q(2) by (intro mult_le_mono1) simp
  then have "int (length q * mag A) \<le> int ((n - 1) * mag A)" by (simp only: of_nat_le_iff)
  then show ?thesis using walk_weight_mag[OF q(1)] eq by linarith
qed

lemma product_below:
  assumes sum: "x + y < (2::nat)^32"
  shows "x * y < 2^62"
proof -
  let ?x = "int x" and ?y = "int y"
  have sq: "(?x + ?y)^2 = (?x - ?y)^2 + 4 * (?x * ?y)" by (simp add: power2_eq_square algebra_simps)
  have "int (x + y) < int (2^32)" using sum by (simp only: of_nat_less_iff)
  then have "?x + ?y < 2^32" by simp
  then have "(?x + ?y)^2 < (2^32)^2" by (rule power_strict_mono) simp_all
  then have "4 * (?x * ?y) < (2^32)^2" unfolding sq using zero_le_power2[of "?x - ?y"] by linarith
  then have "int (x * y) < int (2^62)" by simp
  then show ?thesis by (simp only: of_nat_less_iff)
qed

theorem input32_distance:
  assumes size: "input32 n A s" and ok: "correct_shortest_paths n A s (Distances ds)"
    and v: "valid_input n A s" and d: "Some d \<in> set ds"
  shows "\<bar>d\<bar> < 2^62"
proof -
  have "n + mag A < 2^32" using size unfolding input32_def ram_size_def by linarith
  then have "n * mag A < 2^62" by (rule product_below)
  moreover have "(n - 1) * mag A \<le> n * mag A" by (intro mult_le_mono1) simp
  ultimately have "(n - 1) * mag A < 2^62" by linarith
  then have "int ((n - 1) * mag A) < int (2^62)" by (simp only: of_nat_less_iff)
  then have "int ((n - 1) * mag A) < 2^62" by simp
  then show ?thesis using distance_mag[OF ok v d] by linarith
qed

text \<open>The same bound, read off the answer of the public program.\<close>

theorem witness_distance_range:
  assumes size: "input32 n A s" and c: "witness_contract n A s x"
  shows "\<forall>ds d. wpub_observe (fst x) = Some (Distances ds) \<longrightarrow> Some d \<in> set ds \<longrightarrow>
    \<bar>d\<bar> < 2^62"
proof (intro allI impI)
  fix ds d
  assume obs: "wpub_observe (fst x) = Some (Distances ds)" and d: "Some d \<in> set ds"
  obtain z out where x: "x = (z, out)" by (cases x)
  have pub: "public_contract n A s z" using c unfolding x witness_contract_def by simp
  have v: "valid_input n A s"
  proof (rule ccontr)
    assume "\<not> valid_input n A s"
    then have "wpub_observe z = None" using pub unfolding public_contract_def by simp
    then show False using obs unfolding x by simp
  qed
  have ok: "correct_shortest_paths n A s (Distances ds)"
    using pub v obs unfolding x public_contract_def by auto
  show "\<bar>d\<bar> < 2^62" by (rule input32_distance[OF size ok v d])
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms distance_mag input32_distance witness_distance_range})
  then () else error "Oracle in the distance range"\<close>

end
