section \<open>Sizes and bit lengths after compaction\<close>
theory Input_Size
  imports "Mikan_Adaptive.Staged_Public" "Mikan_Band.Band_Bill"
begin

lemma bits_le: "bits x \<le> x"
proof (induction x rule: less_induct)
  case (less x)
  show ?case
  proof (cases "x = 0")
    case False
    have "bits (x div 2) \<le> x div 2" using less.IH[of "x div 2"] False by simp
    then show ?thesis using False by (simp add: bits_pos)
  qed simp
qed

lemma two_power_bits: "0 < x \<Longrightarrow> 2 ^ bits x \<le> 2 * x"
proof -
  assume x: "0 < x"
  obtain k where k: "bits x = Suc k" using bits_pos[OF x] by blast
  show ?thesis using two_power_bits_le[OF x] by (simp add: k)
qed

lemma band_levels_pow: "band_levels v = 2 ^ (8 * band_bits v)"
  by (simp add: band_levels_def power_mult[symmetric] mult.commute)

lemma bits_le_of_less: "z < 2 ^ k \<Longrightarrow> bits z \<le> k"
proof (cases "z = 0")
  case False
  assume zk: "z < 2 ^ k"
  have "(2::nat) ^ (bits z - 1) < 2 ^ k" using two_power_bits_le[of z] False zk by linarith
  then have "bits z - 1 < k" using power_less_imp_less_exp[of 2 "bits z - 1" k] by simp
  then show ?thesis using False by (simp add: bits_pos)
qed simp

lemma bits_mult: "bits (x * y) \<le> bits x + bits y"
proof -
  have "x * y < 2 ^ bits x * 2 ^ bits y"
  proof (cases "x = 0 \<or> y = 0")
    case True then show ?thesis by auto
  next
    case False
    then show ?thesis using less_two_power_bits[of x] less_two_power_bits[of y] by (intro mult_strict_mono) simp_all
  qed
  then show ?thesis by (intro bits_le_of_less) (simp add: power_add)
qed

lemma band_bits_ge: "bits (bits v - 1) \<le> 8 * band_bits v"
proof -
  have "bits (bits v - 1) - 1 < 8 * band_bits v" unfolding band_bits_def by (rule lt_mult_suc_div) simp
  then show ?thesis by arith
qed

lemma band_levels_le: "band_levels v \<le> 256 * Suc (bits v)"
proof -
  let ?x = "bits v - 1"
  let ?k = "bits ?x"
  have e: "8 * band_bits v \<le> 8 + (?k - 1)"
    using div_mult_mod_eq[of "?k - 1" 8] unfolding band_bits_def mult_Suc_right by linarith
  have L: "band_levels v = 2 ^ (8 * band_bits v)" by (simp add: band_levels_def power_mult[symmetric] mult.commute)
  show ?thesis
  proof (cases "?k = 0")
    case True
    then have "band_bits v = 1" by (simp add: band_bits_def)
    then show ?thesis using L by simp
  next
    case False
    then have x0: "0 < ?x" by (cases "?x = 0") auto
    have "band_levels v \<le> 2 ^ (8 + (?k - 1))" unfolding L by (rule power_increasing[OF e]) simp
    also have "\<dots> = 256 * 2 ^ (?k - 1)" by (simp add: power_add)
    also have "\<dots> \<le> 256 * ?x" using two_power_bits_le[OF x0] by simp
    also have "\<dots> \<le> 256 * Suc (bits v)" by simp
    finally show ?thesis .
  qed
qed

lemma bits_le_levels: "bits v \<le> band_levels v"
proof -
  let ?k = "bits (bits v - 1)"
  have "?k - 1 < 8 * band_bits v" unfolding band_bits_def by (rule lt_mult_suc_div) simp
  then have k: "?k \<le> 8 * band_bits v" by arith
  have "bits v - 1 < 2^?k" by (rule less_two_power_bits)
  then have "bits v \<le> 2^?k" by arith
  also have "\<dots> \<le> 2^(8 * band_bits v)" by (rule power_increasing) (use k in simp_all)
  also have "\<dots> = band_levels v" by (simp add: band_levels_def power_mult[symmetric] mult.commute)
  finally show ?thesis .
qed

lemma length_concat_rows: "length (concat (edge_rows N keys)) \<le> length keys"
proof -
  have sub: "set (concat (edge_rows N keys)) \<subseteq> {..<length keys}"
    by (auto simp: edge_rows_def edge_row_def)
  have "card (set (concat (edge_rows N keys))) \<le> card {..<length keys}"
    by (rule card_mono[OF _ sub]) simp
  then show ?thesis by (simp only: distinct_card[OF distinct_edge_ids] card_lessThan)
qed

lemma deg_tele: "sorted st \<Longrightarrow> k < length st \<Longrightarrow> sum_list (map (deg st) [0..<k]) = st ! k - st ! 0"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "st ! 0 \<le> st ! k" "st ! k \<le> st ! Suc k" using Suc.prems by (simp_all add: sorted_nth_mono)
  then show ?case using Suc by (simp add: deg_def out_edges_def)
qed

lemma sum_suc_split: "sum_list (map (\<lambda>u. Suc (f u + g u)) [0..<k]) = k + sum_list (map f [0..<k]) + sum_list (map g [0..<k])"
  by (induction k) auto

lemma walk_into:
  assumes "is_arc_walk es u p v" "u \<noteq> v"
  shows "\<exists>x z. (x, v, z) \<in> set es"
  using assms
proof (induction p arbitrary: u)
  case Nil then show ?case by simp
next
  case (Cons e p)
  obtain a b w where e: "e = (a, b, w)" by (cases e)
  have ab: "(a, b, w) \<in> set es" "is_arc_walk es b p v" using Cons.prems(1) unfolding e by auto
  show ?case
  proof (cases "b = v")
    case True then show ?thesis using ab(1) by blast
  next
    case False then show ?thesis using Cons.IH[OF ab(2) False] by blast
  qed
qed

context unbounded_compaction
begin

abbreviation "rN \<equiv> length ns"
abbreviation "rst \<equiv> row_offsets rN C"
abbreviation "rto \<equiv> row_heads rN C"
abbreviation "rid \<equiv> row_ids rN C"
abbreviation "rraw \<equiv> map ((!) (weights C)) (rid True)"
abbreviation "rW \<equiv> weight_bound C"
abbreviation "rkw \<equiv> bits rN"
abbreviation "rvol \<equiv> sum_list (word_rows.masses rN rst)"
abbreviation "rH \<equiv> Suc (bits rN)"
abbreviation "rT \<equiv> snd (row_certificate rH rH (arcs rN (rst True) (rto True) rraw))"

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT by (rule compact_rows(1))

lemma rvol: "rvol = S.volume" by (rule S.mass_sum)

lemma n_le_vol: "rN \<le> rvol"
proof -
  have "rN = sum (\<lambda>_. 1::nat) S.V" by simp
  also have "\<dots> \<le> S.volume" by (rule sum_mono) (simp add: S.masses_def)
  finally show ?thesis using rvol by simp
qed

lemma len_to: "length (rto out) \<le> length C"
  using length_concat_rows[of rN "if out then tails C else targets C"] by (cases out) (simp_all add: row_heads_def row_ids_def)

lemma vol_le: "rvol \<le> rN + 2 * length C"
proof -
  have d: "sum_list (map (deg (rst out)) [0..<rN]) \<le> length C" for out
  proof -
    have "sum_list (map (deg (rst out)) [0..<rN]) = rst out ! rN - rst out ! 0" by (rule deg_tele) (simp_all add: S.csr)
    also have "\<dots> \<le> rst out ! rN" by simp
    also have "\<dots> = length (rto out)" by (rule S.csr(3))
    finally show ?thesis using len_to[of out] by simp
  qed
  have "rvol = rN + sum_list (map (deg (rst True)) [0..<rN]) + sum_list (map (deg (rst False)) [0..<rN])"
    by (simp only: S.masses_def sum_suc_split)
  then show ?thesis using d[of True] d[of False] by linarith
qed

text \<open>Every compact vertex but the source has an incoming compact arc.\<close>
lemma n_le_arcs: "rN \<le> length C + 1"
proof -
  have sub: "{1..<rN} \<subseteq> set (targets C)"
  proof
    fix i assume i: "i \<in> {1..<rN}"
    obtain p where w: "is_arc_walk C 0 p i" using compact_live[of i] i unfolding reachable_def by auto
    have "0 \<noteq> i" using i by simp
    then obtain x z where "(x, i, z) \<in> set C" using walk_into[OF w] by blast
    then show "i \<in> set (targets C)" by force
  qed
  have "card {1..<rN} \<le> card (set (targets C))" by (rule card_mono[OF _ sub]) simp
  also have "\<dots> \<le> length (targets C)" by (rule card_length)
  finally show ?thesis by simp
qed

lemma cg: "compact_graph n (erase_weights A) source ns (records ns)" by (rule records_rep[OF ns reached])

lemma wb_le: "weight_bound C \<le> weight_bound A"
proof -
  interpret D: compact_graph n "erase_weights A" source ns "records ns" by (rule cg)
  have sub: "set (weights C) \<subseteq> set (weights A)"
  proof
    fix z assume "z \<in> set (weights C)"
    then obtain i j where e: "(i, j, z) \<in> set C" by auto
    obtain x where x: "(i, j, x) \<in> set (records ns)" and z: "z = least_weight A (ns ! i) (ns ! j)" using e arc_rep by blast
    obtain w' where "(ns ! i, ns ! j, w') \<in> set A" using D.lift_edge[OF x] by (auto simp: erased_edge)
    then have "(ns ! i, ns ! j, z) \<in> set A" unfolding z by (rule minimum_arc(1))
    then show "z \<in> set (weights A)" by force
  qed
  have sub2: "set (map (\<lambda>z. nat (- z)) (weights C)) \<subseteq> set (map (\<lambda>z. nat (- z)) (weights A))"
    using image_mono[OF sub, of "\<lambda>z. nat (- z)"] by (simp only: set_map)
  show ?thesis unfolding weight_bound_def by (rule Max_mono[OF insert_mono[OF sub2]]) simp_all
qed

text \<open>Each distinct endpoint pair in the compact graph comes from an
  original arc. Even for a multigraph, at most \<open>n*n\<close> such pairs remain.\<close>

lemma compact_vertex_count: "rN \<le> n"
proof -
  obtain seen ord where I: "dfs_inv ([],seen,ord)" by (rule dfs_final)
  have subset: "set ns \<subseteq> {..<n}" using dfs_reachable(6)[OF I] reached I
    by (auto simp: dfs_inv_def)
  have "rN = card (set ns)" by (rule distinct_card[OF ns(1), symmetric])
  also have "\<dots> \<le> card {..<n}" by (rule card_mono[OF _ subset]) simp
  finally show ?thesis by simp
qed

lemma compact_arc_count: "length C \<le> min (length A) (n*n)"
proof -
  interpret G: compact_graph n "erase_weights A" source ns "records ns" by (rule cg)
  let ?keys = "map (\<lambda>(u,v,w). (u,v)) (records ns)"
  let ?input = "map (\<lambda>(u,v,w). (compact_id ns u,compact_id ns v)) A"
  have len: "length C = card (set ?keys)"
    using distinct_card[OF record_keys[OF ns(1) reached]] by (simp add: weighted_records_def)
  have subset: "set ?keys \<subseteq> set ?input \<inter> ({..<n} \<times> {..<n})"
  proof
    fix uv assume "uv \<in> set ?keys"
    then obtain i j x where rec: "(i,j,x) \<in> set (records ns)" "uv = (i,j)" by auto
    obtain z where a: "(ns!i,ns!j,z) \<in> set A" and ij: "i < rN" "j < rN"
      using G.lift_edge[OF rec(1)] by (auto simp: erased_edge)
    have "uv \<in> set ?input"
      using a compact_id_nth[OF ns(1) ij(1)] compact_id_nth[OF ns(1) ij(2)] rec(2)
      by (auto simp: image_iff intro!: bexI[of _ "(ns!i,ns!j,z)"])
    then show "uv \<in> set ?input \<inter> ({..<n} \<times> {..<n})"
      using less_le_trans[OF ij(1) compact_vertex_count] less_le_trans[OF ij(2) compact_vertex_count]
      by (simp add: rec(2))
  qed
  have "card (set ?keys) \<le> card (set ?input)"
    by (rule card_mono[OF _ subset_trans[OF subset Int_lower1]]) simp
  also have "\<dots> \<le> length A" using card_length[of ?input] by simp
  finally have small: "length C \<le> length A" by (simp only: len)
  have "card (set ?keys) \<le> card ({..<n} \<times> {..<n})"
    by (rule card_mono[OF _ subset_trans[OF subset Int_lower2]]) simp
  then show ?thesis using small by (simp add: len)
qed

lemma compact_volume_count: "rvol \<le> 3 * min (length A) (n*n) + 1"
  using vol_le n_le_arcs compact_arc_count by linarith

end

context word_rows
begin

abbreviation "region_mass \<equiv> sum ((!) masses)"

lemma deep_region_mass:
  assumes dis: "distinct vs" and sub: "set vs \<subseteq> V"
  shows "sum_list (map ((!) masses) vs) \<le> volume" "length vs \<le> N"
proof -
  show "sum_list (map ((!) masses) vs) \<le> volume"
    unfolding sum_list_distinct_conv_sum_set[OF dis]
    by (rule sum_mono2[OF _ sub]) simp_all
  show "length vs \<le> N" using card_mono[OF _ sub] distinct_card[OF dis] by simp
qed

end

end
