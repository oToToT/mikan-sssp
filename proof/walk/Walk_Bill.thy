section \<open>Summing the traversal cost over all levels\<close>
theory Walk_Bill
  imports Traversal_Charge
begin

text \<open>A zero-volume call still reads its length and emits a leaf.
  Reserve sixteen credits per child in the parent. The child count
  bound charges these reserves to the volume at the preceding level.\<close>

lemma traversal_leaf_price:
  fixes v a h :: nat and z :: real
  assumes "real v \<le> z"
  shows "real (2*v+16) \<le> real (Suc h * (a + 144)) * z + 16"
proof -
  have "2 * real v \<le> real (Suc h * (a + 144)) * z"
    by (intro mult_mono assms) (use assms in \<open>simp_all add: distrib_left\<close>)
  then show ?thesis by simp
qed

lemma traversal_subtrees:
  fixes price :: "'a \<Rightarrow> nat" and pot reserve :: "'a \<Rightarrow> real" and rate a :: nat
  assumes each: "\<And>i. i \<in> set xs \<Longrightarrow> real (price i) \<le> real rate * pot i + real a * reserve i + 16"
    and sum: "sum_list (map pot xs) \<le> z"
  shows "real (sum_list (map price xs)) \<le> real rate * z + real a * sum_list (map reserve xs) + 16 * real (length xs)"
proof -
  have eq: "sum_list (map (\<lambda>i. real rate * pot i + real a * reserve i + 16) ys) =
    real rate * sum_list (map pot ys) + real a * sum_list (map reserve ys) + 16 * real (length ys)" for ys
    by (induction ys) (simp_all add: algebra_simps)
  have "real (sum_list (map price xs)) \<le> sum_list (map (\<lambda>i. real rate * pot i + real a * reserve i + 16) xs)"
    unfolding real_sum_list by (rule sum_list_mono[OF each])
  also have "\<dots> \<le> real rate * z + real a * sum_list (map reserve xs) + 16 * real (length xs)"
    unfolding eq by (intro add_right_mono mult_left_mono sum) simp
  finally show ?thesis .
qed

lemma traversal_internal_price:
  fixes v a h q m w :: nat and z r s :: real
  assumes sub: "real q \<le> real (Suc h * (21*a + 144)) * z + real a * s + 16 * real m"
    and len: "m \<le> 4 * v" and v: "real v \<le> z" and drop: "real w + s \<le> 20 * real v + r"
  shows "real ((a + 80)*v + a*w + q) \<le> real (Suc (Suc h) * (21*a + 144)) * z + real a * r + 16"
proof -
  have work: "real (21*a + 144)*real v \<le> real (21*a + 144)*z" by (intro mult_left_mono v) simp
  have extra: "real a * (real w + s) \<le> real a * (20 * real v + r)" by (rule mult_left_mono[OF drop]) simp
  have count: "real m \<le> 4 * real v" using of_nat_mono[OF len, where 'a=real] by simp
  have step: "real (Suc (Suc h) * (21*a + 144)) * z = real (Suc h * (21*a + 144)) * z + real (21*a+144) * z"
    by (simp add: algebra_simps)
  show ?thesis unfolding step using sub work extra count
    by (simp only: of_nat_add of_nat_mult of_nat_numeral distrib_right distrib_left
          mult.assoc mult.left_commute[of "real a" 20]; linarith)
qed

context local_grid_ram
begin

abbreviation "traversal_rate levels \<equiv> Suc levels * (21*expand_rate + 144)"

lemma walk_price_bound:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P e" and e: "1 \<le> e" "e \<le> d"
    and scale: "32*D \<le> d"
  shows "real (walk_price X depth_bits levels (P,e)) \<le>
      real (traversal_rate levels) * Phi L (G.vol P) e + real expand_rate * search_reserve P e + 16"
  using P inv e
proof (induction levels arbitrary: P e rule: less_induct)
  case (less levels)
  note P = less.prems(1)
  have vol: "real (G.vol P) \<le> Phi L (G.vol P) e"
    by (rule Phi_ge[OF _ G.nat_real_cases]) (use G.L_pos less.prems(3) in simp_all)
  show ?case
  proof (cases "walk_stop X depth_bits levels P e")
    case True
    show ?thesis unfolding walk_terminal(3)[OF True less.prems(4)] proof -
      have a: "0 \<le> real expand_rate * search_reserve P e"
        by (intro mult_nonneg_nonneg reserve_nn[OF less.prems(3)]) simp
      show "real (2 * G.vol P + 16) \<le> real (traversal_rate levels) * Phi L (G.vol P) e +
         real expand_rate * search_reserve P e + 16"
        using traversal_leaf_price[OF vol, where h=levels and a="21*expand_rate"] a by linarith
    qed
  next
    case False
    obtain j where j: "levels = Suc j" using False by (cases levels) auto
    have ne: "P \<noteq> {}" using False by (auto simp: G.vol_def)
    have de: "e = d" using False less.prems(4) by simp
    let ?ks = "local_kids P"
    let ?pot = "\<lambda>(K,i). Phi L (G.vol K) (real i)"
    let ?res = "\<lambda>(K,i). search_reserve K i"
    note geom = cap_plan_post[OF P less.prems(2)[unfolded de] scale, unfolded walk_local_tables(1)[OF P subset_refl]]
    have kids: "B.kids_ok P ?ks" using geom by blast
    have each: "real (walk_price X depth_bits j z) \<le> real (traversal_rate j) * ?pot z + real expand_rate * ?res z + 16"
      if hit: "z \<in> set ?ks" for z
    proof -
      obtain Q r where z: "z = (Q,r)" by (cases z) auto
      have facts: "Q \<subseteq> V" "call_inv E c Q r" "1 \<le> r" "r \<le> d"
        using kids hit[unfolded z] P by force+
      show ?thesis unfolding z prod.case by (rule less.IH[OF _ facts]) (simp only: j lessI)
    qed
    have sum: "sum_list (map ?pot ?ks) \<le> Phi L (G.vol P) e" unfolding de by (rule kids[THEN conjunct2, THEN conjunct2])
    have pay: "real (local_work P) + sum_list (map ?res ?ks) \<le> 20 * real (G.vol P) + search_reserve P e"
      unfolding de by (rule local_reserve_step[OF P ne less.prems(2)[unfolded de] scale,
        unfolded walk_local_tables(1)[OF P subset_refl]])
    show ?thesis unfolding j walk_internal(3)[OF False[unfolded j] P]
      by (rule traversal_internal_price[OF _ local_lengths(1)[OF P ne] vol pay],
          rule traversal_subtrees[OF _ sum], rule each, assumption)
  qed
qed

abbreviation "walk_limit depth_bits P \<equiv> 2 * traversal_rate (8 * max depth_bits Gr.tn) * G.vol P + 16"

lemma walk_limit:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
  shows "walk_price X depth_bits (8*depth_bits) (P,d) \<le> walk_limit depth_bits P"
proof -
  have dp: "1 \<le> d" using diam by simp
  note upper = reserve_bound[OF P dp order_refl]
  let ?rate = "traversal_rate (8 * max depth_bits Gr.tn)"
  let ?fee = "traversal_rate (8*depth_bits)"
  have le: "real ?fee \<le> real ?rate" by (simp add: mult_le_mono)
  have phi: "0 \<le> Phi L (G.vol P) d" using Phi_ge[OF _ G.nat_real_cases, of L d "G.vol P"] G.L_pos dp by simp
  have a: "real ?fee * Phi L (G.vol P) d \<le> real ?rate * ((143/128) * real (G.vol P))"
    by (intro mult_mono le upper phi) simp
  have b: "real expand_rate * search_reserve P d \<le> real expand_rate * (5 * real Gr.G0 * real (G.vol P))"
    by (intro mult_left_mono upper) simp
  have k: "real expand_rate * 5 * real Gr.G0 \<le> (1/2)*real ?rate"
    using of_nat_mono[OF order_trans[OF Gr.local_depth max.cobounded2[of _ depth_bits]], where 'a=real]
    by (simp only: of_nat_Suc of_nat_add of_nat_mult of_nat_numeral distrib_left distrib_right; linarith)
  have x: "(143/128)*real ?rate + real expand_rate * 5 * real Gr.G0 \<le> 2 * real ?rate" using k by linarith
  have nn: "0 \<le> real (G.vol P)" by simp
  note y = mult_right_mono[OF x nn]
  have "real (walk_price X depth_bits (8*depth_bits) (P,d)) \<le> real (walk_limit depth_bits P)"
    using walk_price_bound[OF P inv dp order_refl scale, where depth_bits=depth_bits and X=X and levels="8*depth_bits"] a b y
    by (simp only: of_nat_add of_nat_mult of_nat_numeral distrib_right mult.assoc mult.left_commute[of _ "143/128"]; linarith)
  then show ?thesis by (simp only: of_nat_le_iff)
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms walk_limit})
  then () else error "Oracle in traversal price bound"
\<close>

end
end
