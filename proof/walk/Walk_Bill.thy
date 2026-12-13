section \<open>Summing the traversal cost over all levels\<close>
theory Walk_Bill
  imports Walk_Call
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
  fixes price :: "'a \<Rightarrow> nat" and pot :: "'a \<Rightarrow> real" and rate :: nat
  assumes each: "\<And>i. i \<in> set xs \<Longrightarrow> real (price i) \<le> real rate * pot i + 16"
    and sum: "sum_list (map pot xs) \<le> z"
  shows "real (sum_list (map price xs)) \<le> real rate * z + 16 * real (length xs)"
proof -
  have eq: "sum_list (map (\<lambda>i. real rate * pot i + 16) ys) =
    real rate * sum_list (map pot ys) + 16 * real (length ys)" for ys
    by (induction ys) (simp_all add: algebra_simps)
  have "real (sum_list (map price xs)) \<le> sum_list (map (\<lambda>i. real rate * pot i + 16) xs)"
    unfolding real_sum_list by (rule sum_list_mono[OF each])
  also have "\<dots> \<le> real rate * z + 16 * real (length xs)"
    unfolding eq by (intro add_right_mono mult_left_mono sum) simp
  finally show ?thesis .
qed

lemma traversal_internal_price:
  fixes v a h q m :: nat and z :: real
  assumes sub: "real q \<le> real (Suc h * (a + 144)) * z + 16 * real m"
    and len: "m \<le> 4 * v" and v: "real v \<le> z"
  shows "real ((a + 80)*v + q) \<le> real (Suc (Suc h) * (a + 144)) * z + 16"
proof -
  have work: "real (a + 144)*real v \<le> real (a + 144)*z" by (intro mult_left_mono v) simp
  have count: "real m \<le> 4 * real v" using of_nat_mono[OF len, where 'a=real] by simp
  have step: "real (Suc (Suc h) * (a + 144)) * z = real (Suc h * (a + 144)) * z + real (a+144) * z"
    by (simp add: algebra_simps)
  show ?thesis unfolding step using sub work count
    by (simp only: of_nat_add of_nat_mult of_nat_numeral distrib_right; linarith)
qed

context local_grid_ram
begin

abbreviation "traversal_rate levels \<equiv> Suc levels * (expand_rate + 144)"

lemma walk_price_bound:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P e" and e: "1 \<le> e" "e \<le> d"
    and scale: "32*D \<le> d"
  shows "real (walk_price X depth_bits levels (P,e)) \<le>
      real (traversal_rate levels) * Phi L (G.vol P) e + 16"
  using P inv e
proof (induction levels arbitrary: P e rule: less_induct)
  case (less levels)
  note P = less.prems(1)
  have vol: "real (G.vol P) \<le> Phi L (G.vol P) e"
    by (rule Phi_ge[OF _ G.nat_real_cases]) (use G.L_pos less.prems(3) in simp_all)
  show ?case
  proof (cases "walk_stop X depth_bits levels P e")
    case True
    show ?thesis unfolding walk_terminal(3)[OF True less.prems(4)] by (rule traversal_leaf_price[OF vol])
  next
    case False
    obtain j where j: "levels = Suc j" using False by (cases levels) auto
    have ne: "P \<noteq> {}" using False by (auto simp: G.vol_def)
    have de: "e = d" using False less.prems(4) by simp
    let ?ks = "local_kids P"
    let ?pot = "\<lambda>(K,i). Phi L (G.vol K) (real i)"
    note geom = cap_plan_post[OF P less.prems(2)[unfolded de] scale, unfolded walk_local_tables(1)[OF P subset_refl]]
    have kids: "B.kids_ok P ?ks" using geom by blast
    have each: "real (walk_price X depth_bits j z) \<le> real (traversal_rate j) * ?pot z + 16"
      if hit: "z \<in> set ?ks" for z
    proof -
      obtain Q r where z: "z = (Q,r)" by (cases z) auto
      have facts: "Q \<subseteq> V" "call_inv E c Q r" "1 \<le> r" "r \<le> d"
        using kids hit[unfolded z] P by force+
      show ?thesis unfolding z prod.case by (rule less.IH[OF _ facts]) (simp only: j lessI)
    qed
    have sum: "sum_list (map ?pot ?ks) \<le> Phi L (G.vol P) e" unfolding de by (rule kids[THEN conjunct2, THEN conjunct2])
    show ?thesis unfolding j walk_internal(3)[OF False[unfolded j] P]
      by (rule traversal_internal_price[OF traversal_subtrees[OF each sum] local_lengths(1)[OF P ne less.prems(2)[unfolded de]] vol])
  qed
qed

abbreviation "walk_limit depth_bits P \<equiv> 2 * traversal_rate (8*depth_bits) * G.vol P + 16"

lemma walk_limit:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
  shows "walk_price X depth_bits (8*depth_bits) (P,d) \<le> walk_limit depth_bits P"
proof -
  have lp: "0 < real L" and dp: "1 \<le> d" using G.L_pos diam by simp_all
  have upper: "Phi L (G.vol P) d \<le> 2 * real (G.vol P)"
  proof (cases "P={}")
    case True then show ?thesis by (simp add: G.vol_def Phi_def)
  next
    case False
    have m: "1 \<le> real (G.vol P)" using G.vol_pos[OF P False] by simp
    have cap: "density L (G.vol P) d \<le> 143/128"
      by (rule density_bounds(2)[OF lp m G.log_vol_le[OF P False] _ G.log_d_le[OF dp diam(2)]]) (use dp in simp)
    have "Phi L (G.vol P) d \<le> (143/128)*real (G.vol P)"
      using mult_right_mono[OF cap, of "real (G.vol P)"] by (simp only: density_def Phi_def mult_ac; simp)
    then show ?thesis using m by linarith
  qed
  let ?rate = "traversal_rate (8*depth_bits)"
  have "real (walk_price X depth_bits (8*depth_bits) (P,d)) \<le> real ?rate * Phi L (G.vol P) d + 16"
    by (rule walk_price_bound[OF P inv dp order_refl scale])
  also have "\<dots> \<le> real ?rate * (2 * real (G.vol P)) + 16" by (intro add_right_mono mult_left_mono upper) simp
  also have "\<dots> = real (walk_limit depth_bits P)" by (simp only: of_nat_add of_nat_mult of_nat_numeral mult_ac)
  finally show ?thesis by (simp only: of_nat_le_iff)
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms walk_limit})
  then () else error "Oracle in traversal price bound"
\<close>

end
end
