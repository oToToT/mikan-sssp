section \<open>Completed distance layers and growth of a ball\<close>
theory Ball_Budget
  imports Ball_Model Recursion_Cost
begin

definition vol_pts :: "nat list \<Rightarrow> helem list \<Rightarrow> nat" where
  "vol_pts mass ps = sum_list (map (\<lambda>(k, x). mass ! x) ps)"

definition upto :: "int \<Rightarrow> helem list \<Rightarrow> helem list" where
  "upto r ps = takeWhile (\<lambda>(k, x). k \<le> r) ps"

lemma sorted_upto:
  "sorted (map fst ps) \<Longrightarrow> set (upto r ps) = {p \<in> set ps. fst p \<le> r}"
proof (induction ps)
  case Nil then show ?case by (simp add: upto_def)
next
  case (Cons p ps)
  obtain k v where p: "p = (k,v)" by (cases p)
  show ?case using Cons by (cases "k \<le> r") (auto simp: upto_def p)
qed

definition inc_le :: "int option \<Rightarrow> int \<Rightarrow> bool" where
  "inc_le inc r \<longleftrightarrow> (\<exists>K. inc = Some K \<and> K \<le> r)"

lemma upto_mono: "r \<le> r' \<Longrightarrow> \<exists>zs. upto r' ps = upto r ps @ zs"
proof (induction ps)
  case Nil then show ?case by (simp add: upto_def)
next
  case (Cons p ps) then show ?case by (cases p) (auto simp: upto_def)
qed

lemma vol_pts_append [simp]: "vol_pts mass (xs @ ys) = vol_pts mass xs + vol_pts mass ys"
  by (simp add: vol_pts_def)

lemma vol_upto_mono: "r \<le> r' \<Longrightarrow> vol_pts mass (upto r ps) \<le> vol_pts mass (upto r' ps)"
  using upto_mono[of r r' ps] by auto

lemma vol_upto_le: "vol_pts mass (upto r ps) \<le> vol_pts mass ps"
proof -
  have "ps = upto r ps @ dropWhile (\<lambda>(k, x). k \<le> r) ps" by (simp add: upto_def)
  then have "vol_pts mass ps = vol_pts mass (upto r ps) + vol_pts mass (dropWhile (\<lambda>(k, x). k \<le> r) ps)"
    by (metis vol_pts_append)
  then show ?thesis by simp
qed

lemma shell_doubling:
  fixes s :: "nat \<Rightarrow> nat" and m :: nat
  assumes m: "0 < m" and step: "\<And>i. i < k \<Longrightarrow> s i + (s i + m - 1) div m \<le> s (Suc i)"
  shows "2 ^ (k div m) * s 0 \<le> s k"
proof -
  have mono: "s i \<le> s j" if "i \<le> j" "j \<le> k" for i j
    using that
  proof (induction j)
    case 0 then show ?case by simp
  next
    case (Suc j)
    then show ?case
    proof (cases "i = Suc j")
      case False
      then have "s i \<le> s j" using Suc by simp
      moreover have "s j \<le> s (Suc j)" using step[of j] Suc.prems by simp
      ultimately show ?thesis by simp
    qed simp
  qed
  have dbl: "2 * s a \<le> s (a + m)" if "a + m \<le> k" for a
  proof -
    have "s a + l * ((s a + m - 1) div m) \<le> s (a + l)" if "l \<le> m" for l
      using that
    proof (induction l)
      case 0 then show ?case by simp
    next
      case (Suc l)
      have "s a \<le> s (a + l)" using mono[of a "a + l"] Suc.prems \<open>a + m \<le> k\<close> by simp
      then have "(s a + m - 1) div m \<le> (s (a + l) + m - 1) div m" by (intro div_le_mono) simp
      moreover have "s (a + l) + (s (a + l) + m - 1) div m \<le> s (Suc (a + l))"
        using step[of "a + l"] Suc.prems \<open>a + m \<le> k\<close> by simp
      ultimately show ?case using Suc by simp
    qed
    then have "s a + m * ((s a + m - 1) div m) \<le> s (a + m)" by simp
    moreover have "s a \<le> m * ((s a + m - 1) div m)"
    proof -
      have "s a + m - 1 < m * ((s a + m - 1) div m) + m"
        using m by (metis add.commute div_mult_mod_eq mod_less_divisor mult.commute nat_add_left_cancel_less)
      then show ?thesis using m by linarith
    qed
    ultimately show ?thesis by simp
  qed
  have "2 ^ q * s 0 \<le> s (q * m)" if "q * m \<le> k" for q
    using that
  proof (induction q)
    case 0 then show ?case by simp
  next
    case (Suc q)
    have "2 ^ q * s 0 \<le> s (q * m)" using Suc by simp
    moreover have "2 * s (q * m) \<le> s (q * m + m)" using dbl[of "q * m"] Suc.prems by (simp add: add.commute)
    ultimately show ?case by (simp add: add.commute)
  qed
  moreover have "k div m * m \<le> k" by simp
  ultimately have "2 ^ (k div m) * s 0 \<le> s (k div m * m)" by blast
  also have "\<dots> \<le> s k" using mono[of "k div m * m" k] by simp
  finally show ?thesis .
qed

context bsearch
begin

definition layer_volume where
  "layer_volume r = sum ((!) mass) {v. v < N \<and> \<delta> v \<le> enat (nat r)}"

lemma stopped_layer:
  assumes I: "binv b (lab, seen, h, pts, bud, None)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k,v)" and current: "k = lab ! v" and stop: "bud < mass ! v"
  shows "b < layer_volume k"
proof -
  let ?P = "set (map snd pts)"
  let ?Q = "{v. v < N \<and> \<delta> v \<le> enat (nat k)}"
  note F = binv_facts[OF I]
  note post = bstep_stop(2)[OF I ne hk current stop, unfolded ball_post_def]
  have finite: "finite ?Q" by (rule finite_subset[of _ "{..<N}"]) auto
  have mem: "(k,v) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  have v: "v < N" "seen ! v = t" using F(5) mem by auto
  obtain p where p: "is_arc_walk A c p v" "walk_weight p = k" using current F(6) v by auto
  have vQ: "v \<in> ?Q" using \<delta>_le[OF p(1)] p(2) v by simp
  have fresh: "v \<notin> ?P" using current mem F(13) by (auto simp: bsettled_def)
  have incl: "?P \<subseteq> ?Q"
  proof
    fix x assume "x \<in> ?P"
    then obtain a where ax: "(a,x) \<in> set pts" by auto
    have d: "x < N" "\<delta> x = enat (nat a)" "a \<le> k" using post ax by auto
    then show "x \<in> ?Q" by simp
  qed
  have weight: "sum_list (map (\<lambda>(k,x). mass ! x) pts) = sum ((!) mass) ?P"
    proof -
    have "sum_list (map (\<lambda>(k,x). mass ! x) pts) = sum_list (map ((!) mass) (map snd pts))"
      by (induction pts) auto
    also have "\<dots> = sum ((!) mass) ?P" by (rule sum_list_distinct_conv_sum_set[OF F(12)])
    finally show ?thesis .
  qed
  have "sum ((!) mass) (insert v ?P) \<le> sum ((!) mass) ?Q"
    by (rule sum_mono2[OF finite]) (use vQ incl in auto)
  then show ?thesis using F(16) stop fresh weight by (simp add: layer_volume_def; linarith)
qed

lemma complete_layer_volume:
  assumes post: "ball_post b ps inc" and r: "0 \<le> r" "r \<le> cap" "\<not> inc_le inc r"
  shows "vol_pts mass (upto r ps) = layer_volume r"
proof -
  let ?Q = "{v. v < N \<and> \<delta> v \<le> enat (nat r)}"
  note p = post[unfolded ball_post_def]
  have eq: "set (upto r ps) = {p \<in> set ps. fst p \<le> r}" using p by (intro sorted_upto) simp
  have image: "set (map snd (upto r ps)) = ?Q"
  proof
    show "set (map snd (upto r ps)) \<subseteq> ?Q"
    proof
      fix v assume "v \<in> set (map snd (upto r ps))"
      then obtain k where k: "(k,v) \<in> set ps" "k \<le> r" using eq by auto
      have "v < N" "\<delta> v = enat (nat k)" using p k by auto
      then show "v \<in> ?Q" using k(2) by simp
    qed
    show "?Q \<subseteq> set (map snd (upto r ps))"
    proof
      fix v assume v: "v \<in> ?Q"
      then obtain d where d: "\<delta> v = enat d" "int d \<le> r" using r(1) by (cases "\<delta> v") auto
      have complete: "\<forall>K. inc = Some K \<longrightarrow> int d < K" using d(2) r(3) by (auto simp: inc_le_def)
      have dcap: "int d \<le> cap" using d r by linarith
      have reached: "\<forall>x<N. \<forall>d. \<delta> x = enat d \<longrightarrow> int d \<le> cap \<longrightarrow>
        (\<forall>K. inc = Some K \<longrightarrow> int d < K) \<longrightarrow> x \<in> image snd (set ps)" using p by (elim conjE) assumption
      have vN: "v < N" using v by simp
      have "v \<in> image snd (set ps)" using reached[rule_format, OF vN d(1) dcap complete[rule_format]] .
      then obtain k where k: "(k,v) \<in> set ps" by force
      have "0 \<le> k" "\<delta> v = enat (nat k)" using p k by auto
      then have "k = int d" using d(1) by simp
      then show "v \<in> set (map snd (upto r ps))" using k d(2) eq by force
    qed
  qed
  have prefix: "ps = upto r ps @ dropWhile (\<lambda>(k,x). k \<le> r) ps" by (simp add: upto_def)
  have distinct_ps: "distinct (map snd ps)" using p by blast
  have distinct: "distinct (map snd (upto r ps))" using distinct_ps
    by (subst (asm) prefix, simp only: map_append distinct_append)
  have "vol_pts mass xs = sum_list (map ((!) mass) (map snd xs))" for xs
    by (induction xs) (auto simp: vol_pts_def)
  then show ?thesis using sum_list_distinct_conv_sum_set[OF distinct, of "(!) mass"] image
    unfolding layer_volume_def by metis
qed

end

end
