section \<open>Directed balls from an entire exact set\<close>
theory Batch_Seeds
  imports Batch_Removal Batch_Parameters
begin

text \<open>All distances used for the wide cuts are in the current induced
  graph. The seeds can use different witnesses at opposite ends of a walk.
  Only the final weak diameter argument returns to the ambient graph.\<close>

locale seeded_balls =
  fixes E :: "(nat \<times> nat) set" and c :: "nat \<Rightarrow> nat \<Rightarrow> int"
    and U S :: "nat set" and outward :: bool and D :: nat
begin

definition ball where
  "ball r = (\<Union>s\<in>S. oriented_ball E c U s outward r)"

lemma ball_mono: "r \<le> q \<Longrightarrow> ball r \<subseteq> ball q"
  unfolding ball_def oriented_ball_def by (auto split: if_splits; meson radius_mono)

lemma seed_in: "S \<subseteq> U \<Longrightarrow> S \<subseteq> ball r"
  unfolding ball_def by (auto intro: ball_contains_center)

definition cdist :: "nat \<Rightarrow> nat" where
  "cdist v = (LEAST r. r = Suc (2*D) \<or> v \<in> ball r)"

lemma cdist_le: "cdist v \<le> Suc (2*D)"
  unfolding cdist_def by (rule Least_le) simp

lemma cdist_least: "v \<in> ball r \<Longrightarrow> cdist v \<le> r"
  unfolding cdist_def by (rule Least_le) simp

lemma cdist_member: "cdist v \<le> 2*D \<Longrightarrow> v \<in> ball (cdist v)"
proof -
  assume le: "cdist v \<le> 2*D"
  have "cdist v = Suc (2*D) \<or> v \<in> ball (cdist v)"
    unfolding cdist_def by (rule LeastI[of _ "Suc (2*D)"]) simp
  then show ?thesis using le by simp
qed

lemma cdist_ball: assumes r: "r \<le> 2*D" and v: "v \<in> U" shows "v \<in> ball r \<longleftrightarrow> cdist v \<le> r"
proof
  assume "v \<in> ball r" then show "cdist v \<le> r" by (rule cdist_least)
next
  assume le: "cdist v \<le> r"
  have "v \<in> ball (cdist v)" by (rule cdist_member) (use le r in linarith)
  then show "v \<in> ball r" using ball_mono[OF le] by blast
qed

lemma edge_radius:
  assumes e: "(u,v) \<in> E" "u \<in> U" "v \<in> U"
  shows "walk_radius E c U u (nat (c u v)) v"
  unfolding walk_radius_def using e by (intro exI[of _ "[u,v]"]) (simp add: walk_def)

lemma cdist_edge:
  assumes e: "(u,v) \<in> E" "u \<in> U" "v \<in> U"
  shows "if outward then cdist v \<le> cdist u + nat (c u v) else cdist u \<le> cdist v + nat (c u v)"
proof -
  interpret D: directed_balls "walk_radius E c U" by (rule walk_radius_directed)
  have step: "walk_radius E c U u (nat (c u v)) v" by (rule edge_radius[OF e])
  show ?thesis
  proof (cases outward)
    case True
    show ?thesis
    proof (cases "cdist u \<le> 2*D")
      case False then show ?thesis using cdist_le[of v] True by simp
    next
      case near: True
      obtain s where s: "s \<in> S" "walk_radius E c U s (cdist u) u"
        using cdist_member[OF near] True unfolding ball_def oriented_ball_def by auto
      from s(2) have "walk_radius E c U s (cdist u + nat (c u v)) v" by (rule D.compose[OF _ step])
      then have far: "v \<in> ball (cdist u + nat (c u v))" using True e(3) s(1) unfolding ball_def oriented_ball_def by auto
      show ?thesis using cdist_least[OF far] True by simp
    qed
  next
    case False
    show ?thesis
    proof (cases "cdist v \<le> 2*D")
      case far: False then show ?thesis using cdist_le[of u] False by simp
    next
      case near: True
      obtain s where s: "s \<in> S" "walk_radius E c U v (cdist v) s"
        using cdist_member[OF near] False unfolding ball_def oriented_ball_def by auto
      from s(2) have "walk_radius E c U u (nat (c u v) + cdist v) s" by (rule D.compose[OF step])
      then have "u \<in> ball (cdist v + nat (c u v))" using False e(2) s(1) unfolding ball_def oriented_ball_def by (auto simp: add.commute)
      then show ?thesis using cdist_least False by simp
    qed
  qed
qed

definition height :: "nat \<Rightarrow> int" where
  "height v = (if outward then int (cdist v) else - int (cdist v))"

definition level :: "nat \<Rightarrow> int" where
  "level r = (if outward then int r else - int r - 1)"

lemma height_rises: "rises E c U height"
  unfolding rises_def height_def using cdist_edge by fastforce

lemma ball_sub: "ball r \<subseteq> U" unfolding ball_def oriented_ball_def by auto

lemma core_level:
  assumes r: "r \<le> 2*D"
  shows "ball r = (if outward then {v\<in>U. height v \<le> level r} else {v\<in>U. level r < height v})"
    "U - ball r = (if outward then {v\<in>U. level r < height v} else {v\<in>U. height v \<le> level r})"
  unfolding height_def level_def using cdist_ball[OF r] ball_sub[of r] by (cases outward; auto)+

lemma band_level:
  assumes r: "r + w \<le> 2*D"
  shows "ball (r+w) - (if w \<le> r then ball (r-w) else {}) = band w height (level r) U"
proof -
  have a: "v \<in> ball (r+w) \<longleftrightarrow> cdist v \<le> r+w" if "v \<in> U" for v using cdist_ball[OF r that] .
  have b: "v \<in> ball (r-w) \<longleftrightarrow> cdist v \<le> r-w" if "v \<in> U" for v using cdist_ball[of "r-w" v] r that by simp
  show ?thesis unfolding band_def height_def level_def using a b ball_sub[of "r+w"] ball_sub[of "r-w"]
    by (cases outward; cases "w \<le> r"; auto)
qed


lemma wide_ball_children:
  assumes A: "A \<subseteq> U" and radii: "r \<le> q" "q \<le> 2*D"
  defines "C \<equiv> A \<inter> ball r" and "K \<equiv> A \<inter> ball q"
  shows "low_pad A height (level r) outward (q-r) = (if outward then K else A-C)"
    "high_pad A height (level r) outward (q-r) = (if outward then A-C else K)"
proof -
  have r: "r \<le> 2*D" using radii by linarith
  have step: "int(q-r) = int q - int r" by (rule of_nat_diff[OF radii(1)])
  have left: "level r + (if outward then int(q-r) else 0) = (if outward then level q else level r)"
    unfolding level_def step by (cases outward; simp)
  have right: "level r - (if outward then 0 else int(q-r)) = (if outward then level r else level q)"
    unfolding level_def step by (cases outward; simp)
  note core = core_level[OF r] and pad = core_level[OF radii(2)]
  show "low_pad A height (level r) outward (q-r) = (if outward then K else A-C)"
    unfolding C_def K_def low_pad_def left using A core pad by (cases outward) auto
  show "high_pad A height (level r) outward (q-r) = (if outward then A-C else K)"
    unfolding C_def K_def high_pad_def right using A core pad by (cases outward) auto
qed

definition as_cut :: "nat \<Rightarrow> nat \<Rightarrow> nat wide_cut" where
  "as_cut r q = (height, level r, outward, q-r)"

lemma cut_removes_seed:
  assumes S: "S \<subseteq> U"
  shows "after_wide_cut U (Some (as_cut r q)) \<inter> S = {}"
proof -
  have zeros: "cdist v = 0" if "v \<in> S" for v
    using cdist_least[of v 0] seed_in[OF S, of 0] that by auto
  show ?thesis unfolding as_cut_def height_def level_def
    by (cases outward) (auto simp: low_pad_def high_pad_def dest: zeros)
qed

end

definition grid :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "grid D k i = D*i div k"

lemma grid_step: "grid D k i + D*j div k \<le> grid D k (i+j)"
  unfolding grid_def using div_sum_le[of "D*i" k "D*j"] by (simp add: distrib_left)

lemma grid_mono: "i \<le> j \<Longrightarrow> grid D k i \<le> grid D k j"
  unfolding grid_def by (intro div_le_mono mult_le_mono2)

lemma grid_cap: "i \<le> k \<Longrightarrow> grid D k i \<le> D"
  using grid_mono[of i k D k] by (cases "k=0") (simp_all add: grid_def)


theorem seeded_middle:
  assumes R: "R \<subseteq> X" and T: "T \<subseteq> Z"
    and Z: "directed_balls.compact_at (walk_radius E c X) D u Z"
    and middle: "K \<subseteq> seeded_balls.ball E c R T True (2*D) \<inter>
      seeded_balls.ball E c R T False (2*D)"
    and scale: "16*D \<le> d"
  shows "call_inv E c K (d div 2)"
proof -
  interpret B: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have lift: "walk_radius E c R a r b \<Longrightarrow> walk_radius E c X a r b" for a r b
    using R unfolding walk_radius_def by blast
  have "wd_le E c K (d div 2)" unfolding wd_le_def
  proof (intro ballI)
    fix x y assume x: "x \<in> K" and y: "y \<in> K"
    obtain a where a: "a \<in> T" "walk_radius E c R x (2*D) a"
      using middle x by (auto simp: seeded_balls.ball_def oriented_ball_def)
    obtain b where b: "b \<in> T" "walk_radius E c R b (2*D) y"
      using middle y by (auto simp: seeded_balls.ball_def oriented_ball_def)
    have xy: "walk_radius E c X x (8*D) y"
      by (rule B.seed_diameter[OF Z _ lift[OF a(2)] _ lift[OF b(2)]]) (use a b T in blast)+
    have le: "8*D \<le> d div 2" using scale by presburger
    show "\<exists>p. Correctness.walk E p \<and> hd p=x \<and> last p=y \<and> posc c p\<le>d div 2"
      using radius_mono[OF xy le] unfolding walk_radius_def by blast
  qed
  then show ?thesis unfolding call_inv_def by blast
qed

context seeded_balls
begin

definition direction where
  "direction vol M L G n =
    (let rad = grid D (4*G*n); sz = vol \<circ> ball \<circ> rad in
      case capped_pick L M G sz (\<lambda>z. M < 4*z) n of
        Some (Light_Cut k i) \<Rightarrow> Some (as_cut (rad i) (rad (Suc i)), sz (4*G*Suc k))
      | _ \<Rightarrow> None)"

lemma direction_removes:
  assumes "S \<subseteq> U" "direction vol M L G n = Some (z,m)"
  shows "after_wide_cut U (Some z) \<inter> S = {}"
  using assms(2) cut_removes_seed[OF assms(1)] unfolding direction_def Let_def
  by (auto split: option.splits band_choice.splits)

end

fun first_light :: "('a \<times> nat) option \<Rightarrow> ('a \<times> nat) option \<Rightarrow> 'a option" where
  "first_light None y = map_option fst y"
| "first_light (Some (x,p)) None = Some x"
| "first_light (Some (x,p)) (Some (y,q)) = Some (if p \<le> q then x else y)"

lemma first_light_Some:
  "first_light a b = Some z \<Longrightarrow> \<exists>m. a = Some (z,m) \<or> b = Some (z,m)"
  by (cases a; cases b) (auto split: if_splits)

definition seed_search where
  "seed_search E c D vol M L G n S P =
    first_light (seeded_balls.direction E c P S True D vol M L G n)
      (seeded_balls.direction E c P S False D vol M L G n)"

lemma seed_search_removes:
  assumes "S \<subseteq> P" "seed_search E c D vol M L G n S P = Some z"
  shows "after_wide_cut P (Some z) \<inter> S = {}"
  using first_light_Some[OF assms(2)[unfolded seed_search_def]]
  by (meson seeded_balls.direction_removes[OF assms(1)])

context band_csr
begin

abbreviation "batch_search X e \<equiv> seed_search E c D G.vol (G.vol X) L B.bG (capped_count L B.bG (Suc e))"

theorem batch_divisions:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  defines "As \<equiv> division_trace X e (batch_search X e)"
  shows "next_division X (2^e) (batch_search X e) (last As) = None"
    "length As \<le> Suc (3*e)" "sum_list (map G.vol As) \<le> 4 * G.vol X"
    "real (sum_list (map (division_searches X (2^e)) As))
       \<le> 4 * real (26*Suc B.bG+8) * real (8*2^e) * (143/128) * real (G.vol X)"
  unfolding As_def
  by (rule division_trace_bound(1)[OF X inv], rule seed_search_removes, assumption, assumption,
      rule division_trace_bound(2)[OF X inv], rule seed_search_removes, assumption, assumption,
      rule division_trace_bound(3)[OF X inv], rule seed_search_removes, assumption, assumption,
      rule all_division_searches[OF X inv], rule seed_search_removes, assumption, assumption)
end

end
