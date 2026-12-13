section \<open>Directed balls from an entire exact set\<close>
theory Batch_Decision
  imports Batch_Removal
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

subsection \<open>What a wide search certifies\<close>

lemma seed_deficit:
  fixes M Z S :: nat
  assumes t: "2 \<le> (2::nat)^e" and z: "M < 2^(2^e+1) * Z" and seed: "Z < 2 * S"
  shows "M < S * 2^(2^Suc e)"
proof -
  have "M < 2^(2^e+1) * (2 * S)" by (intro less_le_trans[OF z] mult_le_mono2 less_imp_le seed)
  also have "\<dots> = S * 2^(2^e+2)" by (simp add: power_add mult_ac)
  also have "\<dots> \<le> S * 2^(2^Suc e)" by (intro mult_le_mono2 power_increasing) (use t in simp_all)
  finally show ?thesis .
qed

context seeded_balls
begin

lemma restricted_band_volume:
  fixes vol :: "nat set \<Rightarrow> nat"
  assumes finite: "finite U" and vol: "vol = sum m" and A: "A \<subseteq> U" and radii: "lo+w \<le> r" "r+w \<le> hi" "hi \<le> 2*D"
  shows "vol (band w height (level r) A) \<le> vol (A \<inter> ball hi) - vol (A \<inter> ball lo)"
proof -
  have w: "w \<le> r" and lo: "lo \<le> r-w" and top: "r+w \<le> 2*D" using radii by linarith+
  have UA: "U \<inter> A = A" using A by blast
  have band: "band w height (level r) A = (A \<inter> ball (r+w)) - (A \<inter> ball (r-w))"
    using band_level[OF top] band_Int[of w height "level r" U A] UA w by auto
  have sub: "band w height (level r) A \<subseteq> (A \<inter> ball hi) - (A \<inter> ball lo)"
    using band ball_mono[OF radii(2)] ball_mono[OF lo] by blast
  have fin_A: "finite A" by (rule finite_subset[OF A finite])
  have fin: "finite (A \<inter> ball lo)" "finite ((A \<inter> ball hi) - (A \<inter> ball lo))" using fin_A by simp_all
  have incl: "A \<inter> ball lo \<subseteq> A \<inter> ball hi" using ball_mono[of lo hi] radii by fastforce
  have "vol (band w height (level r) A) \<le> vol ((A \<inter> ball hi) - (A \<inter> ball lo))"
    unfolding vol by (rule sum_mono2[OF fin(2) sub]) simp
  also have "\<dots> = vol (A \<inter> ball hi) - vol (A \<inter> ball lo)"
    unfolding vol by (rule sum_diff_nat[OF fin(1) incl])
  finally show ?thesis .
qed

lemma direction_decides:
  fixes vol :: "nat set \<Rightarrow> nat" and G L M n :: nat and rad sz :: "nat \<Rightarrow> nat"
  assumes F: "finite U" and v: "vol = sum m" and S: "S \<subseteq> U"
    and pos: "0 < L" "0 < G" "0 < M"
    and start: "M < vol S * 2^(2^e)" and n: "capped_count L G e \<le> n"
  defines "rad \<equiv> grid D (4*G*n)" and "sz \<equiv> vol \<circ> ball \<circ> rad"
  shows "case direction vol M L G n of
     None \<Rightarrow> M < 4 * vol (ball D)
   | Some (z,q) \<Rightarrow> (\<exists>i. i+G \<le> 4*G*n \<and> G \<le> i \<and>
       z = as_cut (rad i) (rad (Suc i)) \<and> band_cut_test L M G sz i \<and>
       4 * sz i \<le> M \<and> q \<le> 2 * sz i)"
proof -
  have inc: "sz i \<le> sz j" if "i \<le> j" for i j
    unfolding sz_def rad_def comp_def v
    by (rule sum_mono2[OF finite_subset[OF ball_sub F] ball_mono[OF grid_mono[OF that]]]) simp
  have seed: "vol S \<le> sz 0" unfolding sz_def comp_def v
    by (rule sum_mono2[OF finite_subset[OF ball_sub F] seed_in[OF S]]) simp
  have begins: "M \<le> sz 0 * 2^(2^e)" by (intro order_trans[OF less_imp_le[OF start]] mult_le_mono1 seed)
  have p: "0 < sz 0" using begins pos(3) by (cases "sz 0") auto
  let ?cap = "\<lambda>q. M < 4*q"
  obtain z where result: "capped_pick L M G sz ?cap n = Some z"
    and spec: "case z of Heavy_Block k \<Rightarrow> k<n \<and> ?cap (sz (4*G*Suc k))
    | Light_Cut k i \<Rightarrow> k<n \<and> \<not> ?cap (sz (4*G*Suc k)) \<and>
      4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L M G sz i \<and>
      sz (4*G*Suc k) \<le> 2 * sz i"
  proof -
    have mono: "sz i \<le> sz (Suc i)" for i by (rule inc) simp
    have high: "M < 4*q" if "M \<le> 2*q" for q using that pos(3) by arith
    from capped_pick_total[where s=sz and heavy="?cap", OF pos(1,2) p mono begins n high]
    show thesis using that by blast
  qed
  show ?thesis
  proof (cases z)
    case (Heavy_Block k)
    have k: "Suc k \<le> n" and cap: "M < 4 * sz (4*G*Suc k)" using spec Heavy_Block by simp_all
    have le: "rad (4*G*Suc k) \<le> D" unfolding rad_def by (rule grid_cap[OF mult_le_mono2[OF k]])
    have "sz (4*G*Suc k) \<le> vol (ball D)" unfolding sz_def comp_def v
      by (rule sum_mono2[OF finite_subset[OF ball_sub F] ball_mono[OF le]]) simp
    then have "M < 4 * vol (ball D)" using cap by arith
    then show ?thesis unfolding direction_def Let_def rad_def[symmetric] sz_def[symmetric] result Heavy_Block by simp
  next
    case (Light_Cut k i)
    have data: "Suc k \<le> n" "4 * sz (4*G*Suc k) \<le> M"
      "4*G*k+G \<le> i" "i < 4*G*k+3*G" "band_cut_test L M G sz i"
      "sz (4*G*Suc k) \<le> 2 * sz i" using spec Light_Cut by simp_all
    have hi: "i+G \<le> 4*G*Suc k" and lo: "G \<le> i" using data(3,4)
      by (simp only: mult_Suc_right; arith)+
    have i: "i+G \<le> 4*G*n" by (rule order_trans[OF hi mult_le_mono2[OF data(1)]])
    have "sz i \<le> sz (4*G*Suc k)" by (rule inc) (use hi in arith)
    then have cap: "4 * sz i \<le> M" using data(2) by arith
    show ?thesis unfolding direction_def Let_def rad_def[symmetric] sz_def[symmetric] result Light_Cut
      by (simp only: option.case band_choice.case prod.case; intro exI[of _ i] conjI i lo refl data cap)
  qed
qed

end

fun batch_pad where
  "batch_pad P (h,r,out,p) = (if out then low_pad P h r out p else high_pad P h r out p)"

fun batch_band where
  "batch_band P w (h,r,out,p) = band w h r P"

fun cut_law where
  "cut_law E c U w (h,r,out,p) = (rises E c U h \<and> w \<le> p)"

definition wide_receipt where
  "wide_receipt E c U S vol M D G n L z q \<longleftrightarrow>
    (let K = batch_pad U z; R = after_wide_cut U (Some z);
         k = 4*G*n; P = batch_band U (D*G div k) z; a = vol (U-R)
     in cut_law E c U (D div k) z \<and> S \<subseteq> U-R \<and> U-R \<subseteq> K \<and> K \<subseteq> U \<and>
       0 < a \<and> 4*a \<le> M \<and> q \<le> 2*a \<and>
       vol K - a \<le> a * deficit M a div (24*L) \<and>
       vol P \<le> a * (deficit M a * G) div (12*L))"

context seeded_balls
begin

lemma direction_receipt:
  fixes vol :: "nat set \<Rightarrow> nat" and G L M n :: nat
  assumes F: "finite U" and v: "vol = sum m" and S: "S \<subseteq> U"
    and pos: "0 < L" "0 < G" "0 < M"
    and start: "M < vol S * 2^(2^e)" and n: "capped_count L G e \<le> n"
    and hit: "direction vol M L G n = Some (z,q)"
  shows "wide_receipt E c U S vol M D G n L z q"
proof -
  let ?k = "4*G*n" and ?w = "D*G div (4*G*n)"
  let ?r = "grid D ?k"
  let ?s = "vol \<circ> ball \<circ> ?r"
  obtain i where i: "i+G \<le> ?k" "G \<le> i" "z = as_cut (?r i) (?r (Suc i))"
      "band_cut_test L M G ?s i" "4 * ?s i \<le> M" "q \<le> 2 * ?s i"
    using direction_decides[OF F v S pos start n] unfolding hit by (simp only: option.case prod.case; blast)
  let ?C = "ball (?r i)" and ?K = "ball (?r (Suc i))"
  have step: "?r i + D div ?k \<le> ?r (Suc i)" using grid_step[of D ?k i 1] by simp
  have le: "?r i \<le> ?r (Suc i)" by (rule grid_mono) simp
  have hi: "?r (Suc i) \<le> 2*D"
    by (intro order_trans[OF grid_cap]) (use i(1) pos(2) in arith)+
  have core: "U \<inter> ?C = ?C" and pad: "U \<inter> ?K = ?K" using ball_sub by auto
  have K: "batch_pad U z = ?K" and R: "after_wide_cut U (Some z) = U-?C"
    using wide_ball_children[OF subset_refl le hi] unfolding i(3) as_cut_def core pad
    by (cases outward; simp)+
  have C: "U - after_wide_cut U (Some z) = ?C" using R ball_sub[of "?r i"] by blast
  have law: "cut_law E c U (D div ?k) z" unfolding i(3) as_cut_def
    using step height_rises by (simp; arith)
  have seed: "S \<subseteq> ?C" by (rule seed_in[OF S])
  have "vol S \<le> vol ?C" unfolding v by (rule sum_mono2[OF finite_subset[OF ball_sub F] seed]) simp
  then have positive: "0 < vol ?C" using start by (cases "vol S") auto
  have lo: "?r (i-G)+?w \<le> ?r i" using grid_step[of D ?k "i-G" G] i(2) by simp
  have up: "?r i+?w \<le> ?r (i+G)" by (rule grid_step)
  have top: "?r (i+G) \<le> 2*D" using grid_cap[OF i(1), of D] by simp
  have peel: "vol (batch_band U ?w z) \<le> vol ?C * (deficit M (vol ?C) * G) div (12*L)"
  proof -
    have "vol (batch_band U ?w z) \<le> vol (U \<inter> ball (?r (i+G))) - vol (U \<inter> ball (?r (i-G)))"
      unfolding i(3) as_cut_def batch_band.simps by (rule restricted_band_volume[OF F v subset_refl lo up top])
    also have "\<dots> \<le> vol ?C * (deficit M (vol ?C) * G) div (12*L)"
      using i(4) by (simp add: band_cut_test_def Int_absorb1[OF ball_sub])
    finally show ?thesis .
  qed
  have skin: "vol ?K - vol ?C \<le> vol ?C * deficit M (vol ?C) div (24*L)"
    using i(4) by (simp add: band_cut_test_def dy_shell_def)
  show ?thesis unfolding wide_receipt_def Let_def C K
    using law seed ball_mono[OF le] ball_sub[of "?r (Suc i)"] positive i(5,6) skin peel by simp
qed

end

lemma seed_search_post:
  fixes vol :: "nat set \<Rightarrow> nat"
  assumes F: "finite U" and v: "vol = sum m" and S: "S \<subseteq> U"
    and pos: "0 < L" "0 < G" "0 < M"
    and start: "M < vol S * 2^(2^e)" and n: "capped_count L G e \<le> n"
  shows "case seed_search E c D vol M L G n S U of
     None \<Rightarrow> (\<forall>out. M < 4 * vol (seeded_balls.ball E c U S out D))
   | Some z \<Rightarrow> (\<exists>q. wide_receipt E c U S vol M D G n L z q)"
proof -
  let ?f = "\<lambda>out. seeded_balls.direction E c U S out D vol M L G n"
  have heavy: "M < 4 * vol (seeded_balls.ball E c U S out D)" if "?f out = None" for out
    using seeded_balls.direction_decides[where E=E and c=c and D=D and outward=out,
      OF F v S pos start n] by (simp only: that option.case)
  show ?thesis
  proof (cases "seed_search E c D vol M L G n S U")
    case None
    have "?f True = None" "?f False = None"
      using None unfolding seed_search_def by (cases "?f True"; cases "?f False"; auto)+
    then show ?thesis unfolding None option.case using heavy by (intro allI; case_tac out; auto)
  next
    case (Some z)
    obtain q where q: "?f True = Some (z,q) \<or> ?f False = Some (z,q)"
      using first_light_Some[OF Some[unfolded seed_search_def]] by blast
    show ?thesis unfolding Some option.case
      by (intro exI[of _ q]) (use q in \<open>meson seeded_balls.direction_receipt[OF F v S pos start n]\<close>)
  qed
qed

end
