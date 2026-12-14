section \<open>The band split on settled traces\<close>
theory Band_Split
  imports Band_Execution Band_Search "Mikan_Scaling_Model.Budgeted_Trials"
begin

text \<open>
  A cut must pass the block test of \<open>Band_Search\<close>. The search in each direction
  returns settled distance records up to radius \<open>2D\<close>. Prefixes of the trace
  determine the balls, their masses and the band around a cut.

  For the outer merge each cut needs a height that rises along every edge by at most its
  positive cost. The clipped search distance has this property. A core is the part of the
  remainder at or below its level, the rest lies above, and the band is a window of the
  height around the level. Inward searches use the negated distance, so their cores are on
  the high side.
\<close>

subsection \<open>Heights from settled traces\<close>

locale seeded_balls =
  fixes E :: "(nat \<times> nat) set" and c :: "nat \<Rightarrow> nat \<Rightarrow> int"
    and U S :: "nat set" and outward :: bool and D :: nat
begin

definition ball where
  "ball r = (\<Union>s\<in>S. oriented_ball E c U s outward r)"

lemma ball_mono: "r \<le> q \<Longrightarrow> ball r \<subseteq> ball q"
  unfolding ball_def by (intro UN_mono subset_refl ball_radius_mono)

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

lemma cdist_edge:
  assumes e: "(u,v) \<in> E" "u \<in> U" "v \<in> U"
  shows "if outward then cdist v \<le> cdist u + nat (c u v) else cdist u \<le> cdist v + nat (c u v)"
proof -
  have dir: "cdist y \<le> cdist x + nat (if outward then c x y else c y x)"
    if edge: "if outward then (x,y) \<in> E else (y,x) \<in> E" and y: "y \<in> U" for x y
  proof (cases "cdist x \<le> 2*D")
    case False then show ?thesis using cdist_le[of y] by simp
  next
    case True
    obtain s where s: "s \<in> S" "x \<in> oriented_ball E c U s outward (cdist x)"
      using cdist_member[OF True] unfolding ball_def by blast
    show ?thesis by (rule cdist_least) (use ball_edge[OF s(2) y edge] s(1) in \<open>auto simp only: ball_def\<close>)
  qed
  show ?thesis using dir[OF _ e(3), of u] dir[OF _ e(2), of v] e(1) by (cases outward) simp_all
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

end

text \<open>A search from a single settled centre has the same balls as a
  seeded search from its singleton. Use the same height and padding
  argument for both.\<close>

context settled_balls
begin

definition cdist :: "nat \<Rightarrow> nat" where
  "cdist v = (LEAST r. r = Suc (2*D) \<or> v \<in> ball r)"

definition height :: "nat \<Rightarrow> int" where
  "height v = (if outward then int (cdist v) else - int (cdist v))"

definition level :: "nat \<Rightarrow> int" where
  "level r = (if outward then int r else - int r - 1)"

sublocale single: seeded_balls E c U "{s}" outward D
  rewrites "seeded_balls.ball E c U {s} outward = ball"
    and "seeded_balls.height E c U {s} outward D = height"
    and "seeded_balls.level outward = level"
proof unfold_locales
  show balls: "seeded_balls.ball E c U {s} outward = ball"
    by (rule ext) (simp add: seeded_balls.ball_def)
  show "seeded_balls.height E c U {s} outward D = height"
    by (rule ext) (simp only: seeded_balls.height_def height_def seeded_balls.cdist_def cdist_def balls)
  show "seeded_balls.level outward = level"
    by (rule ext) (simp only: seeded_balls.level_def level_def)
qed

lemmas height_rises = single.height_rises
lemmas ball_sub = single.ball_sub
lemmas core_level = single.core_level
lemmas band_level = single.band_level

end

subsection \<open>Prefixes of a trace\<close>

definition prefix_ball :: "helem list \<Rightarrow> nat \<Rightarrow> nat set" where
  "prefix_ball ps r = set (map snd (upto (int r) ps))"

definition prefix_weight :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat" where
  "prefix_weight mass ps r = vol_pts mass (upto (int r) ps)"

definition prefix_band :: "helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "prefix_band ps r w = prefix_ball ps (r+w) - (if w \<le> r then prefix_ball ps (r-w) else {})"

lemma prefix_weight_mono: "r \<le> r' \<Longrightarrow> prefix_weight mass ps r \<le> prefix_weight mass ps r'"
  unfolding prefix_weight_def by (rule vol_upto_mono) simp

context settled_balls
begin

lemma prefix_facts:
  assumes "r \<le> 2*D"
  shows "prefix_ball pts r = ball r" "prefix_weight mass pts r = vol (ball r)"
  using prefix[OF assms] prefix_mass[OF assms] by (simp_all add: prefix_ball_def prefix_weight_def)

lemma prefix_band_level:
  assumes "r + w \<le> 2*D"
  shows "prefix_band pts r w = band w height (level r) U"
proof -
  have "prefix_ball pts (r-w) = ball (r-w)" by (rule prefix_facts(1)) (use assms in linarith)
  then show ?thesis using band_level[OF assms] prefix_facts(1)[OF assms]
    by (cases "w \<le> r") (simp_all add: prefix_band_def)
qed

end

subsection \<open>Parameters\<close>

lemma div_sum_le: "(a::nat) div k + b div k \<le> (a + b) div k"
proof (cases "k = 0")
  case False
  have x: "a div k * k \<le> a" "b div k * k \<le> b"
    using div_mult_mod_eq[of a k] div_mult_mod_eq[of b k] by linarith+
  have "(a div k + b div k) * k \<le> a + b" unfolding add_mult_distrib by (rule add_mono[OF x])
  then show ?thesis using False by (simp add: less_eq_div_iff_mult_less_eq)
qed simp

lemma round_cap:
  assumes k: "0 < k" and D: "d div 64 \<le> D"
  shows "2*d \<le> Suc (128*k) * Suc (D div k)"
proof -
  define q where "q = k * Suc (D div k)"
  have e: "D div k * k + D mod k = D" by (rule div_mult_mod_eq)
  have m: "D mod k < k" using k by simp
  have qe: "q = D div k * k + k" by (simp add: q_def algebra_simps)
  have dq: "D < q" using e m qe by linarith
  have e2: "d div 64 * 64 + d mod 64 = d" by (rule div_mult_mod_eq)
  have m2: "d mod 64 < 64" by simp
  have dd: "d < 64*D + 64" using e2 m2 D by linarith
  have big: "Suc (128*k) * Suc (D div k) = 128 * q + Suc (D div k)" by (simp add: q_def algebra_simps)
  show ?thesis unfolding big using dq dd by linarith
qed

datatype 'v band_trial = Band_Heavy | Band_Cut bool "'v set" "'v set" "'v set"

fun local_of :: "'v band_trial \<Rightarrow> 'v local_trial" where
  "local_of Band_Heavy = Heavy_Directions"
| "local_of (Band_Cut out A B N) = Light_Direction out A B"

locale band_divider = trace_divider V mass L E c D d pts
  for V :: "nat set" and mass L E c D d pts +
  fixes b :: nat
  assumes b_pos: "1 \<le> b" and L_band: "L = (2^b)^8"
    and D_lower: "d div 64 \<le> D" and D_upper: "16*D \<le> d"
begin

definition bG :: nat where "bG = 16*(2^b)^2"
definition bN :: nat where "bN = band_blocks L bG b (7*b)"
definition bS :: nat where "bS = 4*bG*bN"
definition bH :: nat where "bH = (384*L + bG - 1) div bG"
definition hS :: nat where "hS = 4*bG*bH"
definition lrad :: "nat \<Rightarrow> nat" where "lrad i = D*i div bS"
definition hvrad :: "nat \<Rightarrow> nat" where "hvrad i = D*(hS+i) div hS"
definition lw :: nat where "lw = D div (4*bN)"
definition hw :: nat where "hw = D div (4*bH)"
abbreviation "lt \<equiv> Suc (D div bS)"
abbreviation "ht \<equiv> Suc (D div hS)"

lemma params_pos: "0 < bG" "0 < bN" "0 < bS" "0 < bH" "0 < hS" "0 < L"
proof -
  show g: "0 < bG" by (simp add: bG_def)
  show n: "0 < bN" by (simp add: bN_def band_blocks_def)
  show "0 < bS" using g n by (simp add: bS_def)
  show l: "0 < L" using G.L_pos by simp
  have "bG \<le> 384*L + bG - 1" using l by simp
  then show h: "0 < bH" using g unfolding bH_def by (simp add: div_greater_zero_iff)
  show "0 < hS" using g h by (simp add: hS_def)
qed

lemma hvrad_mono: "i \<le> j \<Longrightarrow> hvrad i \<le> hvrad j"
  unfolding hvrad_def by (intro div_le_mono mult_le_mono2) simp

lemma hvrad_low: "D \<le> hvrad i"
proof -
  have "D*hS div hS \<le> D*(hS+i) div hS" by (intro div_le_mono mult_le_mono2) simp
  then show ?thesis using params_pos(5) by (simp add: hvrad_def)
qed

lemma hvrad_top: "hvrad hS = 2*D"
proof -
  have "D*(hS+hS) = (2*D)*hS" by (simp add: algebra_simps)
  then show ?thesis using params_pos(5) by (simp only: hvrad_def) simp
qed

lemma hvrad_le: "i \<le> hS \<Longrightarrow> hvrad i \<le> 2*D" using hvrad_mono[of i hS] hvrad_top by simp

lemma hvrad_step: "hvrad i + D div hS \<le> hvrad (Suc i)"
  using div_sum_le[of "D*(hS+i)" hS D] by (simp add: hvrad_def algebra_simps)

lemma caps:
  "2*d \<le> Suc (128*bS) * lt" "2*d \<le> Suc (512*bN) * Suc lw"
  "2*d \<le> Suc (128*hS) * ht" "2*d \<le> Suc (512*bH) * Suc hw"
proof -
  show "2*d \<le> Suc (128*bS) * lt" by (rule round_cap[OF params_pos(3) D_lower])
  show "2*d \<le> Suc (128*hS) * ht" by (rule round_cap[OF params_pos(5) D_lower])
  have "0 < 4*bN" "0 < 4*bH" using params_pos by simp_all
  from round_cap[OF this(1) D_lower] round_cap[OF this(2) D_lower]
  show "2*d \<le> Suc (512*bN) * Suc lw" "2*d \<le> Suc (512*bH) * Suc hw" by (simp_all add: lw_def hw_def)
qed

end

subsection \<open>Collecting cores and bands\<close>

text \<open>The collector keeps each core, pad and band. The outer merge alternates
  cores and bands, ending with the remainder on the outward side. It uses
  the reverse order on the inward side.\<close>

datatype 'v band_cover = Band_Center 'v | Band_Side bool "('v set \<times> 'v set \<times> 'v set) list" "'v set"

fun join_cut :: "bool \<Rightarrow> 'v set \<times> 'v set \<times> 'v set \<Rightarrow> 'v band_cover \<Rightarrow> 'v band_cover" where
  "join_cut out x (Band_Side side xs R) = Band_Side side (if out = side then x#xs else xs) R"
| "join_cut out x (Band_Center s) = Band_Center s"

fun band_collect :: "('v set \<Rightarrow> nat) \<Rightarrow> 'v set \<Rightarrow> ('v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v band_trial) \<Rightarrow>
    'v list \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v band_cover option" where
  "band_collect volume P trial [] U W =
     (if 4*volume U\<le>3*volume P then Some (Band_Side True [] U)
      else if 4*volume W\<le>3*volume P then Some (Band_Side False [] W) else None)"
| "band_collect volume P trial (s#ss) U W =
     (if 4*volume U\<le>3*volume P then Some (Band_Side True [] U)
      else if 4*volume W\<le>3*volume P then Some (Band_Side False [] W)
      else if s\<notin>U\<inter>W then band_collect volume P trial ss U W else
      case trial U W s of Band_Heavy \<Rightarrow> Some (Band_Center s)
       | Band_Cut out A B N \<Rightarrow> map_option (join_cut out (A,B,N))
           (if out then band_collect volume P trial ss (U-A) W else band_collect volume P trial ss U (W-A)))"

fun side_kids :: "bool \<Rightarrow> ('v set \<times> 'v set \<times> 'v set) list \<Rightarrow> 'v set \<Rightarrow> 'v set list" where
  "side_kids True xs R = map (fst \<circ> snd) xs @ [R]"
| "side_kids False xs R = R # rev (map (fst \<circ> snd) xs)"

fun project_cover :: "'v band_cover \<Rightarrow> 'v local_cover" where
  "project_cover (Band_Center s) = Heavy_Center s"
| "project_cover (Band_Side side xs R) = Light_Cover side (side_kids side xs R)"

fun side_outs :: "bool \<Rightarrow> ('v set \<times> 'v set \<times> 'v set) list \<Rightarrow> 'v set \<Rightarrow> (nat option \<times> 'v set) list" where
  "side_outs out [] R = [(Some 0, R)]"
| "side_outs True (x#xs) R = (Some 0, fst x) # (None, snd (snd x)) #
     map (\<lambda>(q,X). (map_option Suc q, X)) (side_outs True xs R)"
| "side_outs False (x#xs) R = side_outs False xs R @ [(None, snd (snd x)), (Some (Suc (length xs)), fst x)]"

lemma lt_mult_suc_div:
  assumes k: "0 < k" shows "(a::nat) < k * Suc (a div k)"
proof -
  have e: "a div k * k + a mod k = a" by (rule div_mult_mod_eq)
  have m: "a mod k < k" using k by simp
  have q: "k * Suc (a div k) = a div k * k + k" by (simp add: algebra_simps)
  show ?thesis unfolding q using e m by linarith
qed

lemma small_step:
  fixes f :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>j. f j \<le> f (Suc j)" and few: "f n - f 0 < n * Suc q"
  shows "\<exists>j<n. f (Suc j) - f j \<le> q"
proof (rule ccontr)
  assume "\<not> (\<exists>j<n. f (Suc j) - f j \<le> q)"
  then have big: "Suc q \<le> f (Suc j) - f j" if "j < n" for j using that by force
  have up: "f a \<le> f b" if "a \<le> b" for a b using lift_Suc_mono_le[of f, OF mono that] .
  have "m * Suc q \<le> f m - f 0" if "m \<le> n" for m using that
  proof (induction m)
    case (Suc m)
    have a: "m * Suc q \<le> f m - f 0" using Suc by simp
    have b: "Suc q \<le> f (Suc m) - f m" using big Suc.prems by simp
    have c: "f 0 \<le> f m" "f m \<le> f (Suc m)" using up[of 0 m] mono[of m] by simp_all
    show ?case using a b c by simp
  qed simp
  from this[of n] few show False by simp
qed

context band_divider
begin

subsection \<open>The heavy outcome\<close>

definition heavy_pick :: "nat \<Rightarrow> helem list \<Rightarrow> nat" where
  "heavy_pick T ps = (let s = (\<lambda>j. prefix_weight mass ps (hvrad j)) in
     case List.find (\<lambda>k. s (4*bG*Suc k) - s (4*bG*k) \<le> T div bH) [0..<bH] of None \<Rightarrow> 0
     | Some k \<Rightarrow> (case List.find (\<lambda>j. s (Suc j) - s j \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG] of
         None \<Rightarrow> 0 | Some j \<Rightarrow> j))"

definition band_heavy_node :: "nat set \<Rightarrow> nat \<Rightarrow> band_node" where
  "band_heavy_node P s = (let ps = pts True P s; qs = pts False P s; T = G.vol P;
     i = heavy_pick T ps; j = heavy_pick T qs;
     oc = prefix_ball ps (hvrad i); op = prefix_ball ps (hvrad (Suc i));
     ic = prefix_ball qs (hvrad j); ip = prefix_ball qs (hvrad (Suc j)) in
     Band_Node P [(op - ic, d), (op \<inter> ip, d div 2), (P - oc, d)] ht (128*hS)
       [(Some 0, oc - ic), (None, oc \<inter> prefix_band qs (hvrad j) hw), (Some 1, oc \<inter> ic),
        (None, prefix_band ps (hvrad i) hw), (Some 2, P - oc)] hw (512*bH))"

abbreviation kids_ok :: "nat set \<Rightarrow> (nat set \<times> nat) list \<Rightarrow> bool" where
  "kids_ok P ks \<equiv> (\<forall>(B,e)\<in>set ks. B \<subseteq> P \<and> 1 \<le> e \<and> e \<le> d \<and> (8*G.vol B \<le> 7*G.vol P \<or> 2*e \<le> d) \<and>
      call_inv E c B e) \<and> G.vol P \<le> (\<Sum>(B,e)\<leftarrow>ks. G.vol B) \<and>
    (\<Sum>(B,e)\<leftarrow>ks. Phi (real L) (real (G.vol B)) (real e)) \<le> Phi (real L) (real (G.vol P)) (real d)"

lemma seeded_kids:
  assumes P: "P \<subseteq> V" and P_ne: "P \<noteq> {}" and inv: "call_inv E c P d"
    and nests: "oc \<subseteq> opad" "ic \<subseteq> ipad" and subs: "opad \<subseteq> P" "ipad \<subseteq> P"
    and big_o: "(G.vol P + 7) div 8 \<le> G.vol oc"
    and big_i: "(G.vol P + 7) div 8 \<le> G.vol ic"
    and thin: "G.vol opad - G.vol oc \<le> G.vol P div (384*L)" "G.vol ipad - G.vol ic \<le> G.vol P div (384*L)"
    and mid: "call_inv E c (opad \<inter> ipad) (d div 2)"
    and ref: "padded_refinement E c ht P [opad-ic,opad \<inter> ipad,P-oc]"
  shows "kids_ok P [(opad-ic,d),(opad \<inter> ipad,d div 2),(P-oc,d)]"
proof -
  let ?A = "opad - ic" and ?B = "opad \<inter> ipad" and ?C = "P - oc"
  note dv = diam
  note cost = G.heavy_children[unfolded G.h_def, OF P P_ne diam nests(1) subs(1) nests(2) subs(2) big_o big_i thin]
  have cover: "G.vol P \<le> G.vol ?A + G.vol ?B + G.vol ?C" using padded_mass[OF ref P] by simp
  have ordinary: "call_inv E c X d" if "X \<subseteq> P" for X
    by (rule call_inv_mono[OF inv that G.finite_sub[OF P] order_refl])
  show ?thesis using subs cost(1,2) mid ordinary[of ?A] ordinary[of ?C] dv cover cost(3)
    by (auto simp: Diff_subset_conv)
qed

subsection \<open>The layout of one call\<close>

definition band_shape :: "(nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial) \<Rightarrow> nat set \<Rightarrow> band_node" where
  "band_shape tr P = (case band_collect G.vol P (tr P) (sorted_list_of_set P) P P of
      Some (Band_Center s) \<Rightarrow> band_heavy_node P s
    | Some (Band_Side side xs R) \<Rightarrow>
        Band_Node P (map (\<lambda>B. (B, d)) (side_kids side xs R)) lt (128*bS) (side_outs side xs R) lw (512*bN)
    | None \<Rightarrow> Band_Node P [] 1 0 [] 0 0)"

end

end
