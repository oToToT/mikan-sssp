section \<open>One seeded search certifies two widths\<close>
theory Nested_Decision
  imports Batch_Decision Nested_Block
begin

context seeded_balls
begin

definition nested_direction where
  "nested_direction vol M L G g n =
    (let rad = grid D (4*G*n); sz = vol \<circ> ball \<circ> rad in
      case nested_pick L M G g sz (\<lambda>z. M < 4*z) n of
        Some (Light_Cut k i) \<Rightarrow> Some (as_cut (rad i) (rad (Suc i)), sz (4*G*Suc k))
      | _ \<Rightarrow> None)"

lemma nested_direction_removes:
  assumes "S \<subseteq> U" "nested_direction vol M L G g n = Some (z,m)"
  shows "after_wide_cut U (Some z) \<inter> S = {}"
  using assms(2) cut_removes_seed[OF assms(1)] unfolding nested_direction_def Let_def
  by (auto split: option.splits band_choice.splits)

end

definition nested_search where
  "nested_search E c D vol M L G g n S P =
    first_light (seeded_balls.nested_direction E c P S True D vol M L G g n)
      (seeded_balls.nested_direction E c P S False D vol M L G g n)"

lemma nested_search_removes:
  assumes "S \<subseteq> P" "nested_search E c D vol M L G g n S P = Some z"
  shows "after_wide_cut P (Some z) \<inter> S = {}"
  using first_light_Some[OF assms(2)[unfolded nested_search_def]]
  by (meson seeded_balls.nested_direction_removes[OF assms(1)])

context seeded_balls
begin

lemma nested_direction_decides:
  fixes vol :: "nat set \<Rightarrow> nat" and G L M n :: nat and rad sz :: "nat \<Rightarrow> nat"
  assumes F: "finite U" and v: "vol = sum m" and S: "S \<subseteq> U"
    and pos: "0 < L" "0 < g" "0 < M" "0 < r" and ratio: "G = 2*g*r"
    and start: "M < vol S * 2^(2^e)" and n: "capped_count (2*L) G e \<le> n"
  defines "rad \<equiv> grid D (4*G*n)" and "sz \<equiv> vol \<circ> ball \<circ> rad"
  shows "case nested_direction vol M L G g n of
     None \<Rightarrow> M < 4 * vol (ball D)
   | Some (z,q) \<Rightarrow> (\<exists>i. i+G \<le> 4*G*n \<and> G \<le> i \<and>
       z = as_cut (rad i) (rad (Suc i)) \<and> band_cut_test L M G sz i \<and> band_cut_test L M g sz i \<and>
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
  obtain z where result: "nested_pick L M G g sz ?cap n = Some z"
    and spec: "case z of Heavy_Block k \<Rightarrow> k<n \<and> ?cap (sz (4*G*Suc k))
    | Light_Cut k i \<Rightarrow> k<n \<and> \<not> ?cap (sz (4*G*Suc k)) \<and>
      4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L M g sz i \<and> band_cut_test L M G sz i \<and>
      sz (4*G*Suc k) \<le> 2 * sz i"
  proof -
    have mono: "sz i \<le> sz (Suc i)" for i by (rule inc) simp
    have high: "M < 4*q" if "M \<le> 2*q" for q using that pos(3) by arith
    from nested_pick_total[where s=sz and heavy="?cap", OF pos(1,2,4) ratio p mono begins n high]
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
    then show ?thesis unfolding nested_direction_def Let_def rad_def[symmetric] sz_def[symmetric] result Heavy_Block by simp
  next
    case (Light_Cut k i)
    have data: "Suc k \<le> n" "4 * sz (4*G*Suc k) \<le> M"
      "4*G*k+G \<le> i" "i < 4*G*k+3*G" "band_cut_test L M G sz i" "band_cut_test L M g sz i"
      "sz (4*G*Suc k) \<le> 2 * sz i" using spec Light_Cut by simp_all
    have hi: "i+G \<le> 4*G*Suc k" and lo: "G \<le> i" using data(3,4)
      by (simp only: mult_Suc_right; arith)+
    have i: "i+G \<le> 4*G*n" by (rule order_trans[OF hi mult_le_mono2[OF data(1)]])
    have "sz i \<le> sz (4*G*Suc k)" by (rule inc) (use hi in arith)
    then have cap: "4 * sz i \<le> M" using data(2) by arith
    show ?thesis unfolding nested_direction_def Let_def rad_def[symmetric] sz_def[symmetric] result Light_Cut
      by (simp only: option.case band_choice.case prod.case; intro exI[of _ i] conjI i lo refl data cap)
  qed
qed

lemma nested_direction_receipt:
  fixes vol :: "nat set \<Rightarrow> nat" and G L M n :: nat
  assumes F: "finite U" and v: "vol = sum m" and S: "S \<subseteq> U"
    and pos: "0 < L" "0 < g" "0 < M" "0 < r" and ratio: "G = 2*g*r"
    and start: "M < vol S * 2^(2^e)" and n: "capped_count (2*L) G e \<le> n"
    and hit: "nested_direction vol M L G g n = Some (z,q)"
  shows "wide_receipt E c U S vol M D G n L z q \<and>
    wide_receipt E c U S vol M D g (2*r*n) L z q"
proof -
  let ?k = "4*G*n"
  let ?R = "grid D ?k"
  let ?s = "vol \<circ> ball \<circ> ?R"
  obtain i where i: "i+G \<le> ?k" "G \<le> i" "z = as_cut (?R i) (?R (Suc i))"
      "band_cut_test L M G ?s i" "band_cut_test L M g ?s i" "4 * ?s i \<le> M" "q \<le> 2 * ?s i"
    using nested_direction_decides[OF F v S pos ratio start n] unfolding hit by (simp only: option.case prod.case; blast)
  have "2*g*1 \<le> 2*g*r" by (rule mult_le_mono2) (use pos(4) in simp)
  then have G: "0 < G" "g \<le> G" using ratio pos(2) by arith+
  have eq: "4*g*(2*r*n) = ?k" by (simp only: ratio mult_ac)
  have j: "i+g \<le> ?k" "g \<le> i" using G(2) i(1,2) by arith+
  show ?thesis
    by (intro conjI, rule tested_receipt[OF F v S pos(1) G(1) pos(3) start i(1-4,6,7)],
        rule tested_receipt[where i=i, OF F v S pos(1-3) start]) (simp_all only: eq j i)
qed

end

lemma nested_search_post:
  fixes vol :: "nat set \<Rightarrow> nat"
  assumes F: "finite U" and v: "vol = sum m" and S: "S \<subseteq> U"
    and pos: "0 < L" "0 < g" "0 < M" "0 < r" and ratio: "G = 2*g*r"
    and start: "M < vol S * 2^(2^e)" and n: "capped_count (2*L) G e \<le> n"
  shows "case nested_search E c D vol M L G g n S U of
     None \<Rightarrow> (\<forall>out. M < 4 * vol (seeded_balls.ball E c U S out D))
   | Some z \<Rightarrow> (\<exists>q. wide_receipt E c U S vol M D G n L z q \<and>
       wide_receipt E c U S vol M D g (2*r*n) L z q)"
proof -
  let ?f = "\<lambda>out. seeded_balls.nested_direction E c U S out D vol M L G g n"
  have heavy: "M < 4 * vol (seeded_balls.ball E c U S out D)" if "?f out = None" for out
    using seeded_balls.nested_direction_decides[where E=E and c=c and D=D and outward=out,
      OF F v S pos ratio start n] by (simp only: that option.case)
  show ?thesis
  proof (cases "nested_search E c D vol M L G g n S U")
    case None
    have "?f True = None" "?f False = None"
      using None unfolding nested_search_def by (cases "?f True"; cases "?f False"; auto)+
    then show ?thesis unfolding None option.case using heavy by (intro allI; case_tac out; auto)
  next
    case (Some z)
    obtain q where q: "?f True = Some (z,q) \<or> ?f False = Some (z,q)"
      using first_light_Some[OF Some[unfolded nested_search_def]] by blast
    show ?thesis unfolding Some option.case
      by (intro exI[of _ q]) (use q in \<open>meson seeded_balls.nested_direction_receipt[OF F v S pos ratio start n]\<close>)
  qed
qed

end
