section \<open>What a wide search certifies\<close>
theory Batch_Decision
  imports Batch_Seeds
begin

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

context band_csr
begin

theorem target_decision:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and P: "P \<subseteq> A"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
    and hit: "Z \<in> set (targets X (2^e) A)" and go: "G.vol Z < 2 * G.vol (Z \<inter> P)"
  shows "case batch_search X e (Z \<inter> P) P of
     None \<Rightarrow> (\<forall>out. G.vol X < 4 * G.vol (seeded_balls.ball E c P (Z \<inter> P) out D))
   | Some z \<Rightarrow> (\<exists>q. wide_receipt E c P (Z \<inter> P) G.vol (G.vol X) D B.bG
           (capped_count L B.bG (Suc e)) L z q)"
proof -
  have large: "G.vol X < 2^(2^e+1) * G.vol Z" using target_compact[OF X inv A hit] by blast
  have fin: "finite P" by (rule G.finite_sub) (use X A P in blast)
  have v: "G.vol = sum ((!) mass)" by (simp add: G.vol_def[abs_def])
  show ?thesis by (rule seed_search_post[OF fin v Int_lower2 _ _ M
      seed_deficit[OF e large go] order_refl]) (use B.params_pos in auto)
qed

end

end
