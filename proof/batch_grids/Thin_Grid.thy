section \<open>Thin cuts using the same shells on both grids\<close>
theory Thin_Grid
  imports Capped_Geometry
begin

context band_csr
begin

lemma heavy_grid_length: "B.hS = 4*(384*L)"
proof -
  have factor: "384*L = (24*Gr.x^6)*B.bG"
    unfolding L_band B.bG_def
    by (simp add: mult_ac mult.left_commute[of 24] mult.left_commute[of 16])
  have p: "B.bG \<noteq> 0" using B.params_pos(1) by simp
  have rem: "(B.bG-1) div B.bG = 0" using p by simp
  have eq: "384*L+B.bG-1 = (B.bG-1)+(24*Gr.x^6)*B.bG" using factor p by arith
  have "B.bH = 24*Gr.x^6" unfolding B.bH_def eq div_mult_self1[OF p] rem by simp
  then show ?thesis using factor by (simp only: B.hS_def mult_ac)
qed

end

text \<open>The number of heavy shells is independent of the peel
  width. Thus we can reuse the radii, the skin cost and the proof of
  conservation. The block boundaries and the chosen cut do change.\<close>

locale thin_grid = band_csr V mass L N st to eid cst E c D d arrange b
  for V mass L N st to eid cst E c D d arrange b +
  fixes width blocks :: nat
  assumes wp: "0 < width" and hp: "0 < blocks"
    and grid_size: "width * blocks = 384*L"
begin

abbreviation "peel \<equiv> D div (4*blocks)"

lemma length: "B.hS = 4*width*blocks"
  by (simp only: heavy_grid_length mult.assoc grid_size)

lemma peel_step: "B.hvrad i + peel \<le> B.hvrad (i+width)"
proof -
  have p: "peel = D*width div B.hS" using wp by (simp add: length mult_ac)
  show ?thesis unfolding B.hvrad_def p
    using div_sum_le[of "D*(B.hS+i)" B.hS "D*width"] by (simp add: algebra_simps)
qed

lemma peel_rounds: "2*d \<le> Suc (512*blocks) * Suc peel"
  using round_cap[where k="4*blocks", OF _ D_lower] hp by simp

definition thin_pick :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "thin_pick T s = (case List.find (\<lambda>k. s (4*width*Suc k) - s (4*width*k) \<le> T div blocks) [0..<blocks] of None \<Rightarrow> 0
     | Some k \<Rightarrow> (case List.find (\<lambda>j. s (Suc j) - s j \<le> T div blocks div (2*width)) [4*width*k+width..<4*width*k+3*width] of
         None \<Rightarrow> 0 | Some j \<Rightarrow> j))"

lemma thin_pick_found:
  fixes s :: "nat \<Rightarrow> nat"
  assumes top: "s B.hS \<le> T" and mono: "\<And>j. s j \<le> s (Suc j)"
  shows "\<exists>k<blocks. 4*width*k+width \<le> thin_pick T s \<and> thin_pick T s < 4*width*k+3*width \<and>
    s (Suc (thin_pick T s)) - s (thin_pick T s)
      \<le> T div blocks div (2*width) \<and>
    s (4*width*Suc k) - s (4*width*k) \<le> T div blocks"
proof -
  have up: "s a \<le> s b" if "a \<le> b" for a b using lift_Suc_mono_le[of s, OF mono that] .
  have bh: "T < blocks * Suc (T div blocks)" by (rule lt_mult_suc_div[OF hp])
  let ?f = "\<lambda>k. s (4*width*k)"
  have fmono: "?f k \<le> ?f (Suc k)" for k by (rule up) simp
  have "?f blocks - ?f 0 \<le> T" using top by (simp add: length mult.assoc)
  then have "\<exists>k<blocks. ?f (Suc k) - ?f k \<le> T div blocks" using small_step[of ?f blocks "T div blocks", OF fmono] bh by simp
  then obtain k where fk: "List.find (\<lambda>k. s (4*width*Suc k) - s (4*width*k) \<le> T div blocks) [0..<blocks] = Some k"
    by (cases "List.find (\<lambda>k. s (4*width*Suc k) - s (4*width*k) \<le> T div blocks) [0..<blocks]") (auto simp: find_None_iff)
  have k: "k < blocks" "s (4*width*Suc k) - s (4*width*k) \<le> T div blocks" using fk by (auto dest: find_Some_iff[THEN iffD1])
  let ?g = "\<lambda>j. s (4*width*k+width+j)"
  have gmono: "?g j \<le> ?g (Suc j)" for j by (rule up) simp
  have "?g (2*width) - ?g 0 \<le> s (4*width*Suc k) - s (4*width*k)"
  proof -
    have "s (4*width*k) \<le> ?g 0" "?g (2*width) \<le> s (4*width*Suc k)" by (rule up; simp)+
    then show ?thesis by simp
  qed
  moreover have "T div blocks < 2*width * Suc (T div blocks div (2*width))" by (rule lt_mult_suc_div) (use wp in simp)
  ultimately have "\<exists>j<2*width. ?g (Suc j) - ?g j \<le> T div blocks div (2*width)"
    using small_step[of ?g "2*width" "T div blocks div (2*width)", OF gmono] k(2) by simp
  then obtain j where j: "j < 2*width" "s (Suc (4*width*k+width+j)) - s (4*width*k+width+j) \<le> T div blocks div (2*width)" by auto
  have "\<exists>i\<in>set [4*width*k+width..<4*width*k+3*width]. s (Suc i) - s i \<le> T div blocks div (2*width)"
    using j by (intro bexI[of _ "4*width*k+width+j"]) auto
  then obtain i where fi: "List.find (\<lambda>i. s (Suc i) - s i \<le> T div blocks div (2*width)) [4*width*k+width..<4*width*k+3*width] = Some i"
    by (cases "List.find (\<lambda>i. s (Suc i) - s i \<le> T div blocks div (2*width)) [4*width*k+width..<4*width*k+3*width]")
      (auto simp: find_None_iff)
  have i: "i \<in> set [4*width*k+width..<4*width*k+3*width]" "s (Suc i) - s i \<le> T div blocks div (2*width)"
    using fi by (auto dest: find_Some_iff[THEN iffD1])
  have pick: "thin_pick T s = i" by (simp only: thin_pick_def fk fi option.case)
  show ?thesis using k i unfolding pick by auto
qed

definition thin_index where
  "thin_index P T out = thin_pick (G.vol P) (\<lambda>i. G.vol (set_ball P T out (B.hvrad i)))"

abbreviation "inner_rad P T out \<equiv> B.hvrad (thin_index P T out)"
abbreviation "outer_rad P T out \<equiv> B.hvrad (Suc (thin_index P T out))"
abbreviation "inner_ball P T out \<equiv> set_ball P T out (inner_rad P T out)"
abbreviation "outer_ball P T out \<equiv> set_ball P T out (outer_rad P T out)"
abbreviation "threshold_at P T out \<equiv> set_level out (inner_rad P T out)"
abbreviation "extra_at P T out \<equiv> outer_rad P T out - inner_rad P T out"

lemma direction_post:
  assumes PV: "P \<subseteq> V" and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P T ori D)"
  shows "inner_rad P T out + D div B.hS \<le> outer_rad P T out"
    "outer_rad P T out \<le> 2*D"
    "inner_ball P T out \<subseteq> outer_ball P T out" "outer_ball P T out \<subseteq> P"
    "(G.vol P + 7) div 8 \<le> G.vol (inner_ball P T out)"
    "G.vol (outer_ball P T out)-G.vol (inner_ball P T out) \<le> G.vol P div (384*L)"
    "G.vol (band peel (set_height P T out) (threshold_at P T out) P) \<le> G.vol P div blocks"
proof -
  interpret S: seeded_balls E c P T out D .
  let ?i = "thin_index P T out"
  let ?s = "\<lambda>j. G.vol (S.ball (B.hvrad j))"
  have mono: "?s j \<le> ?s (Suc j)" for j
    by (rule G.vol_mono[OF S.ball_mono[OF B.hvrad_mono]]) (use S.ball_sub PV in auto)
  have top: "?s B.hS \<le> G.vol P" by (rule G.vol_mono[OF S.ball_sub PV])
  obtain k where k: "k < blocks" "4*width*k+width \<le> ?i" "?i < 4*width*k+3*width"
    "?s (Suc ?i) - ?s ?i \<le> G.vol P div blocks div (2*width)"
    "?s (4*width*Suc k)-?s (4*width*k) \<le> G.vol P div blocks"
    using thin_pick_found[where s="?s", OF top mono] unfolding thin_index_def by blast
  have lim: "4*width*Suc k \<le> B.hS" unfolding length by (rule mult_le_mono2) (use k in simp)
  show step: "inner_rad P T out + D div B.hS \<le> outer_rad P T out" by (rule B.hvrad_step)
  show "outer_rad P T out \<le> 2*D" by (rule B.hvrad_le) (use k(3) lim in simp)
  show "inner_ball P T out \<subseteq> outer_ball P T out" by (rule S.ball_mono) (use step in arith)
  show "outer_ball P T out \<subseteq> P" by (rule S.ball_sub)
  have cap: "G.vol P \<le> 8 * G.vol (S.ball D)" by (rule big)
  have "G.vol (S.ball D) \<le> ?s ?i"
    by (rule G.vol_mono[OF S.ball_mono[OF B.hvrad_low] subset_trans[OF S.ball_sub PV]])
  then show "(G.vol P + 7) div 8 \<le> G.vol (inner_ball P T out)"
    using cap by (simp flip: less_Suc_eq_le add: div_less_iff_less_mult; arith)
  have "G.vol P div blocks div (2*width) = G.vol P div (blocks*(2*width))" by (simp add: div_mult2_eq)
  also have "\<dots> \<le> G.vol P div (384*L)" by (rule div_le_mono2) (use B.params_pos grid_size[unfolded mult.commute[of width blocks]] in simp_all)
  finally show "G.vol (outer_ball P T out)-G.vol (inner_ball P T out) \<le> G.vol P div (384*L)" using k(4) by arith
  have lo: "B.hvrad (4*width*k)+peel \<le> B.hvrad ?i"
    by (rule order_trans[OF peel_step B.hvrad_mono[OF k(2)]])
  have hi: "B.hvrad ?i+peel \<le> B.hvrad (4*width*Suc k)"
    by (rule order_trans[OF peel_step B.hvrad_mono]) (use k(3) in simp)
  have v: "G.vol = sum ((!) mass)" by (simp add: G.vol_def[abs_def])
  have abs: "P \<inter> S.ball j = S.ball j" for j using S.ball_sub[of j] by blast
  note vol = S.restricted_band_volume[OF G.finite_sub[OF PV] v subset_refl lo hi B.hvrad_le[OF lim]]
  show "G.vol (band peel (set_height P T out) (threshold_at P T out) P) \<le> G.vol P div blocks"
    by (rule order_trans[OF vol[unfolded abs] k(5)])
qed

definition thin_plan where
  "thin_plan P T = Deep_Cut (set_height P T True) (threshold_at P T True) True (extra_at P T True)
    (Deep_Cut (set_height P T False) (threshold_at P T False) False (extra_at P T False)
        (Deep_Leaf d) (Deep_Leaf (d div 2))) (Deep_Leaf d)"

definition thin_node where
  "thin_node P T = deep_band_node P (thin_plan P T) B.ht peel (128*B.hS) (512*blocks)"

lemma thin_plan_children:
  assumes PV: "P \<subseteq> V" and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P T ori D)"
  shows "deep_plan_ok E c B.ht P (thin_plan P T)"
    "deep_children P (thin_plan P T) =
      [(outer_ball P T True - inner_ball P T False,d),
       (outer_ball P T True \<inter> outer_ball P T False,d div 2),(P - inner_ball P T True,d)]"
proof -
  interpret Out: seeded_balls E c P T True D .
  interpret In: seeded_balls E c P T False D .
  let ?K = "outer_ball P T True"
  note os = direction_post[where out=True, OF PV big]
  note ins = direction_post[where out=False, OF PV big]
  have ro: "inner_rad P T True \<le> outer_rad P T True" using os(1) by arith
  have ri: "inner_rad P T False \<le> outer_rad P T False" using ins(1) by arith
  have lo: "low_pad P Out.height (threshold_at P T True) True (extra_at P T True) = ?K"
    and hi: "high_pad P Out.height (threshold_at P T True) True (extra_at P T True) = P - inner_ball P T True"
    using Out.wide_ball_children[OF subset_refl ro os(2)]
    by (simp_all add: Int_absorb1[OF Out.ball_sub])
  have cuts: "low_pad ?K In.height (threshold_at P T False) False (extra_at P T False) = ?K - inner_ball P T False"
    "high_pad ?K In.height (threshold_at P T False) False (extra_at P T False) = ?K \<inter> outer_ball P T False"
    using In.wide_ball_children[OF os(4) ri ins(2)] by auto
  show "deep_children P (thin_plan P T) =
      [(outer_ball P T True - inner_ball P T False,d),
       (outer_ball P T True \<inter> outer_ball P T False,d div 2),(P - inner_ball P T True,d)]"
    by (simp only: thin_plan_def deep_children.simps lo hi cuts; simp)
  have ris: "rises E c ?K In.height" by (rule rises_mono[OF In.height_rises os(4)])
  have width: "B.ht \<le> Suc (extra_at P T True)" "B.ht \<le> Suc (extra_at P T False)"
    using os(1) ins(1) by arith+
  show "deep_plan_ok E c B.ht P (thin_plan P T)"
    by (simp only: thin_plan_def deep_plan_ok.simps lo Out.height_rises ris width; simp)
qed

theorem thin_post:
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and ne: "P \<noteq> {}"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P T ori D)"
    and compact_seed: "directed_balls.compact_at (walk_radius E c X) D u T"
    and inv: "call_inv E c X d" and scale: "32*D \<le> d"
  shows "node_domain (thin_node P T) = P"
    "band_lawful E c d (thin_node P T)"
    "B.kids_ok P (node_kids (thin_node P T))"
proof -
  have PV: "P \<subseteq> V" using P X by blast
  note plan = thin_plan_children[OF PV big]
  show "node_domain (thin_node P T) = P" by (simp add: thin_node_def deep_band_node_def)
  show "band_lawful E c d (thin_node P T)" unfolding thin_node_def
    by (rule deep_band_lawful[OF plan(1) _ B.caps(3) peel_rounds]) simp
  have call: "call_inv E c P d" by (rule call_inv_mono[OF inv P G.finite_sub[OF X] order_refl])
  note os = direction_post[where out=True, OF PV big]
  note ins = direction_post[where out=False, OF PV big]
  have mid: "call_inv E c (outer_ball P T True \<inter> outer_ball P T False) (d div 2)"
    by (rule seeded_middle[OF P subset_refl compact_seed _ scale],
        rule Int_mono[OF seeded_balls.ball_mono[OF os(2)] seeded_balls.ball_mono[OF ins(2)]])
  have ref: "padded_refinement E c B.ht P [outer_ball P T True - inner_ball P T False,
      outer_ball P T True \<inter> outer_ball P T False, P - inner_ball P T True]"
    using deep_plan_padded[OF plan(1)] by (simp only: plan(2) list.map fst_conv)
  have kids: "node_kids (thin_node P T) = deep_children P (thin_plan P T)"
    by (simp add: thin_node_def deep_band_node_def)
  show "B.kids_ok P (node_kids (thin_node P T))"
    unfolding kids plan(2)
    by (rule B.seeded_kids[OF PV ne call os(3) ins(3) os(4) ins(4) os(5) ins(5) os(6) ins(6) mid ref])
qed

end

context band_csr
begin

sublocale Inner: thin_grid V mass L N st to eid cst E c D d arrange b Gr.G0 Gr.H0
  by (rule thin_grid.intro[OF band_csr_axioms], rule thin_grid_axioms.intro)
    (use Gr.balances in \<open>simp_all add: L_band\<close>)

sublocale Wide: thin_grid V mass L N st to eid cst E c D d arrange b Gr.G1 Gr.H1
  by (rule thin_grid.intro[OF band_csr_axioms], rule thin_grid_axioms.intro)
    (use Gr.balances in \<open>simp_all add: L_band\<close>)

end
subsection \<open>Charging the heavy ending with either peel width\<close>

context thin_grid
begin

lemma thin_copy_price:
  assumes M: "batch_v P \<le> 8*C"
  shows "2 * real (G.vol P div blocks) \<le> real width*C/(6*real L)"
    "2 * real (G.vol P div (384*L)) \<le> C/(12*real L)"
proof -
  have p: "0 < real L" "0 < real blocks" using B.params_pos hp by simp_all
  have g: "0 \<le> C" using M by linarith
  have bound: "384*real L \<le> real width*real blocks"
    using of_nat_eq_iff[where 'a=real, THEN iffD2, OF grid_size] by simp
  have "2 * real (G.vol P div blocks) \<le> 2 * (batch_v P / real blocks)"
    by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> real width*batch_v P/(192*real L)"
    using mult_right_mono[OF bound, of "batch_v P"] p by (simp add: field_simps mult_ac)
  also have "\<dots> \<le> real width*(32*C)/(192*real L)"
    by (intro divide_right_mono mult_left_mono) (use M g in linarith)+
  also have "\<dots> = real width*C/(6*real L)" by (simp add: field_simps)
  finally show "2 * real (G.vol P div blocks) \<le> real width*C/(6*real L)" .
  have "2 * real (G.vol P div (384*L)) \<le> 2*(batch_v P / real (384*L))"
    by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> C/(12*real L)" using p M g by (simp add: field_simps; linarith)
  finally show "2 * real (G.vol P div (384*L)) \<le> C/(12*real L)" .
qed

theorem thin_node_bill:
  assumes PV: "P \<subseteq> V" and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P T ori D)"
    and M: "batch_v P \<le> 8*C"
  shows "real (merge_bill G.vol (thin_node P T)) \<le>
    real (Suc (128*(4*width*blocks)))*(2*(real width*C/(6*real L))+C/(12*real L)) +
    real (Suc (512*blocks))*(2*batch_v P+real width*C/(6*real L))"
proof -
  note os = direction_post[where out=True, OF PV big]
  note ins = direction_post[where out=False, OF PV big]
  note plan = thin_plan_children[OF PV big]
  let ?A = "{v\<in>P. set_height P T True v \<le> threshold_at P T True}"
  let ?Z = "\<lambda>Q out. band peel (set_height P T out) (threshold_at P T out) Q"
  have un: "{v\<in>R. h v \<le> r} \<union> {v\<in>R. r < h v} = R" for R and h :: "nat \<Rightarrow> int" and r by auto
  have z: "G.vol (?Z ?A False) \<le> G.vol (?Z P False)"
    by (rule G.vol_mono) (use PV in \<open>auto simp: band_def\<close>)
  have bound: "B.peel_mass peel P (thin_plan P T) \<le> 2 * (G.vol P div blocks)"
    using z ins(7) os(7) by (simp only: thin_plan_def deep_exact.simps exact_peels_simps verts.simps un
      list.map sum_list.Cons sum_list.Nil append_Nil append_Cons; arith)
  have peel: "real (B.peel_mass peel P (thin_plan P T)) \<le> real width*C/(6*real L)"
    using of_nat_mono[OF bound, where 'a=real] thin_copy_price(1)[OF M] by simp
  have total: "(\<Sum>x\<leftarrow>deep_children P (thin_plan P T). G.vol (fst x)) \<le> G.vol P + 2*(G.vol P div (384*L))"
    using seed_overlap[OF PV os(3,4) ins(3,4)] os(6) ins(6)
    by (simp only: plan(2) list.map sum_list.Cons sum_list.Nil fst_conv; arith)
  have excess: "(\<Sum>x\<leftarrow>deep_children P (thin_plan P T). batch_v (fst x))-batch_v P \<le> C/(12*real L)"
    using of_nat_mono[OF total, where 'a=real] thin_copy_price(2)[OF M]
    by (simp only: of_nat_add of_nat_mult of_nat_numeral real_sum_list; linarith)
  show ?thesis unfolding thin_node_def length
    by (rule B.deep_merge_bill_real_bound[OF PV plan(1) peel excess, unfolded length])
qed

end

end
