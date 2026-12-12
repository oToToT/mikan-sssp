section \<open>The heavy ending in the current remainder\<close>
theory Batch_Heavy
  imports Batch_Wide_Bill
begin

context band_divider
begin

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
  have diffs: "G.vol (P-oc)=G.vol P-G.vol oc" "G.vol (P-ic)=G.vol P-G.vol ic"
    by (rule G.vol_diff, use nests subs in blast, rule P, rule G.vol_diff, use nests subs in blast, rule P)
  have side1: "G.vol ?A\<le>G.vol (P-ic)" by (rule G.vol_mono) (use P subs in auto)
  have compl: "8*(x-z)\<le>7*x" if "x\<le>8*z" for x z :: nat using that by arith
  have bo: "G.vol P\<le>8*G.vol oc" "G.vol P\<le>8*G.vol ic" using big_o big_i by presburger+
  have small_o: "8*(G.vol P-G.vol oc)\<le>7*G.vol P" by (rule compl[OF bo(1)])
  have small_i: "8*(G.vol P-G.vol ic)\<le>7*G.vol P" by (rule compl[OF bo(2)])
  have side: "8*G.vol ?A\<le>7*G.vol P" "8*G.vol ?C\<le>7*G.vol P"
    using side1[unfolded diffs(2)] small_i small_o by (simp only: diffs; linarith)+
  let ?kids = "[Call ?A d [], Call ?B (d div 2) [], Call ?C d []]"
  have hv: "G.heavy_split P d ?kids"
    unfolding G.heavy_split_def
    apply (rule exI[of _ oc], rule exI[of _ opad], rule exI[of _ ic], rule exI[of _ ipad],
      rule exI[of _ "Call ?A d []"], rule exI[of _ "Call ?B (d div 2) []"], rule exI[of _ "Call ?C d []"])
    using nests subs big_o big_i thin by (simp add: G.h_def)
  have subpieces: "?A\<subseteq>V" "?B\<subseteq>V" "?C\<subseteq>V" using P subs by blast+
  have dv: "2 \<le> d" "d \<le> 4*card V" using diam by simp_all
  have leaf: "G.wf (Call X j [])" if "X\<subseteq>V" "1\<le>j" "j\<le>4*card V" for X j
    by (rule G.wf.intros) (use that in auto)
  have child: "\<forall>k\<in>set ?kids. G.wf k" using subpieces dv by (auto intro!: leaf)
  have wf: "G.wf (Call P d ?kids)" by (rule G.wf.intros) (use P dv hv child P_ne in auto)
  have price: "Phi L (G.vol ?A) d + Phi L (G.vol ?B) (d div 2) + Phi L (G.vol ?C) d \<le> Phi L (G.vol P) d"
    using G.children_phi[OF wf] by (simp add: G.phi_def add.assoc)
  \<comment> \<open>Children.\<close>
  have cover: "G.vol P \<le> G.vol ?A + G.vol ?B + G.vol ?C" using padded_mass[OF ref P] by simp
  have ordinary: "call_inv E c X d" if "X \<subseteq> P" for X
    by (rule call_inv_mono[OF inv that G.finite_sub[OF P] order_refl])
  show ?thesis using subs side mid ordinary[of ?A] ordinary[of ?C] dv cover price
    by (auto simp: Diff_subset_conv)
qed

end

context band_csr
begin

abbreviation "set_ball P T out \<equiv> seeded_balls.ball E c P T out"
abbreviation "set_height P T out \<equiv> seeded_balls.height E c P T out D"
abbreviation "set_level out \<equiv> seeded_balls.level out"
definition heavy_index where
  "heavy_index P T out = B.heavy_pick_on (G.vol P) (\<lambda>i. G.vol (set_ball P T out (B.hvrad i)))"

abbreviation "start_radius P T out \<equiv> B.hvrad (heavy_index P T out)"
abbreviation "end_radius P T out \<equiv> B.hvrad (Suc (heavy_index P T out))"
abbreviation "set_core P T out \<equiv> set_ball P T out (start_radius P T out)"
abbreviation "set_pad P T out \<equiv> set_ball P T out (end_radius P T out)"
abbreviation "set_threshold P T out \<equiv> set_level out (start_radius P T out)"
abbreviation "set_extra P T out \<equiv> end_radius P T out - start_radius P T out"

lemma heavy_direction:
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and big: "heavy_seed X P T"
  shows "start_radius P T out + D div B.hS \<le> end_radius P T out"
    "end_radius P T out \<le> 2*D"
    "set_core P T out \<subseteq> set_pad P T out" "set_pad P T out \<subseteq> P"
    "(G.vol P + 7) div 8 \<le> G.vol (set_core P T out)"
    "G.vol (set_pad P T out)-G.vol (set_core P T out) \<le> G.vol P div (384*L)"
    "G.vol (band B.hw (set_height P T out) (set_threshold P T out) P) \<le> G.vol P div B.bH"
proof -
  interpret S: seeded_balls E c P T out D .
  let ?i = "heavy_index P T out"
  let ?s = "\<lambda>j. G.vol (S.ball (B.hvrad j))"
  have PV: "P \<subseteq> V" using X P by blast
  have mono: "?s j \<le> ?s (Suc j)" for j
    by (rule G.vol_mono[OF S.ball_mono[OF B.hvrad_mono]]) (use S.ball_sub PV in auto)
  have top: "?s B.hS \<le> G.vol P" by (rule G.vol_mono[OF S.ball_sub PV])
  obtain k where k: "k < B.bH" "4*B.bG*k+B.bG \<le> ?i" "?i < 4*B.bG*k+3*B.bG"
    "?s (Suc ?i) - ?s ?i \<le> G.vol P div B.bH div (2*B.bG)"
    "?s (4*B.bG*Suc k)-?s (4*B.bG*k) \<le> G.vol P div B.bH"
    using B.heavy_pick_on_found[where s="?s", OF top mono] unfolding heavy_index_def by blast
  have lim: "4*B.bG*Suc k \<le> B.hS" unfolding B.hS_def by (rule mult_le_mono2) (use k in simp)
  show step: "start_radius P T out + D div B.hS \<le> end_radius P T out" by (rule B.hvrad_step)
  show "end_radius P T out \<le> 2*D" by (rule B.hvrad_le) (use k(3) lim in simp)
  show "set_core P T out \<subseteq> set_pad P T out" by (rule S.ball_mono) (use step in arith)
  show "set_pad P T out \<subseteq> P" by (rule S.ball_sub)
  have cap: "G.vol X < 4 * G.vol (S.ball D)" using big unfolding heavy_seed_def by blast
  have "G.vol (S.ball D) \<le> ?s ?i"
    by (rule G.vol_mono[OF S.ball_mono[OF B.hvrad_low] subset_trans[OF S.ball_sub PV]])
  then show "(G.vol P + 7) div 8 \<le> G.vol (set_core P T out)"
    using cap G.vol_mono[OF P X] div_times_less_eq_dividend[of 8 "G.vol P+7"] by arith
  have "G.vol P div B.bH div (2*B.bG) = G.vol P div (B.bH*(2*B.bG))" by (simp add: div_mult2_eq)
  also have "\<dots> \<le> G.vol P div (384*L)" by (rule div_le_mono2) (use B.params_pos B.heavy_blocks in simp_all)
  finally show "G.vol (set_pad P T out)-G.vol (set_core P T out) \<le> G.vol P div (384*L)" using k(4) by arith
  have lo: "B.hvrad (4*B.bG*k)+B.hw \<le> B.hvrad ?i"
    by (rule order_trans[OF B.hvrad_band B.hvrad_mono[OF k(2)]])
  have hi: "B.hvrad ?i+B.hw \<le> B.hvrad (4*B.bG*Suc k)"
    by (rule order_trans[OF B.hvrad_band B.hvrad_mono]) (use k(3) in simp)
  have v: "G.vol = sum ((!) mass)" by (simp add: G.vol_def[abs_def])
  have abs: "P \<inter> S.ball j = S.ball j" for j using S.ball_sub[of j] by blast
  note vol = S.restricted_band_volume[OF G.finite_sub[OF PV] v subset_refl lo hi B.hvrad_le[OF lim]]
  show "G.vol (band B.hw (set_height P T out) (set_threshold P T out) P) \<le> G.vol P div B.bH"
    by (rule order_trans[OF vol[unfolded abs] k(5)])
qed

end


context band_csr
begin

definition seed_plan where
  "seed_plan P T = Deep_Cut (set_height P T True) (set_threshold P T True) True (set_extra P T True)
    (Deep_Cut (set_height P T False) (set_threshold P T False) False (set_extra P T False)
        (Deep_Leaf d) (Deep_Leaf (d div 2))) (Deep_Leaf d)"

definition seed_node where
  "seed_node P T = deep_band_node P (seed_plan P T) B.ht B.hw (128*B.hS) (512*B.bH)"

lemma seed_plan_children:
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and big: "heavy_seed X P T"
  shows "deep_plan_ok E c B.ht P (seed_plan P T)"
    "deep_children P (seed_plan P T) =
      [(set_pad P T True - set_core P T False,d),
       (set_pad P T True \<inter> set_pad P T False,d div 2),(P - set_core P T True,d)]"
proof -
  interpret Out: seeded_balls E c P T True D .
  interpret In: seeded_balls E c P T False D .
  let ?K = "set_pad P T True"
  note os = heavy_direction[where out=True, OF X P big]
  note ins = heavy_direction[where out=False, OF X P big]
  have ro: "start_radius P T True \<le> end_radius P T True" using os(1) by arith
  have ri: "start_radius P T False \<le> end_radius P T False" using ins(1) by arith
  have lo: "low_pad P Out.height (set_threshold P T True) True (set_extra P T True) = ?K"
    and hi: "high_pad P Out.height (set_threshold P T True) True (set_extra P T True) = P - set_core P T True"
    using Out.wide_ball_children[OF subset_refl ro os(2)]
    by (simp_all add: Int_absorb1[OF Out.ball_sub])
  have cuts: "low_pad ?K In.height (set_threshold P T False) False (set_extra P T False) = ?K - set_core P T False"
    "high_pad ?K In.height (set_threshold P T False) False (set_extra P T False) = ?K \<inter> set_pad P T False"
    using In.wide_ball_children[OF os(4) ri ins(2)] by auto
  show "deep_children P (seed_plan P T) =
      [(set_pad P T True - set_core P T False,d),
       (set_pad P T True \<inter> set_pad P T False,d div 2),(P - set_core P T True,d)]"
    by (simp only: seed_plan_def deep_children.simps lo hi cuts; simp)
  have ris: "rises E c ?K In.height" by (rule rises_mono[OF In.height_rises os(4)])
  have width: "B.ht \<le> Suc (set_extra P T True)" "B.ht \<le> Suc (set_extra P T False)"
    using os(1) ins(1) by arith+
  show "deep_plan_ok E c B.ht P (seed_plan P T)"
    by (simp only: seed_plan_def deep_plan_ok.simps lo Out.height_rises ris width; simp)
qed

end


context band_csr
begin

theorem seed_node_post:
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and big: "heavy_seed X P T"
    and inv: "call_inv E c X d" and scale: "16*D \<le> d"
  shows "node_domain (seed_node P T) = P"
    "band_lawful E c d (seed_node P T)"
    "B.kids_ok P (node_kids (seed_node P T))"
proof -
  note plan = seed_plan_children[OF X P big]
  show "node_domain (seed_node P T) = P" by (simp add: seed_node_def deep_band_node_def)
  show "band_lawful E c d (seed_node P T)" unfolding seed_node_def
    by (rule deep_band_lawful[OF plan(1) _ B.caps(3,4)]) simp
  have PV: "P \<subseteq> V" using P X by blast
  have call: "call_inv E c P d" by (rule call_inv_mono[OF inv P G.finite_sub[OF X] order_refl])
  obtain u where u: "directed_balls.compact_at (walk_radius E c X) D u T"
    using big unfolding heavy_seed_def by blast
  have pos: "G.vol X < 4 * G.vol (set_ball P T True D)" using big unfolding heavy_seed_def by blast
  have ne: "P \<noteq> {}"
  proof
    assume "P = {}"
    then have "set_ball P T True D = {}" using seeded_balls.ball_sub[where E=E and c=c and U=P and S=T and outward=True and r=D] by auto
    then show False using pos by (simp add: G.vol_def)
  qed
  note os = heavy_direction[where out=True, OF X P big]
  note ins = heavy_direction[where out=False, OF X P big]
  have mid: "call_inv E c (set_pad P T True \<inter> set_pad P T False) (d div 2)"
    by (rule seeded_middle[OF P subset_refl u _ scale],
        rule Int_mono[OF seeded_balls.ball_mono[OF os(2)] seeded_balls.ball_mono[OF ins(2)]])
  have ref: "padded_refinement E c B.ht P [set_pad P T True - set_core P T False,
      set_pad P T True \<inter> set_pad P T False, P - set_core P T True]"
    using deep_plan_padded[OF plan(1)] by (simp only: plan(2) list.map fst_conv)
  have kids: "node_kids (seed_node P T) = deep_children P (seed_plan P T)"
    by (simp add: seed_node_def deep_band_node_def)
  show "B.kids_ok P (node_kids (seed_node P T))"
    unfolding kids plan(2)
    by (rule B.seeded_kids[OF PV ne call os(3) ins(3) os(4) ins(4) os(5) ins(5) os(6) ins(6) mid ref])
qed

end

end
