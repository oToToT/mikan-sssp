section \<open>Timed heavy construction on either grid\<close>
theory Thin_Records_W
  imports Thin_Records
begin

definition wnode_full :: "wnode \<Rightarrow> bool" where
  "wnode_full nd \<longleftrightarrow> (case nd of (ks,t,bi,os,w,bo) \<Rightarrow> None \<notin> set ks \<and> None \<notin> set os)"

lemma wnode_full_simr:
  assumes A: "512 < max_snat LENGTH('l::len2)" "128 * hs < max_snat LENGTH('l)" "512 * h < max_snat LENGTH('l)"
    "D div hs + 1 < max_snat LENGTH('l)" and K: "blk_nd \<le> K"
  shows "simr (\<lambda>nd rn. rn = wnab Ps nd \<and> wnode_full nd) K (step 1 (RNode Ps [(k1, d), (k2, d div 2), (k3, d)] (Suc (D div hs)) (128 * hs)
        [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512 * h)))
      (wnode TYPE('l) D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3)"
proof (rule simr_step)
  show "wnode TYPE('l) D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3 \<le> SPECT (emb (\<lambda>r. RNode Ps [(k1, d), (k2, d div 2), (k3, d)]
      (Suc (D div hs)) (128 * hs) [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512 * h) = wnab Ps r \<and> wnode_full r)
      (lift_acost blk_nd))"
    by (rule emb_pred_mono[OF wnode_spec[OF A]]) (simp add: wnab_def tagab_def wnode_full_def)
  show "blk_nd \<le> 1 *m K" using K by simp
qed

lemma whsets_full_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" "qs = map hrec qts"
    and V: "\<forall>x\<in>set pts. snd x < length mass" "\<forall>x\<in>set qts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "length qs \<le> B" "vol_pts mass qs \<le> B" "B < max_snat LENGTH('l::len2)"
    and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
      "4 * g < max_snat LENGTH('l)" "128 * hs < max_snat LENGTH('l)" "512 * h < max_snat LENGTH('l)"
    and hs: "hs = 4 * g * h" and g1: "1 \<le> g" and h1: "1 \<le> h"
    and pa: "\<forall>x\<in>set pts. snd x < length pa" and qa: "\<forall>x\<in>set qts. snd x < length qa"
    and np: "np = length Ps" "np + np + 1 < max_snat LENGTH('l)" and VP: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K" "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> K" "blk_k0 \<le> K"
      "blk_k1 \<le> K" "cost ''if'' 1 \<le> K" "blk_pw + for_it_cost \<le> K" "blk_pc + for_it_cost \<le> K" "for_exit_cost \<le> K"
      "blk_rd \<le> K" "blk_sl \<le> K" "blk_fb + for_it_cost \<le> K" "cost'_narray_new 0 + for_exit_cost \<le> K" "blk_nd \<le> K"
    and wfK: "wfR2 K"
  shows "simr (\<lambda>r v. v = hab Ps r \<and> wnode_full (fst r)) (K + cost ''if'' 1) (ghsets mass Ps D d g h hs T ps qs pa qa)
    (whsets TYPE('l) mass D d g h hs Ps np T pts qts pa qa)"
proof -
  let ?K = "K + cost ''if'' 1"
  have up: "simr R K p q \<Longrightarrow> simr R ?K p q" for R and p :: "'x tick" and q by (erule simr_mono) (rule K_le_if)
  have hs4: "4 \<le> hs" "4 * g \<le> hs" "4 * h \<le> hs" "0 < hs" using g1 h1 hs by simp_all
  have F4: "4 < max_snat LENGTH('l)" using F(3) by linarith
  have DD: "D + D + D \<le> D * (hs + hs)"
  proof -
    have "D * 3 \<le> D * (hs + hs)" by (rule mult_le_mono2) (use hs4(1) in linarith)
    moreover have "D + D + D = D * 3" by simp
    ultimately show ?thesis by linarith
  qed
  have lp: "length pts < max_snat LENGTH('l)" "length qts < max_snat LENGTH('l)" using B P by simp_all
  note PK = wpick_simr[OF P(1) V(1) B(1,2,5) F(1,2) F4 F(4) hs g1 K(1-7) wfK]
  note QK = wpick_simr[OF P(2) V(2) B(3,4,5) F(1,2) F4 F(4) hs g1 K(1-7) wfK]
  have K4: "blk_pw + for_it_cost \<le> 4 *m K" "blk_pc + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
    using le_nK[OF K(8), of 4] le_nK[OF K(9), of 4] K(10) by simp_all
  have RD: "simr (=) K (step 9 (D div (4 * h), hvr D hs i, hvr D hs (Suc i), hvr D hs i + D div (4 * h), hvr D hs i - D div (4 * h),
      hvr D hs j, hvr D hs (Suc j), hvr D hs j + D div (4 * h), hvr D hs j - D div (4 * h))) (wrads TYPE('l) D h hs i j)"
    if i: "i < hs" and j: "j < hs" for i j
  proof (rule simr_step[where R = "(=)", OF wrads_spec])
    have di: "D * (hs + Suc i) \<le> D * (hs + hs)" "D * (hs + Suc j) \<le> D * (hs + hs)" using i j by (intro mult_le_mono2; simp)+
    have hv: "hvr D hs i \<le> 2 * D" "hvr D hs j \<le> 2 * D" using i j hs4(4) by (intro hvr_le; simp)+
    have dv: "D div (4 * h) \<le> D" by simp
    show "4 * h < max_snat LENGTH('l)" "Suc i < max_snat LENGTH('l)" "Suc j < max_snat LENGTH('l)"
      "hs + Suc i < max_snat LENGTH('l)" "hs + Suc j < max_snat LENGTH('l)" using i j hs4 F(2) by linarith+
    show "D * (hs + Suc i) < max_snat LENGTH('l)" "D * (hs + Suc j) < max_snat LENGTH('l)" using di F(1) by linarith+
    show "hvr D hs i + D div (4 * h) < max_snat LENGTH('l)" "hvr D hs j + D div (4 * h) < max_snat LENGTH('l)"
      using hv dv DD F(1) by linarith+
    show "4 < max_snat LENGTH('l)" by (rule F4)
    show "blk_rd \<le> 9 *m K" by (rule le_nK[OF K(11)]) simp
  qed
  have SAp: "simr (=) K (adv mass ps r (0, 0)) (wadv TYPE('l) mass pts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(1) V(1) B(1,2,5)] K(1)])
  have SAq: "simr (=) K (adv mass qs r (0, 0)) (wadv TYPE('l) mass qts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(2) V(2) B(3,4,5)] K(1)])
  have SL: "simr (=) K (step 4 (if hw \<le> r then c else 0)) (wsel hw r c)" for hw r c
    by (rule simr_step[where R = "(=)", OF wsel_spec]) (rule le_nK[OF K(12)], simp)
  let ?pa = "posw ps (length ps) pa" and ?qa = "posw qs (length qs) qa"
  have VP1: "\<forall>v\<in>set Ps. v < length ?pa \<and> v < length ?qa" using VP by simp
  have npm: "np < max_snat LENGTH('l)" using np(2) by linarith
  have KF: "cost'_narray_new 0 + for_exit_cost \<le> 1 *m K" using K(14) by simp
  have FL: "simr (=) K (step (n * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    if n: "1 \<le> n" for n wx a b wy c e
    by (rule wfilt_simr[OF np(1) npm VP1 np(2) refl le_nK[OF K(13) n] KF])
  have FL8: "simr (=) K (step (8 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL12: "simr (=) K (step (12 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL2: "simr (\<lambda>y k. y = (k, k)) K (step (8 * length Ps + 2) (hfilt wx a b wy c e ?pa ?qa Ps))
      (wfilt2 TYPE('l) Ps np ?pa ?qa wx a b wy c e)" for wx a b wy c e
    by (rule wfilt2_simr[OF np(1) npm VP1 np(2) refl _ KF]) (rule le_nK[OF K(13)], simp)
  have WPp: "simr (=) K (rposw ps pa) (wposw TYPE('l) pts pa)" by (rule wposw_simr[OF P(1) pa lp(1) K4(1,3)])
  have WPq: "simr (=) K (rposw qs qa) (wposw TYPE('l) qts qa)" by (rule wposw_simr[OF P(2) qa lp(2) K4(1,3)])
  have pa1: "\<forall>x\<in>set pts. snd x < length ?pa" "\<forall>x\<in>set qts. snd x < length ?qa" using pa qa by simp_all
  have WCp: "simr (=) K (rposc ps ?pa) (wposc TYPE('l) pts ?pa)" by (rule wposc_simr[OF P(1) pa1(1) lp(1) K4(2,3)])
  have WCq: "simr (=) K (rposc qs ?qa) (wposc TYPE('l) qts ?qa)" by (rule wposc_simr[OF P(2) pa1(2) lp(2) K4(2,3)])
  have Dh: "D div hs + 1 < max_snat LENGTH('l)"
  proof -
    have "D div hs \<le> D" by simp
    then show ?thesis using DD F(1) F4 by linarith
  qed
  note ND = wnode_full_simr[OF F(3,5,6) Dh K(15)]
  note GL = gpick_lt[OF g1 h1 hs]
  show ?thesis
    unfolding ghsets_def whsets_def
    apply (rule simr_bind[OF PK[of T]])
    apply hypsubst
    apply (rule simr_bind[OF QK[of T]])
    apply hypsubst
    apply (rule simr_bind[OF up[OF WPp]])
    apply hypsubst
    apply (rule simr_bind[OF up[OF WPq]])
    apply hypsubst
    apply (simp only: tval_rposw)
    apply (rule simr_bind[OF up[OF RD[OF GL GL]]])
    apply (simp only: tick_simps)
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SL]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF SL]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL2]], simp only: tick_simps, hypsubst, simp only: prod.case)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL12]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF WCp]], hypsubst)
    apply (rule simr_bind[OF up[OF WCq]], hypsubst)
    apply (simp only: tval_rposc)
    apply (rule simr_bind[OF up[OF ND]])
    apply (simp only: tick_simps)
    apply (rule simr_ret)
    by (simp add: hab_def)
qed

subsection \<open>The heavy node\<close>

text \<open>The word procedure @{const whsets} takes its width and block
  count as arguments. This wrapper unpacks the heavy configuration and
  releases the two trace buffers after extracting the node.\<close>

definition wthin_end :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> (wnode \<times> nat list \<times> nat list,ecost) nrest" where
  "wthin_end TY mass D d cfg Ps np T pts qts pa qa = (case cfg of (g,h,hs,w) \<Rightarrow> doN {
     result \<leftarrow> whsets TY mass D d g h hs Ps np T pts qts pa qa;
     wforget pts;
     wforget qts;
     RETURN result })"

sepref_register "wthin_end TYPE('l::len2)"

sepref_def wthin_end_impl is "uncurry10 (PR_CONST (wthin_end TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a array_assn (snat_assn' TYPE('l)) \<times>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wthin_end_def by sepref_solver

abbreviation "Kthin \<equiv> Khs + cost ''if'' 1"
lemma wfR2_Kthin: "wfR2 Kthin" by (simp add: wfR2_Khs)

context band_csr
begin

lemma thin_capacity:
  assumes d: "distinct vs" and v: "set vs = P" and P: "P \<subseteq> V"
  shows "length vs \<le> G.vol P"
proof -
  have eq: "length vs = card P" using d v distinct_card[OF d] by simp
  have z: "P \<subseteq> {..<N}" using region P by blast
  have pos: "x < N \<Longrightarrow> 1 \<le> mass!x" for x using degree[of x True] by simp
  have "length vs = (\<Sum>v\<in>P. 1::nat)" using eq by simp
  also have "\<dots> \<le> G.vol P" unfolding G.vol_def by (rule sum_mono) (rule pos, use z in blast)
  finally show ?thesis .
qed

lemma thin_trace_size:
  assumes U: "U \<subseteq> V" and tr: "thin_trace U S out (map hrec pts)"
  shows "length (map hrec pts) \<le> G.vol U" "vol_pts mass (map hrec pts) \<le> G.vol U"
    "\<forall>x\<in>set pts. snd x < N"
proof -
  let ?ps = "map hrec pts"
  let ?vs = "map snd ?ps"
  have d: "distinct ?vs" and sub: "set ?vs \<subseteq> U" using tr unfolding thin_trace_def by blast+
  note V = subset_trans[OF sub U]
  note bound = G.vol_mono[OF sub U]
  show "length ?ps \<le> G.vol U" using thin_capacity[OF d refl V] bound by simp
  have eq: "vol_pts mass ?ps = G.vol (set ?vs)"
    using sum_list_distinct_conv_sum_set[OF d, of "(!) mass"] unfolding vol_pts_def G.vol_def
    by (simp add: case_prod_unfold comp_def)
  show "vol_pts mass ?ps \<le> G.vol U" unfolding eq by (rule bound)
  show "\<forall>x\<in>set pts. snd x < N"
  proof
    fix x assume x: "x \<in> set pts"
    have "snd (hrec x) \<in> set ?vs" unfolding set_map by (rule imageI, rule imageI, rule x)
    then have "snd (hrec x) \<in> V" using V by blast
    then show "snd x < N" using region by (auto simp: hrec_def)
  qed
qed

end

context thin_grid
begin

text \<open>The number of shells is unchanged. Both output round counts
  are bounded by 128 times that number, because each block has at least
  four shells.\<close>

lemma thin_fit:
  assumes H: "D \<le> H" "128*B.hS \<le> H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "D * (B.hS + B.hS) < max_snat LENGTH('l)" "B.hS + B.hS < max_snat LENGTH('l)"
    "512 < max_snat LENGTH('l)" "4*width < max_snat LENGTH('l)"
    "128 * B.hS < max_snat LENGTH('l)" "512 * blocks < max_snat LENGTH('l)"
proof -
  let ?M = "max_snat LENGTH('l)"
  have sum: "B.hS + B.hS \<le> H" using H(2) by arith
  show "D * (B.hS + B.hS) < ?M" by (rule cube_fit(2)[OF fit H(1) sum])
  have "4*width * 1 \<le> 4*width*blocks" by (rule mult_le_mono2) (use hp in arith)
  then have w: "4*width \<le> B.hS" unfolding length by simp
  have "4*1*blocks \<le> 4*width*blocks" by (intro mult_le_mono1 mult_le_mono2) (use wp in arith)
  then have h: "4*blocks \<le> B.hS" unfolding length by simp
  show "B.hS+B.hS < ?M" "512 < ?M" "4*width < ?M" "128*B.hS < ?M" "512*blocks < ?M"
    using cube_fit(1)[OF fit] w h H(2) hp by arith+
qed

definition thin_result where
  "thin_result Ps P S pa qa x \<longleftrightarrow> wnode_full (fst x) \<and>
    nabs (fst (hab Ps x)) = thin_node P S \<and> nsorted (fst (hab Ps x)) \<and> snd x = (pa,qa)"

theorem whsets_thin:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and pa: "length pa = N" "\<forall>v<N. pa!v = 0" and qa: "length qa = N" "\<forall>v<N. qa!v = 0"
    and H: "G.vol P \<le> H" "D \<le> H" "128*B.hS \<le> H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "whsets TYPE('l) mass D d width blocks B.hS Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (thin_result Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
proof -
  let ?M = "max_snat LENGTH('l)"
  note F = cube_fit[OF fit]
  have HM: "H < ?M" using F(1) by arith
  have distinct: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  note np = thin_capacity[OF distinct Ps(2) P]
  have f: "length Ps + length Ps + 1 < ?M" using F(3) np H(1) by arith
  have pos: "1 \<le> width" "1 \<le> blocks" using wp hp by arith+
  note a = thin_trace_size[OF P tr(1)]
  note b = thin_trace_size[OF P tr(2)]
  have v: "\<forall>z\<in>set pts. snd z < length mass" "\<forall>z\<in>set qts. snd z < length mass"
      "\<forall>z\<in>set pts. snd z < length pa" "\<forall>z\<in>set qts. snd z < length qa"
    using a(3) b(3) by (simp_all add: m pa(1) qa(1))
  have VP: "\<forall>z\<in>set Ps. z < length pa \<and> z < length qa" unfolding pa(1) qa(1) Ps(2) using P region by blast
  note W = whsets_full_simr[where T="G.vol P", OF refl refl v(1,2) order_trans[OF a(1) H(1)] order_trans[OF a(2) H(1)]
    order_trans[OF b(1) H(1)] order_trans[OF b(2) H(1)] HM thin_fit[OF H(2,3) fit] length pos v(3,4) refl f VP Khs_parts wfR2_Khs]
  note r = record_node_spec[OF P Ps big tr pa qa]
  have lim: "68*length Ps + 124*length (map hrec pts) + 124*length (map hrec qts) + 280 \<le> 316*G.vol P + 280"
    using np a(1) b(1) by arith
  have snd: "snd (hab Ps x) = snd x" for x by (simp only: hab_def case_prod_unfold snd_conv prod.collapse)
  show ?thesis
    apply (rule spec_postK[OF spec_moreK[OF W[unfolded simr_def] order_trans[OF r(4) lim]]])
    subgoal premises h for x
      using r(1-3)[unfolded conjunct1[OF h] snd] conjunct2[OF h] unfolding thin_result_def by blast
    done
qed

theorem wthin_end_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and pa: "length pa = N" "\<forall>v<N. pa!v = 0" and qa: "length qa = N" "\<forall>v<N. qa!v = 0"
    and H: "G.vol P \<le> H" "D \<le> H" "128*B.hS \<le> H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "wthin_end TYPE('l) mass D d (grid_words D width blocks) Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (thin_result Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
proof -
  note h = whsets_thin[OF P Ps big tr m pa qa H fit]
  show ?thesis unfolding wthin_end_def prod.case wforget_ret nres_bind_left_identity
    by (simp only: f_nres_bind_right_identity nres_bind_right_identity length[symmetric], rule h)
qed

lemmas whsets_thin_llvm =
  llvm_costed_refinement[OF whsets_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] whsets_thin]
lemmas wthin_end_llvm =
  llvm_costed_refinement[OF wthin_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wthin_end_spec]

end

context band_ram
begin

lemma thin_parameters:
  assumes P: "P \<subseteq> V" and H: "bconst H"
  shows "G.vol P \<le> H" "D \<le> H" "128*B.hS \<le> H"
proof -
  show "G.vol P \<le> H" by (rule bconst_T1[OF H order_trans[OF G.vol_mono[OF P subset_refl] Tm]])
  show "D \<le> H" "128*B.hS \<le> H" using bconst_facts(1,6)[OF H] by arith+
qed

theorem wthin_local_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and scratch: "zeroed pa" "zeroed qa" and H: "bconst H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "wthin_end TYPE('l) mass D d (grid_words D Gr.G0 Gr.H0) Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (Inner.thin_result Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
  by (rule Inner.wthin_end_spec[OF P Ps big tr m _ _ _ _ thin_parameters[OF P H] fit])
     (use scratch in \<open>simp_all add: zeroed_def\<close>)

theorem wthin_wide_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True (map hrec pts)" "thin_trace P S False (map hrec qts)"
    and m: "length mass = N"
    and scratch: "zeroed pa" "zeroed qa" and H: "bconst H"
    and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
  shows "wthin_end TYPE('l) mass D d (grid_words D Gr.G1 Gr.H1) Ps (length Ps) (G.vol P) pts qts pa qa \<le>
     SPECT (emb (Wide.thin_result Ps P S pa qa) (lift_acost ((316 * G.vol P + 280) *m Kthin)))"
  by (rule Wide.wthin_end_spec[OF P Ps big tr m _ _ _ _ thin_parameters[OF P H] fit])
     (use scratch in \<open>simp_all add: zeroed_def\<close>)

lemmas wthin_local_llvm =
  llvm_costed_refinement[OF wthin_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wthin_local_spec]
lemmas wthin_wide_llvm =
  llvm_costed_refinement[OF wthin_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wthin_wide_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wthin_local_llvm wthin_wide_llvm thin_grid.whsets_thin_llvm
      thin_from_local thin_from_seed wfR2_Kthin}) then () else error "Unexpected oracle in heavy construction"
\<close>

end
end
