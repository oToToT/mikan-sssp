section \<open>Computing two nested peel widths from a heavy trace\<close>
theory Fine_Pick_W
  imports Peel_Pass_W "Mikan_Batch_Grids.Nested_Thin" "Mikan_Batch_Gridwords.Separate_Grids_W"
begin

hide_const (open) Correctness.cost

definition wgap :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
   \<Rightarrow> (nat,ecost) nrest" where
  "wgap TY mass pts D hs m a n t = doN {
    ASSERT (m*a < max_snat LENGTH('l) \<and> a+n < max_snat LENGTH('l));
    i \<leftarrow> SPECc2 ''mul'' (*) m a;
    e \<leftarrow> SPECc2 ''add'' (+) a n;
    r \<leftarrow> whvr TY D hs i;
    (p,s) \<leftarrow> wadv TY mass pts r (0,0);
    (j,_,_,hit) \<leftarrow> wgpass TY mass pts D hs m t e (a,p,s,False);
    MIf hit (RETURN j) (RETURN a) }"

sepref_register "wgap TYPE('l::len2)"
sepref_def wgap_impl is "uncurry7 (PR_CONST (wgap TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wgap_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kpass :: "(char list,nat) acost" where
  "Kpass = Ka + blk_gr + blk_gh + (blk_gc + cost ''if'' 1 + cost ''call'' 1)
    + blk_wr + Kbatch_setup"

lemma wfR2_Kpass: "wfR2 Kpass"
  unfolding Kpass_def Ka_def blk_ac_def blk_ab_def blk_gr_def blk_wr_def blk_dz_def blk_gh_def blk_sz_def blk_gc_def
  by (simp add: wfR2_costmult wfR2_Kbatch_setup)

lemma pass_parts:
  "Ka \<le> Kpass" "blk_gr \<le> Kpass" "blk_gh \<le> Kpass"
  "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> Kpass"
  "blk_wr \<le> Kpass" "Kbatch_setup \<le> Kpass"
  unfolding Kpass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemmas pass_mul = specc2_K[OF acost_le_trans_nat[OF setup_parts(8) pass_parts(6)]]
lemmas pass_add = specc2_K[OF acost_le_trans_nat[OF setup_parts(2) pass_parts(6)]]
lemmas pass_cmp = specc2_K[OF acost_le_trans_nat[OF setup_parts(3) pass_parts(6)]]
lemmas pass_div = specc2_K[OF acost_le_trans_nat[OF setup_parts(7) pass_parts(6)]]
lemmas pass_if = mif_K[OF _ _ acost_le_trans_nat[OF setup_parts(6) pass_parts(6)]]

abbreviation "gap_cost P n \<equiv> SPECT (emb P (lift_acost (n *m Kpass)))"
abbreviation "shell_mass mass ps D hs i \<equiv> prefix_weight mass ps (hvr D hs i)"

lemma wgap_spec:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and F: "D * (hs+hs) < max_snat LENGTH('l)" "hs+hs < max_snat LENGTH('l)"
    and stride: "1 \<le> m" "m * (a+n) \<le> hs"
  shows "wgap TYPE('l) mass pts D hs m a n t \<le>
    gap_cost (\<lambda>y. y = gap_index (shell_mass mass ps D hs) m a n t) (46*length ps+50)"
proof -
  let ?r = "\<lambda>i. hvr D hs (m * i)"
  let ?p = "cnt ps (?r a)" and ?s = "prefix_weight mass ps (?r a)"
  let ?x = "(a,?p,?s,False)"
  have lo: "m*a \<le> hs" by (rule order_trans[OF mult_le_mono2[OF le_add1] stride(2)])
  have one: "1*(a+n) \<le> hs" by (rule order_trans[OF mult_le_mono1[OF stride(1)] stride(2)])
  have small: "hs+m*a < max_snat LENGTH('l)" "D*(hs+m*a)<max_snat LENGTH('l)"
    using lo F mult_le_mono2[OF add_mono[OF order_refl lo], of D hs] by arith+
  have init: "GI mass ps ?r t a (a+n) (gab ?x)"
    using cnt_le[of ps "?r a"] by (simp add: GI_def gab_def)
  note adv = simr_mono[OF wadv0_simr[OF P V B, where r="?r a"] pass_parts(1)]
  have at: "ttime (adv mass ps (?r a) (0,0)) \<le> 6*length ps+3"
    using adv0(2)[of mass ps "?r a"] cnt_le[of ps "?r a"] by arith
  have cursor: "wadv TYPE('l) mass pts (?r a) (0,0) \<le> gap_cost (\<lambda>x. x=(?p,?s)) (6*length ps+3)"
    using spec_moreK[OF adv[unfolded simr_def] at] by (simp only: adv0(1))
  note iter = wgpass_simr[OF P V B stride F pass_parts(1-4) wfR2_Kpass init]
  note search = gpass_spec[where \<rho>="?r" and \<theta>=t and mass=mass and ps=ps and a=a and e="a+n",
    OF hvr_mono le_add1 refl refl]
  have gab: "gab ?x = (a,?p,?s,None)" by (simp add: gab_def)
  note loop = spec_moreK[OF iter[unfolded simr_def gab] search(2)]
  have answer: "wgpass TYPE('l) mass pts D hs m t (a+n) ?x \<le>
       gap_cost (\<lambda>(j,p,s,hit). (if hit then j else a) = gap_index (shell_mass mass ps D hs) m a n t)
         (40*length ps+43)"
    apply (rule spec_postK[OF loop])
    subgoal for y
    proof -
      assume st: "tval (gpass mass ps ?r t (a+n) (a,?p,?s,None)) = gab y \<and>
         GI mass ps ?r t a (a+n) (gab y)"
      show "(case y of (j,p,s,hit) \<Rightarrow> (if hit then j else a) = gap_index (shell_mass mass ps D hs) m a n t)"
        using search(1)[unfolded conjunct1[OF st], symmetric]
        by (cases y) (simp add: gap_index_def gap_where_def gab_def split: if_splits)
    qed
    done
  show ?thesis unfolding wgap_def
    apply (rule spec_moreK, rule spec_assertK, use F lo one in arith)
    apply (rule spec_bindK[OF pass_mul], hypsubst)
    apply (rule spec_bindK[OF pass_add], hypsubst)
    apply (rule spec_bindK[OF spec_oneK[OF whvr_spec[OF small] pass_parts(5)]], hypsubst)
    apply (rule spec_bindK[OF cursor], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF answer])
    apply (simp only: case_prod_unfold)
    apply (rule pass_if[where n=0])
      apply (rule spec_retK, simp)
     apply (rule spec_retK, simp)
    by arith
qed

definition wpick :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
   \<Rightarrow> (nat,ecost) nrest" where
  "wpick TY mass pts D G H hs T = doN {
    ASSERT (384 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)
      \<and> 4*G < max_snat LENGTH('l) \<and> H \<noteq> 0);
    stride \<leftarrow> SPECc2 ''mul'' (*) 4 G;
    u \<leftarrow> SPECc2 ''udiv'' (div) T H;
    k \<leftarrow> wgap TY mass pts D hs stride 0 H u;
    h \<leftarrow> SPECc2 ''udiv'' (div) H 384;
    left \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) G h;
    g \<leftarrow> MIf left (RETURN G) (RETURN h);
    ASSERT (g \<noteq> 0 \<and> 4*g < max_snat LENGTH('l));
    m \<leftarrow> SPECc2 ''mul'' (*) 4 g;
    ASSERT (m \<noteq> 0);
    q \<leftarrow> SPECc2 ''udiv'' (div) G g;
    b \<leftarrow> SPECc2 ''udiv'' (div) G m;
    ASSERT (q*k < max_snat LENGTH('l) \<and> q*k+b < max_snat LENGTH('l)
      \<and> 2*b < max_snat LENGTH('l));
    w \<leftarrow> SPECc2 ''mul'' (*) q k;
    a \<leftarrow> SPECc2 ''add'' (+) w b;
    r \<leftarrow> SPECc2 ''mul'' (*) 2 b;
    full \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) 1 r;
    n \<leftarrow> MIf full (RETURN r) (RETURN 1);
    ASSERT (n \<noteq> 0);
    v \<leftarrow> SPECc2 ''udiv'' (div) u n;
    j \<leftarrow> wgap TY mass pts D hs m a n v;
    ASSERT (m*j < max_snat LENGTH('l) \<and> m*j+g < max_snat LENGTH('l)
      \<and> 2*g < max_snat LENGTH('l));
    offset \<leftarrow> SPECc2 ''mul'' (*) m j;
    start \<leftarrow> SPECc2 ''add'' (+) offset g;
    z \<leftarrow> SPECc2 ''mul'' (*) 2 g;
    ASSERT (z \<noteq> 0);
    t \<leftarrow> SPECc2 ''udiv'' (div) v z;
    wgap TY mass pts D hs 1 start z t }"

sepref_register "wpick TYPE('l::len2)"
sepref_def wpick_impl is "uncurry6 (PR_CONST (wpick TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpick_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma pass_min: "MIf (x \<le> y) (RETURNT x) (RETURNT y) \<le> gap_cost (\<lambda>v. v = min x y) (0+1)"
  by (rule pass_if; rule spec_retK) (simp_all add: min_def)

lemma pass_max: "MIf (x \<le> y) (RETURNT y) (RETURNT x) \<le> gap_cost (\<lambda>v. v = max x y) (0+1)"
  by (rule pass_if; rule spec_retK) (simp_all add: max_def)

definition gpick where
  "gpick mass ps D G H hs T = step (92*length ps+110) (fine_pick (shell_mass mass ps D hs) G H T)"

lemma gap_offsets_fit:
  fixes i g end_pos limit :: nat
  assumes "1*(i+g+2*g) \<le> end_pos" "end_pos+end_pos < limit"
  shows "i < limit \<and> i+g < limit \<and> 2*g < limit"
proof -
  have e: "end_pos < limit" by (rule le_less_trans[OF le_add1 assms(2)])
  have t: "i+g+2*g < limit" by (rule le_less_trans[OF assms(1)[unfolded mult_1] e])
  have l: "i+g < limit" by (rule le_less_trans[OF le_add1 t])
  show ?thesis by (rule conjI[OF le_less_trans[OF le_add1 l] conjI[OF l le_less_trans[OF le_add2 t]]])
qed

context peel_widths
begin

lemma gpick_lt:
  assumes hs: "hs=4*G*H"
  shows "tval (gpick mass ps D G H hs T) < hs"
  using fine_pick_index(9)[where s="shell_mass mass ps D hs" and T=T] G hs
  by (simp only: gpick_def tick_simps; arith)

lemma wpick_spec:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and F: "D * (hs+hs) < max_snat LENGTH('l)" "hs+hs < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
    and hs: "hs = 4*G*H"
  shows "wpick TYPE('l) mass pts D G H hs T \<le>
     gap_cost (\<lambda>y. y = fine_pick (shell_mass mass ps D hs) G H T) ((92*length ps+110)*2)"
proof -
  let ?s = "shell_mass mass ps D hs"
  let ?k = "gap_index ?s (4*G) 0 H (T div H)"
  let ?j = "inner_run ?s G H T ?k"
  note idx = fine_pick_index[where s="?s" and T=T]
  note pass = wgap_spec[OF P V B F(1,2)]
  have first: "4*G*(0+H) \<le> hs" "1 \<le> 4*G" using G hs by simp_all
  have k: "4*G*Suc ?k \<le> hs" by (subst hs, rule mult_le_mono2) (use idx(1) hs in simp)
  have run: "4*g*(first ?k+runs) \<le> hs" "1 \<le> 4*g"
    by (rule order_trans[OF run_extent(2) k]) (use inner in simp)
  have size: "first ?k+runs \<le> hs" using order_trans[OF mult_le_mono1[OF run(2)] run(1)] by simp
  have j: "4*g*Suc ?j \<le> hs" by (rule order_trans[OF fine_range(2)[OF idx(2,3)] k])
  have last: "1*(4*g*?j+g+2*g) \<le> hs" using j by (simp only: mult_1 mult_Suc_right; arith)
  have low: "4*G \<le> hs" "4*g\<le>hs" using k bounds(3) unfolding mult_Suc_right by arith+
  have runs: "2*(G div (4*g)) \<le> runs" by simp
  note block = pass[OF first(2,1), where t="T div H"]
  note middle = pass[OF run(2,1), where t="T div H div runs"]
  note shell = pass[OF order_refl last, where t="T div H div runs div (2*g)"]
  have eq: "gap_index ?s (4*g) (first ?k) runs (T div H div runs) = ?j"
    by (simp only: inner_run_def Let_def)
  show ?thesis unfolding wpick_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use H low F(2,3) in arith)
     apply (rule spec_bindK[OF pass_mul], hypsubst)
     apply (rule spec_bindK[OF pass_div], hypsubst)
     apply (rule spec_bindK[OF block], hypsubst)
     apply (rule spec_bindK[OF pass_div], hypsubst)
     apply (rule spec_bindK[OF pass_cmp], hypsubst)
     apply (rule spec_bindK[OF pass_min], hypsubst, simp only: subwidth_def[symmetric])
     apply (rule spec_assertK, use inner low F(2) in arith)
     apply (rule spec_bindK[OF pass_mul], hypsubst)
     apply (rule spec_assertK, use inner in simp)
     apply (rule spec_bindK[OF pass_div], hypsubst)+
     apply (rule spec_assertK, use size runs F(2) in arith)
     apply (rule spec_bindK[OF pass_mul], hypsubst)
     apply (rule spec_bindK[OF pass_add], hypsubst)
     apply (rule spec_bindK[OF pass_mul], hypsubst)
     apply (rule spec_bindK[OF pass_cmp], hypsubst)
     apply (rule spec_bindK[OF pass_max], hypsubst)
     apply (rule spec_assertK, use bounds(1) in arith)
     apply (rule spec_bindK[OF pass_div], hypsubst)
     apply (rule spec_bindK[OF middle[unfolded eq]], hypsubst)
     apply (rule spec_assertK, rule gap_offsets_fit[OF last F(2)])
     apply (rule spec_bindK[OF pass_mul], hypsubst)
     apply (rule spec_bindK[OF pass_add], hypsubst)
     apply (rule spec_bindK[OF pass_mul], hypsubst)
     apply (rule spec_assertK, use inner in simp)
     apply (rule spec_bindK[OF pass_div], hypsubst)
     apply (rule spec_postK[OF shell], simp only: idx(4))
    by arith
qed

lemma wpick_simr:
  fixes K :: "(char list,nat) acost"
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and F: "D * (hs+hs) < max_snat LENGTH('l)" "hs+hs < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
    and hs: "hs = 4*G*H" and bill: "2 *m Kpass \<le> K"
  shows "simr (=) K (gpick mass ps D G H hs T) (wpick TYPE('l) mass pts D G H hs T)"
  unfolding simr_def gpick_def tick_simps
  by (rule spec_weaken[OF _ costmult_mono_right[OF bill]], unfold costmult_assoc,
      rule wpick_spec[OF P V B F hs])

end

end
