section \<open>Collecting cuts and constructing one local split\<close>
theory Local_Split_W
  imports Local_Tail_W
begin

definition wlocal_split :: "'l::len2 itself \<Rightarrow> wb_config \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wrws \<Rightarrow> (wsized_node \<times> wrws,ecost) nrest" where
  "wlocal_split TY cfg D d gridW Ps np x =
    (case cfg of ((st1,to1,eid1,cst),(st2,to2,eid2),(lt,ms,btab),(r,L,b,N),(g,h,hs,bS,bN)) \<Rightarrow>
     case x of (ua,wa,pa,qa,bk,wm) \<Rightarrow> doN {
       T \<leftarrow> wsum TY ms Ps np;
       u \<leftarrow> wmark TY Ps np True ua;
       w \<leftarrow> wmark TY Ps np True wa;
       cs \<leftarrow> mop_oarray_new np;
       (fk,sc,cs,k,u,w,wm) \<leftarrow> wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst ms btab L b D T N Ps np (u,w,T,T,wm,cs);
       wlocal_tail TY r lt st1 to1 eid1 st2 to2 eid2 cst ms D d g h hs bS gridW bN Ps np pa qa bk
          (fk,sc,cs,k,u,w,wm) })"

sepref_register "wlocal_split TYPE('l::len2)"

sepref_def wlocal_split_impl is "uncurry6 (PR_CONST (wlocal_split TYPE('l::len2)))"
  :: "(wb_config_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wlocal_split_def by sepref_solver

context band_ram
begin

abbreviation "local_cfg \<equiv> ((st True,to True,eid True,cst),(st False,to False,eid False),(ltb,mass,btab),
      (r,L,b,N),(B.bG,B.bH,B.hS,B.bS,B.bN))"

definition local_rows where
  "local_rows P nd \<longleftrightarrow> nsorted nd \<and> node_kids (nabs nd) = node_kids (budget_shape P) \<and>
      map snd (node_outer (nabs nd)) = local_outer_sets P"

definition local_result where
  "local_result P Ps z y \<longleftrightarrow> (\<exists>nd. local_rows P nd \<and> shrel_full_sized RK.K Ps z (nd,snd y))"

lemma local_result_cases:
  assumes P: "P \<subseteq> V" and width: "B.lw \<le> B.hw"
    and center: "B.band_center budget_trial P = (if fk = 2 then Some sc else None)"
    and node: "nabs (fst y) = budget_shape P" "nsorted (fst y)"
    and x: "local_rel P Ps fk sc z y"
  shows "local_result P Ps z y"
proof (cases "fk = 2")
  case True
  obtain nd where nd: "heavy_rows P sc nd" "shrel_full_sized RK.K Ps z (nd,snd y)"
    using x True unfolding local_rel_def by auto
  have eq: "budget_shape P = B.band_heavy_node P sc"
    using center True by (cases rule: budget_collect_cases[OF P]) (auto simp: B.band_center_def B.band_shape_def)
  have "local_rows P nd" using nd(1) by (simp add: local_rows_def heavy_rows_def eq local_outer_sets_def center True min_absorb1[OF width])
  then show ?thesis unfolding local_result_def using nd(2) by blast
next
  case False
  have "local_rows P (fst y)" using node by (simp add: local_rows_def local_outer_sets_def center False)
  then show ?thesis unfolding local_result_def
    by (intro exI[of _ "fst y"] conjI, assumption, use x False in \<open>simp add: local_rel_def\<close>)
qed

theorem wlocal_split_simr:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ok: "rws_ok (ua, wa, pa, qa, bk, ws)" and wsm: "wsr RK.K wm ws"
    and wm: "wmag B ws" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape Ps (ua, wa, pa, qa, bk, ws)) \<le> B"
    and width: "B.lw \<le> B.hw"
  shows "simr (local_result P Ps) Kshape_sized (rshape Ps (ua,wa,pa,qa,bk,ws))
    (wlocal_split TYPE('l) local_cfg D d B.lw Ps (length Ps) (ua,wa,pa,qa,map Some bk,wm))"
proof -
  let ?np = "length Ps" and ?K = Kshape_base
  let ?p = "rshape Ps (ua, wa, pa, qa, bk, ws)"
  let ?T = "G.vol P"
  let ?u = "fold (\<lambda>v a. a[v := True]) Ps ua" and ?w = "fold (\<lambda>v a. a[v := True]) Ps wa"
  let ?c = "rcollect ?T Ps ?u ?w ?T ?T ws"
  let ?y = "tval ?c"
  define ws2 where "ws2 = snd (snd (snd ?y))"
  let ?ws2 = ws2
  let ?z = "rshape_end Ps pa qa bk ?y"
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF Kshape_base_parts(1)]
  have w0: "cleared ua" "cleared wa" "zeroed pa" "zeroed qa" "emptied N bk" "ws_ok ws"
    using ok by (simp_all add: rws_ok_def)
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = ?T"
    using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  have lP: "?np \<le> ?T" using card_le_vol[OF PN] distinct_card[OF dis] Ps(2) by simp
  have TV: "?T \<le> Tm" using G.vol_mono[OF P subset_refl] Tm by linarith
  note F = bconst_facts[OF C] and CF = shape_cube_fit[OF fit(1)]
  have nb: "?np \<le> B" using lP TV F(13) by linarith
  have npm: "?np < max_snat LENGTH('l)" "?T < max_snat LENGTH('l)" using nb TV F(13) CF(1) by linarith+
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" "length wa = N" "\<forall>v<N. \<not> wa ! v"
    using w0(1,2) by (simp_all add: cleared_def)
  note MU = fold_mark[OF u0(1) PsN, of True] and MW = fold_mark[OF u0(3) PsN, of True]
  have mu: "marked ?u = P" "marked ?w = P" using MU MW u0 PN Ps(2) by (auto simp: marked_def)
  note CO = rcollect_spec[OF P refl subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6), of Ps,
      unfolded collect_ok_def]
  have al: "length (fst (snd ?y)) = N" "length (fst (snd (snd ?y))) = N"
    "marked (fst (snd ?y)) \<subseteq> P" "marked (fst (snd (snd ?y))) \<subseteq> P" "ws_ok (?ws2)"
    "collect_more P (band_allowance P Ps P P) ?np P P (fst ?y)" unfolding ws2_def using CO by blast+
  have vp: "tval ?p = tval ?z"
    and tp: "ttime ?p = 17 * ?np + 6 + ttime ?c + ttime ?z"
    using rshape_end_split[OF TT[symmetric] refl refl refl, where pa=pa and qa=qa and bk=bk and ws=ws] by simp_all
  have b0: "ep ws + ttime ?c + ?np + 2 \<le> B" and bc: "ep ws + ttime ?c \<le> B"
    using bud tp by linarith+
  have ep: "ep (?ws2) \<le> ep ws + ttime ?c"
    unfolding ws2_def using rcollect_mag[OF P refl C subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6) wm bc] by blast
  have b1: "ep (?ws2) + ttime ?z \<le> B" using ep bud tp by linarith
  have sm: "blk_sb + for_it_cost \<le> 2 *m ?K" and mk: "blk_mk + for_it_cost \<le> 3 *m ?K"
    by (rule le_nK[OF K(17)], simp, rule le_nK[OF K(18)], simp)
  have exit: "for_exit_cost \<le> 1 *m ?K" using K(2) by (simp add: costmult_one)
  have ia: "\<forall>v\<in>set Ps. v < length mass" "\<forall>v\<in>set Ps. v < length ua" "\<forall>v\<in>set Ps. v < length wa"
    using ml u0 PsN by auto
  note SUM = wsum_simr[OF refl npm(1) ia(1) npm(2)[folded TT] sm exit, unfolded simr_def tick_simps TT]
  note UM = wmark_simr[OF refl npm(1) ia(2) mk exit, of True, unfolded simr_def tick_simps]
  note WM = wmark_simr[OF refl npm(1) ia(3) mk exit, of True, unfolded simr_def tick_simps]
  have A: "mop_oarray_new ?np \<le> SPECT (emb (\<lambda>r. r = replicate ?np None) (lift_acost ((?np + 1) *m ?K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(10)]])
  have cuts: "\<forall>q<length (replicate ?np None). replicate ?np None ! q = None" by simp
  have sub: "marked ?u \<subseteq> P" "marked ?w \<subseteq> P" using mu by simp_all
  have vol: "?T = G.vol (marked ?u)" "?T = G.vol (marked ?w)" using mu by simp_all
  have cl: "?np \<le> length (replicate ?np None)" "length (replicate ?np None) \<le> B" using nb by simp_all
  note W = wcollect_spec_count[OF P sub conjunct1[OF MU] conjunct1[OF MW]
    vol w0(6) wsm refl C fit bt ml refl refl cl cuts b0]
  note COL = spec_weaken[OF W costmult_mono_right[OF Kshape_base_parts(2)]]
  have chain_arith:
    "2 * n + 1 + (3 * n + 1 + (3 * n + 1 + (n + 1 +
       (c + 2 * n + 3 + (11 + (8 * n + 12 + 3 * z)))))) = 19 * n + 30 + c + 3 * z"
    for n c z :: nat by presburger
  have price_arith:
    "19 * n + 30 + c + 3 * z \<le> (17 * n + 6 + c + z) * 5"
    for n c z :: nat by presburger
  have price: "(19 * ?np + 30 + ttime ?c + 3 * ttime ?z) *m ?K \<le> ttime ?p *m Kshape_sized"
    unfolding Kshape_sized_def costmult_assoc tp
    by (rule costmult_mono_left[OF price_arith])
  have report: "fst (tval (rbranch Ps (ua,wa,pa,qa,bk,ws))) = B.band_center budget_trial P"
    by (rule branch_center[OF P Ps ok])
  have ctr: "branch_tag (fst ?y) = B.band_center budget_trial P"
    using report by (simp only: branch_parts Let_def TT fst_conv)
  note shape = rshape_spec[OF P Ps ok]
  show ?thesis unfolding simr_def wlocal_split_def prod.case
    apply (rule spec_weaken[OF _ price])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF SUM], hypsubst)
     apply (rule spec_bindK[OF UM], hypsubst)
     apply (rule spec_bindK[OF WM], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF COL[folded ws2_def], where b = "11 + (8 * ?np + 12 + 3 * ttime ?z)"])

    subgoal premises ax for unused1 unused2 unused3 unused4 x
    proof -
      obtain fk sc cs nc uc wc mc where xx: "x = (fk, sc, cs, nc, uc, wc, mc)"
        by (metis prod.exhaust)
      have a: "?y = (rcab fk sc cs nc, uc, wc, ?ws2) \<and> wsr RK.K mc (?ws2) \<and>
        nc \<le> ?np \<and> nc \<le> length cs \<and> length cs \<le> B \<and> (\<forall>q<nc. cs ! q \<noteq> None) \<and>
           (\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None)"
        using ax unfolding xx prod.case by assumption
      have yy: "?y = (rcab fk sc cs nc, uc, wc, ?ws2)" using a by blast
      have lu: "length uc = N" "length wc = N" "marked uc \<subseteq> P" "marked wc \<subseteq> P"
        using al(1-4) by (simp_all only: yy[THEN arg_cong[where f=fst]] fst_conv yy[THEN arg_cong[where f="fst \<circ> snd"], simplified] yy[THEN arg_cong[where f="fst \<circ> snd \<circ> snd"], simplified])
      have mo: "collect_more P (band_allowance P Ps P P) ?np P P (rcab fk sc cs nc)" using al(6) yy by (metis fst_conv)
      have ss: "wsr RK.K mc (?ws2)" "nc \<le> length cs" "nc \<le> ?np" "\<forall>q<nc. cs ! q \<noteq> None"
        "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None" using a by blast+
      note T = wlocal_tail_spec[OF P Ps refl lu al(5) ss(1) w0(3,4,5) ss(2-5) width mo C fit ml b1[unfolded yy]]
      have tag: "fst ?y = rcab fk sc cs nc" by (simp only: yy fst_conv)
      have center: "B.band_center budget_trial P = (if fk = 2 then Some sc else None)"
        using ctr unfolding tag by (auto simp: rcab_def split: if_splits)
      show ?thesis unfolding xx prod.case
        apply (rule spec_moreK)
         apply (rule spec_postK[OF T])
         apply (rule local_result_cases[OF P width center shape(1,2)])
         apply (simp only: vp yy)
        by (simp only: yy order_refl)
    qed
    by (subst chain_arith, rule order_refl)
qed

lemmas wlocal_split_llvm = llvm_costed_refinement[OF
  wlocal_split_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wlocal_split_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wlocal_split_llvm})
  then () else error "Oracle in local split"
\<close>

end
