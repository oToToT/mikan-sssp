section \<open>Layout after collecting the cuts for one residual split\<close>
theory Local_Tail_W
  imports Local_Grid_W
begin

text \<open>Flag two identifies a center. In that case the two masks must
  be cleared and any abandoned cuts released before running the searches.
  In every other case the ordinary layout already has the desired width.\<close>

definition wlocal_tail where
  "wlocal_tail TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS gridW bN Ps np pa qa bk x =
    (case x of (fk,sc,cs,nc,ua,wa,wm) \<Rightarrow> doN {
      ASSERT (5 < max_snat LENGTH('l));
      hv \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
      MIf hv
        (doN {
           u \<leftarrow> wmark TY Ps np False ua;
           w \<leftarrow> wmark TY Ps np False wa;
           _ \<leftarrow> wfcuts TY nc cs;
           (nd,u,pa,qa,ws) \<leftarrow> wheavy_at TY bN r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs Ps np sc u pa qa wm;
           RETURN ((3,5,nd),(u,w,pa,qa,bk,ws)) })
        (wshape_tail_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS gridW bN Ps np pa qa bk
          (fk,sc,cs,nc,ua,wa,wm)) })"
  for TY :: "'l::len2 itself"

sepref_register "wlocal_tail TYPE('l::len2)"

sepref_def wlocal_tail_impl is "uncurry23_shape (PR_CONST (wlocal_tail TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a snat_assn' TYPE('l)
          \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wlocal_tail_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context band_ram
begin

definition local_rel where
  "local_rel P Ps fk sc x y \<longleftrightarrow>
    (if (fk::nat) = 2 then \<exists>nd. heavy_rows P sc nd \<and> shrel_full_sized RK.K Ps x (nd,snd y)
     else shrel_full_sized RK.K Ps x y)"

lemma narrow_split_cards:
  "rnode_cards (fst (tval (narrow_split Ps s u pa qa ws))) = (3,5)"
proof -
  have rows: "rnode_cards (fst (tval (narrow_rows Ps T ps qs pa qa))) = (3,5)" for T ps qs
    unfolding ghsets_at_def by (simp only: prod.case tick_simps rnode_cards.simps, simp)
  show ?thesis unfolding gheavy_at_def by (cases ws rule: prod_cases4) (simp add: rows)
qed

lemma pack_narrow:
  assumes rows: "heavy_rows P sc (fst y)" and cards: "rnode_cards (fst y) = (3,5)"
    and code: "hvrel_full RK.K Ps (nd,u,p,q,ww) y"
    and same: "snd y = (u',p',q',ww')"
  shows "local_rel P Ps 2 sc ((3,5,nd),u,v,p,q,map Some bk,ww) (rn,u',v,p',q',bk,ww')"
proof -
  have rel: "shrel_full RK.K Ps (nd,u,v,p,q,map Some bk,ww) (fst y,u',v,p',q',bk,ww')"
    using code same by (cases y) (simp add: hvrel_full_def hvrel_def shrel_full_def shrel_def split_beta)
  have size: "wnode_cards nd = (3,5)" using shrel_full_cards[OF rel] cards by simp
  show ?thesis unfolding local_rel_def
    apply (simp only: refl if_True)
    apply (rule exI[of _ "fst y"])
    using rows rel size by (simp add: shrel_full_sized_def)
qed

lemma wlocal_tail_spec:
assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and np: "np = length Ps"
    and arr: "length ua = N" "length wa = N" "marked ua \<subseteq> P" "marked wa \<subseteq> P"
    and ws: "ws_ok ws" "wsr RK.K wm ws" and ini: "zeroed pa" "zeroed qa" "emptied N bk"
    and cut: "nc \<le> length cs" "nc \<le> np" "\<forall>q<nc. cs ! q \<noteq> None"
      "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None"
    and width: "B.lw \<le> B.hw"
    and mo: "collect_more P al np P P (rcab fk sc cs nc)" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)) \<le> B"
  shows "wlocal_tail TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
    cst mass D d B.bG B.bH B.hS B.bS B.lw B.bN Ps np pa qa (map Some bk) (fk, sc, cs, nc, ua, wa, wm)
    \<le> SPECT (emb
      (\<lambda>x. local_rel P Ps fk sc x (tval (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws))))
      (lift_acost ((11 + (8 * np + 12 + 3 * ttime (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)))) *m Kshape_base)))"
proof -
  let ?K = Kshape_base
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF Kshape_base_parts(1)]
  let ?u = "fold (\<lambda>v a. a[v := False]) Ps ua" and ?w = "fold (\<lambda>v a. a[v := False]) Ps wa"
  let ?p = "rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)"
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have vb: "\<forall>v\<in>set Ps. v < N" using PN Ps by auto
  have nb: "np \<le> B"
  proof -
    have "np = card P" using np Ps(2) distinct_card[OF dis] by simp
    also have "\<dots> \<le> card {..<N}" by (rule card_mono[OF finite_lessThan PN])
    finally show ?thesis using bconst_facts(3)[OF C] by simp
  qed
  note F = bconst_facts[OF C] and CF = shape_cube_fit[OF fit(1)]
  have npm: "np < max_snat LENGTH('l)" "np + np + 1 < max_snat LENGTH('l)"
    using nb CF(1) by linarith+
  have bl: "\<forall>v\<in>set Ps. v < length ua" "\<forall>v\<in>set Ps. v < length wa"
    using vb arr by simp_all
  have Pn: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have clr: "cleared (fold (\<lambda>v a. a[v := False]) Ps a)" if "length a = N" "marked a \<subseteq> P" for a
  proof -
    note M = fold_mark[OF that(1) Pn, of False]
    have "\<not> fold (\<lambda>v a. a[v := False]) Ps a ! u" if "u < N" for u
      using M that \<open>marked a \<subseteq> P\<close> Ps(2) by (auto simp: marked_def)
    then show ?thesis using M by (simp add: cleared_def)
  qed
  have U: "cleared ?u" by (rule clr[OF arr(1,3)])
  note MK = wmark_simr[OF np npm(1), unfolded simr_def tick_simps]
  have cm: "blk_mk + for_it_cost \<le> 3 *m ?K" by (rule le_nK[OF K(18)]) simp
  have ex: "for_exit_cost \<le> 1 *m ?K" using K(2) by (simp add: costmult_one)
  note UM = MK[OF bl(1) cm ex, of False]
  note WM = MK[OF bl(2) cm ex, of False]
  have fits: "5 < max_snat LENGTH('l)" "nc < max_snat LENGTH('l)" "4 * B.bN < max_snat LENGTH('l)"
    using F(12) CF(1,2) npm cut(2) by linarith+
  note T = wshape_tail_sized_spec[OF P Ps np arr ws ini cut mo C fit ml bud]
  show ?thesis unfolding wlocal_tail_def prod.case
    apply (rule spec_assertK[OF fits(1)])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF K(19)]], hypsubst)
     apply (rule mif_K[OF _ _ K(13), where n="8 * np + 21 + 3 * ttime ?p"])
    subgoal premises h
    proof -
      have fk: "fk = 2" by (rule h)
      have c: "rcab fk sc cs nc = Some (RCenter sc)" using fk by (simp add: rcab_def)
      have sc: "sc \<in> P" using mo unfolding c by (simp add: collect_more_def)
      let ?h = "rheavy Ps sc ?u pa qa ws"
      let ?g = "narrow_split Ps sc ?u pa qa ws"
      have pe: "ttime ?p = ttime ?h" using c by (simp add: rshape_end_def Let_def split_beta)
      have two: "2 \<le> ttime ?h" by (cases ws rule: prod_cases4) (simp add: rheavy_def)
      have clock: "Suc (Suc (ep ws)) \<le> B" using two pe bud by linarith
      note H = wheavy_at_full_simr[OF P sc Ps U ini(1,2) ws C clock fits(3) fit ml np]
      note rows = narrow_split_rows[OF P sc Ps U ini(1,2) ws(1) width]
      have run: "ttime ?g \<le> 3 * ttime ?p" unfolding pe by (rule narrow_split_cost(1))
      show ?thesis
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF UM], hypsubst)
         apply (rule spec_bindK[OF WM], hypsubst)
         apply (rule spec_bindK[OF wfcuts_spec[OF cut(1) fits(2) cut(3,4) K(16,2)]])
         apply (rule spec_bindK[OF simr_mono[OF H Kshape_base_parts(3), unfolded simr_def]])
         apply (simp only: split_paired_all prod.case)
         apply (rule spec_retK[where n=0])
         apply (simp only: c rshape_end_def prod.case option.case rcover.case Let_def tick_simps split_beta fst_conv snd_conv)
         apply (simp only: fk)
         apply (rule pack_narrow[OF rows narrow_split_cards _])
          apply assumption
         apply (simp only: narrow_split_cost(2) prod.collapse)
        using run cut(2) np by linarith
    qed
    subgoal premises f
      apply (rule spec_moreK[OF spec_postK[OF T]])
       apply (simp add: local_rel_def f)
      by linarith
    by linarith
qed

lemmas wlocal_tail_llvm = llvm_costed_refinement[OF
  wlocal_tail_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wlocal_tail_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wlocal_tail_llvm})
  then () else error "Oracle in residual layout"
\<close>

end
