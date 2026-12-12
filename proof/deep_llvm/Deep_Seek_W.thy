section \<open>The recursive restart search in LLVM\<close>
theory Deep_Seek_W
  imports Deep_Seek_Loop
begin

type_synonym seek_config = "wb_config \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat"
type_synonym seek_ws = "seek_config \<times> wrws"
abbreviation "seek_config_assn TY \<equiv> wb_config_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY
  \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"
abbreviation "seek_ws_assn TY \<equiv> seek_config_assn TY \<times>\<^sub>a wrws_assn TY"
abbreviation "ws_in_assn TY \<equiv> seek_in_assn TY (seek_ws_assn TY)"
abbreviation "ws_out_assn TY \<equiv> seek_out_assn TY (seek_ws_assn TY)"

definition wseek_route where
  "wseek_route TY cfg vs e fk = (case cfg of
    ((_,_,(_,ms,_),_,_),M,fuel,_,d,_) \<Rightarrow> wroute TY ms vs M fuel d e fk)"

definition wseek_split where
  "wseek_split TY cfg vs n W = (case cfg of
    (((st1,to1,eid1,cst),(st2,to2,eid2),(lt,ms,btab),(r,L,b,N),(g,h,hs,bS,bN)),M,fuel,D,d,gridW)
       \<Rightarrow> wbranch TY r lt st1 to1 eid1 st2 to2 eid2 cst ms btab L b D d g h hs bS gridW bN N vs n W)"

sepref_register "wseek_route TYPE('l::len2)" "wseek_split TYPE('l::len2)"

sepref_def wseek_route_impl is "uncurry3 (PR_CONST (wseek_route TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
     *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wseek_route_def
  by sepref

sepref_def wseek_split_impl is "uncurry3 (PR_CONST (wseek_split TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
     *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wseek_split_def
  by sepref

definition wseek_body :: "'l::len2 itself \<Rightarrow> (seek_ws seek_in \<Rightarrow> (seek_ws seek_out,ecost) nrest)
    \<Rightarrow> seek_ws seek_in \<Rightarrow> (seek_ws seek_out,ecost) nrest" where
  "wseek_body TY H x = (case x of (vs,e,fk,sc,cfg,W) \<Rightarrow> doN {
    (big,tag) \<leftarrow> wseek_route TY cfg vs e fk;
    MIf big
      (MIf tag (doN { vforget vs; RETURN (True,sc,cfg,W) })
        (doN {
          (n,flat) \<leftarrow> wvs_flat_take TY vs;
          (f,s,(nk,no,(ks,t,bi,os,dw,bo)),W) \<leftarrow> wseek_split TY cfg flat n W;
          mop_free flat;
          _ \<leftarrow> wouter_drop TY no os;
          wseek_list TY H f s nk ks (cfg,W) }))
      (doN { vforget vs; RETURN (False,sc,cfg,W) }) })"

context
  fixes H :: "seek_ws seek_in \<Rightarrow> (seek_ws seek_out,ecost) nrest" and HI
  assumes H_rule [sepref_fr_rules]: "(HI, PR_CONST H) \<in>
    (ws_in_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a ws_out_assn TYPE('l)"
begin

lemmas seek_list_rule[sepref_fr_rules] = wseek_list_impl.refine[OF H_rule]
sepref_register "wseek_body TYPE('l::len2) H"
sepref_register wseek_list_rec: "wseek_list TYPE('l::len2) H"

sepref_def wseek_body_impl is "PR_CONST (wseek_body TYPE('l::len2) H)"
  :: "(ws_in_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a ws_out_assn TYPE('l)"
  unfolding PR_CONST_def wseek_body_def
  by sepref_solver

end

text \<open>As for the band recursion, prove monotonicity from the
  defining equations of the generated functions. This step has no
  hypothesis about a supplied implementation of the recursive call.\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of lthy
    fun expose (name, binding) ctxt =
      let
        val d = Thm.axiom thy (name ^ "_def_raw")
        val (lhs, _) = Logic.dest_equals (Thm.prop_of d)
        val (c, _) = Term.dest_Const (Term.head_of lhs)
        val _ = if c = name then () else error "Not a defining equation"
      in snd (Local_Theory.note ((binding, []), [d]) ctxt) end
  in fold expose [(@{const_name wseek_body_impl}, @{binding wseek_body_impl_raw}),
       (@{const_name wseek_list_impl}, @{binding wseek_list_impl_raw}),
       (@{const_name wseek_step_impl}, @{binding wseek_step_impl_raw})] lthy end\<close>

lemma wseek_list_impl_mono[partial_function_mono]:
  "M_mono (\<lambda>rec. wseek_list_impl rec f s n ks w)"
  unfolding wseek_list_impl_raw wseek_step_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wseek_body_impl_mono:
  "M.mono_body (\<lambda>rec. wseek_body_impl rec x)"
  unfolding wseek_body_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wseek_body_mono: "mono2 (wseek_body TYPE('l::len2))"
  unfolding wseek_body_def wseek_list_def wseek_step_def wfor_def
  apply (simp only: split_beta)
  by refine_mono

definition wseek :: "'l::len2 itself \<Rightarrow> seek_ws seek_in \<Rightarrow> (seek_ws seek_out,ecost) nrest" where
  "wseek TY = RECT' (wseek_body TY)"

definition wseek_impl where
  "wseek_impl x = (ll_call (REC' wseek_body_impl x) :: _ llM)"

lemma wseek_unfold:
  "wseek TYPE('l::len2) x = consume (wseek_body TYPE('l) (wseek TYPE('l)) x) (cost ''call'' 1)"
  unfolding wseek_def by (rule RECT'_unfold[OF wseek_body_mono])

lemma wseek_hnr:
  fixes AI AO
  defines "AI \<equiv> ws_in_assn TYPE('l::len2)" and "AO \<equiv> ws_out_assn TYPE('l)"
  shows "hn_refine (hn_ctxt AI ax px) (wseek_impl px)
      (hn_invalid AI ax px) AO (wseek TYPE('l) ax)"
proof -
  have P: "hn_refine (hn_ctxt AI ax px ** \<box>) (ll_call (REC' wseek_body_impl px) :: _ llM)
      (hn_invalid AI ax px) AO (RECT' (wseek_body TYPE('l)) ax)"
  proof (rule hnr_RECT_aux[where cB="wseek_body_impl :: (_ \<Rightarrow> _ llM) \<Rightarrow> _ \<Rightarrow> _ llM" and F="\<box>" and Rx=AI and Ry=AO and F'="hn_invalid AI"])
    fix cf :: "_ \<Rightarrow> _ llM" and af ax px
    assume Rec: "\<And>x y. hn_refine (hn_ctxt AI x y ** \<box>) (cf y) (hn_invalid AI x y) AO (af x)"
    have Rec0: "\<And>x y. hn_refine (hn_ctxt AI x y) (cf y) (hn_invalid AI x y) AO (af x)"
      using Rec by (simp only: sep_conj_empty)
    have H: "(cf, PR_CONST af) \<in> AI\<^sup>d \<rightarrow>\<^sub>a AO"
      by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule Rec0[unfolded hn_ctxt_def])
    have Body: "hn_refine (hn_ctxt AI ax px) (wseek_body_impl cf px)
       (hn_invalid AI ax px) AO (wseek_body TYPE('l) af ax)"
      using wseek_body_impl.refine[OF H[unfolded AI_def AO_def], to_hnr, unfolded APP_def PR_CONST_def]
      unfolding AI_def AO_def .
    show "hn_refine (hn_ctxt AI ax px ** \<box>) (wseek_body_impl cf px)
        (hn_invalid AI ax px) AO (wseek_body TYPE('l) af ax)"
      using Body by (simp only: sep_conj_empty)
  next
    show "\<And>x. M.mono_body (\<lambda>f. wseek_body_impl f x)" by (rule wseek_body_impl_mono)
  qed
  show ?thesis unfolding wseek_def wseek_impl_def using P by (simp only: sep_conj_empty)
qed

lemma wseek_refine:
  "(wseek_impl, PR_CONST (wseek TYPE('l::len2))) \<in>
    (ws_in_assn TYPE('l) )\<^sup>d \<rightarrow>\<^sub>a ws_out_assn TYPE('l)"
  by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule wseek_hnr[unfolded hn_ctxt_def])

definition wseek_expand where
  "wseek_expand TY cfg vs W = doN {
    (n,flat) \<leftarrow> wvs_flat_take TY vs;
    (f,s,(nk,no,(ks,t,bi,os,dw,bo)),W) \<leftarrow> wseek_split TY cfg flat n W;
    mop_free flat;
    _ \<leftarrow> wouter_drop TY no os;
    wseek_list TY (wseek TY) f s nk ks (cfg,W) }"

lemma seek_dispatch:
  assumes test: "wseek_route TYPE('l::len2) cfg vs e fk \<le>
      SPECT (emb (\<lambda>r. r = (big,tag)) (lift_acost (a *m Kseek)))"
    and small: "\<not>big \<Longrightarrow> Q (False,sc,cfg,W)"
    and hit: "big \<Longrightarrow> tag \<Longrightarrow> Q (True,sc,cfg,W)"
    and expand: "big \<Longrightarrow> \<not>tag \<Longrightarrow> wseek_expand TYPE('l) cfg vs W \<le>
      SPECT (emb Q (lift_acost (n *m Kseek)))"
  shows "wseek TYPE('l) (vs,e,fk,sc,cfg,W) \<le>
    SPECT (emb Q (lift_acost ((1 + (a + ((n + 1) + 1))) *m Kseek)))"
proof -
  let ?body = "wseek_body TYPE('l) (wseek TYPE('l)) (vs,e,fk,sc,cfg,W)"
  let ?C = "(a + ((n + 1) + 1)) *m Kseek"
  have body: "?body \<le> SPECT (emb Q (lift_acost ?C))"
    unfolding wseek_body_def prod.case
    apply (rule spec_bindK[OF test], hypsubst)
    apply (simp only: prod.case vforget_ret_flat nres_bind_left_identity)
    apply (rule mif_K[OF _ _ Kseek_parts(5)])
     apply (rule mif_K[OF _ _ Kseek_parts(5)])
      apply (rule spec_retK, rule hit, assumption+)
     apply (rule expand[unfolded wseek_expand_def], assumption+)
    by (rule spec_retK, rule small, assumption)
  have price: "NREST.consume ?body (cost ''call'' 1) \<le>
      SPECT (emb Q (lift_acost (cost ''call'' 1 + ?C)))"
    unfolding lift_acost_propagate lift_acost_cost one_enat_def
    by (subst consume_emb[symmetric])
       (rule consume_mono_ecost[OF order_refl body[unfolded lift_acost_propagate lift_acost_cost one_enat_def]])
  show ?thesis
    by (subst wseek_unfold, rule spec_weaken[OF price], subst costmult_add_left,
        rule acost_add_mono_nat[OF _ acost_le_refl]) (simp only: costmult_one Kseek_parts(6))
qed

context band_ram
begin

abbreviation seek_cfg :: "nat \<Rightarrow> nat \<Rightarrow> seek_config" where
  "seek_cfg M fuel \<equiv>
    (((st True,to True,eid True,cst),(st False,to False,eid False),(ltb,mass,btab),
      (r,L,b,N),(B.bG,B.bH,B.hS,B.bS,B.bN)),M,fuel,D,d,B.lw)"

definition seek_state :: "nat \<Rightarrow> nat \<Rightarrow> seek_ws \<Rightarrow> rws \<Rightarrow> bool" where
  "seek_state M fuel y W \<longleftrightarrow> fst y = seek_cfg M fuel \<and>
    (case W of (ua,wa,pa,qa,bk,ws) \<Rightarrow>
      \<exists>wm. snd y = (ua,wa,pa,qa,map Some bk,wm) \<and> wsr RK.K wm ws)"

lemma seek_split:
  assumes P: "set vs \<subseteq> V" and vs: "sorted_wrt (<) vs" and W: "rws_ok W"
    and R: "seek_state M fuel (cfg,wm) W"
    and mag: "wmag B (xws W)" and C: "bconst B"
    and fit: "(B+8) * (B+8) * (B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep (xws W) + ttime (rbranch vs W) \<le> B"
  shows "wseek_split TYPE('l) cfg vs (length vs) wm \<le>
    SPECT (emb (\<lambda>z. branch_rel RK.K vs z (tval (rbranch vs W))) (lift_acost (ttime (rbranch vs W) *m Kseek)))"
proof -
  obtain ua wa pa qa bk ws where eq: "W = (ua,wa,pa,qa,bk,ws)" by (cases W) auto
  obtain m where c: "cfg = seek_cfg M fuel" "wm = (ua,wa,pa,qa,map Some bk,m)" "wsr RK.K m ws"
    using R unfolding eq seek_state_def fst_conv snd_conv prod.case by blast
  have w: "wmag B ws" "ep ws + ttime (rshape vs (ua,wa,pa,qa,bk,ws)) \<le> B"
    using mag bud by (simp_all only: eq snd_conv branch_projection)
  note S = wbranch_simr[OF P vs refl W[unfolded eq] c(3) w(1) C fit bt ml w(2), unfolded simr_def]
  show ?thesis unfolding eq c(1,2) wseek_split_def prod.case
    by (rule spec_weaken[OF S costmult_mono_right[OF Kseek_parts(2)]])
qed

lemma seek_unpack:
  assumes R: "branch_rel RK.K vs z x"
  obtains f s ks t bi os dw bo m where
    "z = (f,s,(length ks,length os,(map Some ks,t,bi,map Some os,dw,bo)),m)"
    "fst x = seek_answer (f=2) s"
    "fst (snd x) = RNode vs ks t bi (map (\<lambda>p. (tagab (fst p),snd p)) os) dw bo"
    "seek_state M fuel (seek_cfg M fuel,m) (snd (snd x))"
proof -
  obtain f s nk no nd m where z: "z = (f,s,(nk,no,nd),m)" by (cases z) auto
  obtain rows t bi outs dw bo where nd: "nd = (rows,t,bi,outs,dw,bo)" by (cases nd) auto
  note T = R[unfolded z branch_rel_def fst_conv snd_conv shrel_full_sized_def prod.case
      shrel_full_def wnode_cards_def nd]
  have flag: "fst x = seek_answer (f=2) s" and lengths: "nk = length rows" "no = length outs"
    and full: "wnode_full nd" and rel: "shrel RK.K vs (nd,m) (snd x)"
    using T by (simp_all add: nd wnode_cards_def)
  let ?ks = "map the rows" and ?os = "map the outs"
  have rows: "rows = map Some ?ks" "outs = map Some ?os"
    using wnode_full_tables[OF full[unfolded nd]] by (simp_all only: map_map)
  show thesis
  proof (rule that[of f s ?ks ?os t bi dw bo m])
    show "z = (f,s,(length ?ks,length ?os,(map Some ?ks,t,bi,map Some ?os,dw,bo)),m)"
      by (simp only: z nd length_map lengths rows[symmetric])
    show "fst x = seek_answer (f=2) s" by (rule flag)
    show "fst (snd x) = RNode vs ?ks t bi (map (\<lambda>p. (tagab (fst p),snd p)) ?os) dw bo"
      using rel by (simp add: shrel_def split_beta nd wnab_def comp_def)
    obtain ua wa pa qa bk ws where eq: "snd (snd x) = (ua,wa,pa,qa,bk,ws)"
      by (cases "snd (snd x)") auto
    obtain u v p h a b0 where em: "m = (u,v,p,h,a,b0)" by (cases m) auto
    show "seek_state M fuel (seek_cfg M fuel,m) (snd (snd x))"
      using rel by (simp add: seek_state_def eq shrel_def split_beta em)
  qed
qed

lemma seek_expand_cost:
  assumes P: "set vs \<subseteq> V" and vs: "sorted_wrt (<) vs" and W: "rws_ok W"
    and R: "seek_state M fuel (cfg,wm) W"
    and mag: "wmag B (xws W)" and C: "bconst B"
    and fit: "(B+8) * (B+8) * (B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep (xws W) + ttime (rbranch vs W) \<le> B"
    and children: "\<And>f s ks t bi os dw bo m.
       fst (tval (rbranch vs W)) = seek_answer (f=2) s \<Longrightarrow>
       fst (snd (tval (rbranch vs W))) = RNode vs ks t bi os dw bo \<Longrightarrow>
       seek_state M fuel (cfg,m) (snd (snd (tval (rbranch vs W)))) \<Longrightarrow>
       length ks < max_snat LENGTH('l) \<Longrightarrow>
       wseek_list TYPE('l) (wseek TYPE('l)) f s (length ks) (map Some ks) (cfg,m) \<le>
        SPECT (emb Q (lift_acost (rest *m Kseek)))"
  shows "wseek_expand TYPE('l) cfg vs wm \<le> SPECT (emb Q
     (lift_acost (((length vs+1) + (ttime (rbranch vs W) + ((2*length vs+6) + rest))) *m Kseek)))"
proof -
  have cfg: "cfg = seek_cfg M fuel" using R by (simp add: seek_state_def)
  have pn: "set vs \<subseteq> {..<N}" using P region by blast
  have dis: "distinct vs" using vs by (simp add: strict_sorted_iff)
  have len: "length vs \<le> N" using card_mono[OF finite_lessThan pn] distinct_card[OF dis] by simp
  have bounds: "length vs < max_snat LENGTH('l)" "2 * length vs + 5 < max_snat LENGTH('l)"
    "length vs + 3 < max_snat LENGTH('l)"
    using len bconst_facts(3)[OF C] shape_cube_fit[OF fit(1)] by arith+
  note S = seek_split[OF P vs W R mag C fit bt ml bud]
  note V = spec_weaken[OF wvs_flat_take_spec[OF bounds(1)] costmult_mono_right[OF Kseek_parts(3)]]
  note A = rshape_spec[OF P vs refl W]
  show ?thesis unfolding wseek_expand_def
    apply (rule spec_bindK[OF V], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF S])
    subgoal premises ax for unused z
    proof -
      obtain f s ks t bi os dw bo m where
        z: "z = (f,s,(length ks,length os,(map Some ks,t,bi,map Some os,dw,bo)),m)"
        and tag: "fst (tval (rbranch vs W)) = seek_answer (f=2) s"
        and node: "fst (snd (tval (rbranch vs W))) =
           RNode vs ks t bi (map (\<lambda>p. (tagab (fst p),snd p)) os) dw bo"
        and st: "seek_state M fuel (cfg,m) (snd (snd (tval (rbranch vs W))))"
        unfolding cfg by (rule seek_unpack[where M=M and fuel=fuel, OF ax])
      have k: "length ks \<le> length vs + 3" and o: "length os \<le> 2 * length vs + 5"
        using A(6,7) unfolding A(1)[symmetric] node[unfolded branch_projection] by (simp_all add: nabs_def)
      note K = children[OF tag node st le_less_trans[OF k bounds(3)]]
      note drop = spec_weaken[OF wouter_drop_spec[OF refl le_less_trans[OF o bounds(2)]]
          costmult_mono_right[OF Kseek_parts(4)]]
      show ?thesis unfolding z prod.case mop_free_def nres_bind_left_identity
        apply (rule spec_bindK[where a="2*length vs + 6" and b=rest])
         apply (rule spec_moreK[OF drop])
         using o apply arith
        by (rule K)
    qed
    done
qed

lemma seek_list_transfer:
  assumes n: "length ks < max_snat LENGTH('l::len2)" and rel: "R wm W"
    and W: "rws_ok W" "wmag B (xws W)" "ep (xws W) + ttime (rseek_list h ks W) \<le> B"
    and child: "\<And>xs e Y. (xs,e) \<in> set ks \<Longrightarrow> rws_ok Y \<Longrightarrow>
      wmag B (xws Y) \<Longrightarrow> ep (xws Y) + ttime (h xs e Y) \<le> B \<Longrightarrow> seek_safe B Y (h xs e Y)"
    and call: "\<And>xs e Y m. (xs,e) \<in> set ks \<Longrightarrow> rws_ok Y \<Longrightarrow>
      wmag B (xws Y) \<Longrightarrow> ep (xws Y) + ttime (h xs e Y) \<le> B \<Longrightarrow> R m Y \<Longrightarrow>
      H (xs,e,fk,sc,m) \<le> SPECT (emb (\<lambda>y. seek_rel R y (tval (h xs e Y)))
         (lift_acost ((12 * ttime (h xs e Y)) *m Kseek)))"
  shows "wseek_list TYPE('l) H fk sc (length ks) (map Some ks) wm \<le>
    SPECT (emb (\<lambda>y. seek_rel R y (tval (rseek_list h ks W)))
      (lift_acost ((12 * ttime (rseek_list h ks W)) *m Kseek)))"
proof (rule wseek_list_cost[where R=R and wm=wm and W=W, OF n rel])
  fix i m
  assume i: "i < length ks" and r: "R m (snd (tval (seek_prefix h ks W i)))"
  have hit: "(fst (ks!i),snd (ks!i)) \<in> set ks" using nth_mem[OF i] by simp
  have ok: "rws_ok (snd (tval (seek_prefix h ks W i)))"
    "wmag B (xws (snd (tval (seek_prefix h ks W i))))"
    "ep (xws (snd (tval (seek_prefix h ks W i)))) + ttime (seek_at h ks W i) \<le> B"
    by (rule seek_prefix_ok[OF i _ W]; rule child; assumption+)+
  show "H (fst (ks!i),snd (ks!i),fk,sc,m) \<le>
      SPECT (emb (\<lambda>y. seek_rel R y (tval (seek_at h ks W i)))
        (lift_acost ((12 * ttime (seek_at h ks W i)) *m Kseek)))"
    by (rule call[OF hit ok r])
qed

lemma seek_route_test:
  assumes P: "set vs \<subseteq> V" and vs: "sorted_wrt (<) vs" and C: "bconst B"
    and fit: "(B+8) * (B+8) * (B+8) < max_snat LENGTH('l::len2)" and ml: "length mass = N"
    and q: "q = seek_answer (fk=2) sc" and fuel: "0 < fuel"
  shows "wseek_route TYPE('l) (seek_cfg M fuel) vs e fk \<le>
    SPECT (emb (\<lambda>r. r = (M < fuel * G.vol (set vs), seek_tag q e \<noteq> None))
      (lift_acost ((2 * length vs + 6) *m Kseek)))"
proof -
  have dis: "distinct vs" using vs by (simp add: strict_sorted_iff)
  have pn: "set vs \<subseteq> {..<N}" using P region by blast
  have v: "\<forall>i\<in>set vs. i < length mass" using pn ml by auto
  have sum: "sum_list (map ((!) mass) vs) = G.vol (set vs)"
    by (simp only: sum_list_distinct_conv_sum_set[OF dis] G.vol_def)
  have len: "length vs \<le> N" using card_mono[OF finite_lessThan pn] distinct_card[OF dis] by simp
  have bounds: "length vs < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
      "sum_list (map ((!) mass) vs) < max_snat LENGTH('l)"
    using sum len bconst_facts(3,13)[OF C] shape_cube_fit[OF fit] G.vol_mono[OF P subset_refl] Tm by linarith+
  have le: "G.vol (set vs) \<le> M div fuel \<longleftrightarrow> fuel * G.vol (set vs) \<le> M"
    using fuel by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
  have cut: "M div fuel < G.vol (set vs) \<longleftrightarrow> M < fuel * G.vol (set vs)" using le by (metis not_le)
  have val: "tval (rroute mass vs M fuel d e fk) = (M < fuel * G.vol (set vs),seek_tag q e \<noteq> None)"
    by (simp add: rroute_def tsum_eq q sum cut)
  show ?thesis unfolding wseek_route_def prod.case
    by (rule spec_weaken[OF wroute_simr[where M=M and d=d and e=e and fk=fk, OF bounds(1,2) v bounds(3) fuel,
         unfolded simr_def val rroute_time] costmult_mono_right[OF Kseek_parts(1)]])
qed

theorem wseek_cost:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and C: "bconst B"
    and fit: "(B+8) * (B+8) * (B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and P: "set vs \<subseteq> X" and vs: "sorted_wrt (<) vs"
    and W: "rws_ok W" "wmag B (xws W)"
    and R: "seek_state (G.vol X) (2^depth_bits) m W"
    and tag: "q = seek_answer (fk=2) sc"
    and level: "i+j = 8 * depth_bits"
    and shrink: "seek_tag q e = None \<Longrightarrow> 8^j * G.vol (set vs) \<le> 7^j * G.vol X"
    and bud: "ep (xws W) + ttime (rseek (Suc i) (G.vol X) (2^depth_bits) q vs e W) \<le> B"
  defines "p \<equiv> rseek (Suc i) (G.vol X) (2^depth_bits) q vs e W"
  shows "wseek TYPE('l) (vs,e,fk,sc,m) \<le>
    SPECT (emb (\<lambda>z. seek_rel (seek_state (G.vol X) (2^depth_bits)) z (tval p))
      (lift_acost ((12 * ttime p) *m Kseek)))"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  let ?M = "G.vol X" and ?fuel = "(2::nat)^depth_bits"
  let ?R = "seek_state ?M ?fuel"
  have fuel: "0 < ?fuel" by simp
  show ?thesis unfolding p_def using P vs W R tag level shrink bud
  proof (induction i arbitrary: vs e fk sc q W m j rule: less_induct)
    case (less i)
    note sub = less.prems(1) and v = less.prems(2) and w0 = less.prems(3,4)
    note rel = less.prems(5) and tag = less.prems(6) and level = less.prems(7)
    note shrink = less.prems(8) and bud = less.prems(9)
    let ?p = "rseek (Suc i) ?M ?fuel q vs e W"
    let ?P = "set vs" and ?b = "rbranch vs W"
    let ?big = "?M < ?fuel * G.vol ?P" and ?hit = "seek_tag q e \<noteq> None"
    let ?a = "rroute mass vs ?M ?fuel d e (seek_flag q)"
    let ?cfg = "seek_cfg ?M ?fuel"
    let ?Q = "\<lambda>z. seek_rel ?R z (tval ?p)"
    have PV: "?P \<subseteq> V" by (rule subset_trans[OF sub X])
    have head: "fst m = ?cfg" using rel unfolding seek_state_def by (rule conjunct1)
    obtain wm where m: "m = (?cfg,wm)"
      by (rule that[of "snd m"]) (simp only: head[symmetric] prod.collapse)
    have wr: "?R (?cfg,wm) W" using rel m by simp
    have answer: "tval ?a = (?big,?hit)" by (rule rroute_value[OF v refl seek_tag_eq])
    note test = seek_route_test[where M="?M" and e=e, OF PV v C fit(1) ml tag fuel]
    have small: "\<not>?big \<Longrightarrow> ?Q (False,sc,?cfg,wm)"
      by (simp only: rseek.simps(2) tick_simps answer fst_conv if_False seek_rel_def prod.case snd_conv wr; simp)
    have hit: "?big \<Longrightarrow> ?hit \<Longrightarrow> ?Q (True,sc,?cfg,wm)"
      unfolding rseek.simps(2) tick_simps answer fst_conv snd_conv seek_rel_def prod.case
      using tag wr by (auto split: if_splits)
    show ?case
    proof (cases "?big \<and> \<not>?hit")
      case False
      have time: "ttime ?p = 1 + ((2 * length vs + 6) + (2 + 0))"
        unfolding rseek.simps(2) tick_simps answer rroute_time fst_conv snd_conv
        using False by (auto split: if_splits)
      show ?thesis unfolding m
        apply (rule spec_moreK[OF seek_dispatch[where n=0, OF test]])
           apply (erule small)
          apply (rule hit, assumption+)
         using False apply blast
        by (simp only: time; arith)
    next
      case True
      have big: "?big" and plain: "seek_tag q e = None" using True by simp_all
      have pos: "0 < i"
        by (rule rroute_tree(2)[OF v refl seek_tag_eq[of e q] X inv level])
          (erule shrink, simp only: answer fst_conv snd_conv, rule True)
      let ?ctr = "fst (tval ?b)" and ?Y = "snd (snd (tval ?b))"
      let ?h = "rseek i ?M ?fuel ?ctr"
      let ?tail = "case fst (snd (tval ?b)) of RNode ps ks t bi os dw bo \<Rightarrow> rseek_list ?h ks ?Y"
      have off: "\<not>?hit" using plain by simp
      have pv: "tval ?p = tval ?tail" and pt: "ttime ?p =
          1 + ((2 * length vs + 6) + (2 + (ttime ?b + ttime ?tail)))"
        unfolding rseek.simps(2) tick_simps answer rroute_time fst_conv snd_conv
          if_P[OF big] if_not_P[OF off] by (rule refl)+
      have b0: "ep (xws W) + ttime ?b \<le> B" using bud pt by arith
      note BM = rshape_mag[OF PV v refl w0 C b0[unfolded branch_projection]]
      have sort: "nsorted (fst (snd (tval ?b)))" and y: "rws_ok ?Y"
        unfolding branch_projection by (rule rshape_spec(2,3)[OF PV v refl w0(1)])+
      have ym: "wmag B (xws ?Y)" and ep: "ep (xws ?Y) \<le> ep (xws W) + ttime ?b"
        unfolding branch_projection by (rule BM(3,4))+
      have cm: "mag ?ctr \<le> B"
        unfolding branch_center[OF PV v refl w0(1)] B.band_center_def
        using region PV bconst_facts(3)[OF C]
        by (cases rule: budget_collect_cases[OF PV]) auto
      let ?n = "(length vs + 1) + (ttime ?b + ((2 * length vs + 6) + 12 * ttime ?tail))"
      have expand: "wseek_expand TYPE('l) ?cfg vs wm \<le> SPECT (emb ?Q (lift_acost (?n *m Kseek)))"
      proof (rule seek_expand_cost[OF PV v w0(1) wr w0(2) C fit bt ml b0])
        fix f :: nat and s ks t bi os dw bo m1
        assume ctr: "?ctr = seek_answer (f=2) s"
          and node: "fst (snd (tval ?b)) = RNode vs ks t bi os dw bo"
          and st: "?R (?cfg,m1) ?Y"
          and len: "length ks < max_snat LENGTH('l)"
        note kids = branch_children[OF PV v refl w0(1) node]
        have tail: "?tail = rseek_list ?h ks ?Y" by (simp only: node rnode.case)
        have price: "ep (xws ?Y) + ttime (rseek_list ?h ks ?Y) \<le> B" using ep bud[unfolded pt tail] by arith
        have mem: "(set xs,seek_tag ?ctr h) \<in> set (B.division_children budget_trial ?P)"
          if "(xs,h) \<in> set ks" for xs h
          unfolding kids[symmetric] set_map by (rule image_eqI[OF _ that]) simp
        have XS: "set xs \<subseteq> X" "sorted_wrt (<) xs" if "(xs,h) \<in> set ks" for xs h
          by (rule subset_trans[OF C.sub[OF sub big mem[OF that]] sub])
            (use sort that in \<open>auto simp: node nsorted_def\<close>)
        show "wseek_list TYPE('l) (wseek TYPE('l)) f s (length ks) (map Some ks) (?cfg,m1) \<le>
          SPECT (emb ?Q (lift_acost ((12 * ttime ?tail) *m Kseek)))"
          unfolding pv tail
        proof (rule seek_list_transfer[where R="?R", OF len st y ym price])
          fix xs h Z
          assume a: "(xs,h) \<in> set ks" "rws_ok Z" "wmag B (xws Z)" "ep (xws Z) + ttime (?h xs h Z) \<le> B"
          show "seek_safe B Z (?h xs h Z)" by (rule rseek_safe[OF X inv C XS[OF a(1)] cm a(2-4)])
        next
          fix xs h Z m'
          assume a: "(xs,h) \<in> set ks" "rws_ok Z" "wmag B (xws Z)"
            "ep (xws Z) + ttime (?h xs h Z) \<le> B" "?R m' Z"
          have lev: "i-1 + Suc j = 8 * depth_bits" using pos level by arith
          have next_shrink: "8^(Suc j) * G.vol (set xs) \<le> 7^(Suc j) * ?M" if z: "seek_tag ?ctr h = None"
          proof -
            have div: "8 * G.vol (set xs) \<le> 7 * G.vol ?P"
              by (rule C.shrink[OF sub big mem[OF a(1), unfolded z]])
            have "8^j * (8 * G.vol (set xs)) \<le> 8^j * (7 * G.vol ?P)" by (rule mult_le_mono2[OF div])
            also have "\<dots> = 7 * (8^j * G.vol ?P)" by (simp add: mult_ac)
            also have "\<dots> \<le> 7 * (7^j * ?M)" by (rule mult_le_mono2[OF shrink[OF plain]])
            finally show ?thesis by (simp add: mult_ac)
          qed
          have prev: "i-1 < i" "Suc (i-1) = i" using pos by arith+
          show "wseek TYPE('l) (xs,h,f,s,m') \<le> SPECT
            (emb (\<lambda>z. seek_rel ?R z (tval (?h xs h Z))) (lift_acost ((12 * ttime (?h xs h Z)) *m Kseek)))"
            by (rule less.IH[OF prev(1) XS[OF a(1)] a(2,3,5) ctr lev, unfolded prev(2)])
              (erule next_shrink, rule a(4))
        qed
      qed
      have price: "1 + ((2 * length vs + 6) + ((?n + 1) + 1)) \<le> 12 * ttime ?p"
        by (simp only: pt; arith)
      show ?thesis unfolding m
        by (rule spec_moreK[OF seek_dispatch[where n="?n", OF test] price])
          (erule small, rule hit, assumption+, rule expand)
    qed
  qed
qed

text \<open>The root inherits no center. Neither the depth bound nor
  the shrinkage counter is a machine input. A successful search returns
  a single vertex, and a negative result means that all leaves are small.\<close>

theorem wseek_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and C: "bconst B"
    and fit: "(B+8) * (B+8) * (B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and A: "A \<subseteq> X" and vs: "sorted_wrt (<) vs" "set vs = A"
    and W: "rws_ok W" "wmag B (xws W)"
    and R: "seek_state (G.vol X) (2^depth_bits) m W"
    and bud: "ep (xws W) + seek_bound depth_bits A \<le> B"
  defines "p \<equiv> rseek (Suc (8 * depth_bits)) (G.vol X) (2^depth_bits) None vs d W"
  shows "wseek TYPE('l) (vs,d,0,0,m) \<le> SPECT
    (emb (\<lambda>z. seek_rel (seek_state (G.vol X) (2^depth_bits)) z
      (case computed_division X depth_bits A of Inl (S,u) \<Rightarrow> Some u | Inr fs \<Rightarrow> None,
       snd (tval p))) (lift_acost ((12 * seek_bound depth_bits A) *m Kseek)))"
    "seek_safe B W p" "rws_ok (snd (tval p))"
proof -
  note RAM = rseek_result[where depth_bits=depth_bits, OF X inv A vs W(1), folded p_def]
  have price: "ep (xws W) + ttime p \<le> B" by (rule order_trans[OF add_left_mono[OF RAM(3)] bud])
  have sub: "set vs \<subseteq> X" using A vs(2) by simp
  show safe: "seek_safe B W p" unfolding p_def
    by (rule rseek_safe[OF X inv C sub vs(1) _ W price[unfolded p_def]]) simp
  show "rws_ok (snd (tval p))" by (rule RAM(2))
  have init: "8^0 * G.vol (set vs) \<le> 7^0 * G.vol X" using G.vol_mono[OF sub X] by simp
  have tag: "None = seek_answer ((0::nat)=2) (0::nat)" by simp
  have level: "8 * depth_bits + 0 = 8 * depth_bits" by simp
  show "wseek TYPE('l) (vs,d,0,0,m) \<le> SPECT
    (emb (\<lambda>z. seek_rel (seek_state (G.vol X) (2^depth_bits)) z
      (case computed_division X depth_bits A of Inl (S,u) \<Rightarrow> Some u | Inr fs \<Rightarrow> None,
       snd (tval p))) (lift_acost ((12 * seek_bound depth_bits A) *m Kseek)))"
    unfolding RAM(1)[symmetric] prod.collapse
    by (rule spec_moreK[OF wseek_cost[OF X inv C fit bt ml sub vs(1) W R tag level _ price[unfolded p_def],
         folded p_def] mult_le_mono2[OF RAM(3)]]) (rule init)
qed

lemmas wseek_llvm = llvm_costed_refinement[OF wseek_hnr wseek_bound(1)]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wseek_llvm wseek_bound wfR2_Kseek})
  then () else error "Unexpected oracle in the recursive restart search"
\<close>

end

end
