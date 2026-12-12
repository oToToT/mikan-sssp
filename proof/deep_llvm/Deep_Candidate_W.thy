section \<open>Machine code for the decision at a restart center\<close>
theory Deep_Candidate_W
  imports "Mikan_Deep_RAM.Deep_Candidate" Deep_Rebase_W Deep_Probe_W
begin

type_synonym wcandidate =
  "bool \<times> bool \<times> (nat \<times> nat) list \<times> (wnode \<times> nat list \<times> nat list) \<times> wws"

abbreviation "wcandidate_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bkt_assn TY
  \<times>\<^sub>a (wnode_assn TY \<times>\<^sub>a array_assn (snat_assn' TY) \<times>\<^sub>a array_assn (snat_assn' TY))
  \<times>\<^sub>a wws_assn TY"

definition wdeep_keep :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow>
    nat list \<Rightarrow> wws \<Rightarrow> (wcandidate,ecost) nrest" where
  "wdeep_keep TY out pts pa qa wm = doN {
     nd \<leftarrow> wenode TY;
     RETURN (True, out, pts, (nd,pa,qa), wm) }"

sepref_register "wdeep_keep TYPE('l::len2)"

sepref_def wdeep_keep_impl is "uncurry4 (PR_CONST (wdeep_keep TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (wws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wcandidate_assn TYPE('l)"
  unfolding PR_CONST_def wdeep_keep_def
  by sepref_solver

definition wdeep_candidate :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
     nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
     nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow>
     nat list \<Rightarrow> wws \<Rightarrow> (wcandidate,ecost) nrest" where
  "wdeep_candidate TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs Ps np T s ua pa qa wm = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 4*D < max_snat LENGTH('l));
     big \<leftarrow> SPECc2 ''mul'' (*) 4 D;
     (light,pts,wm) \<leftarrow> wdeep_probe TY r lt st1 to1 eid1 cst mass big D T s ua wm;
     MIf light (wdeep_keep TY True pts pa qa wm) (doN {
       (inward,qts,wm) \<leftarrow> wdeep_probe TY r lt st2 to2 eid2 cst mass big D T s ua wm;
       MIf inward (doN { wforget pts; wdeep_keep TY False qts pa qa wm }) (doN {
         nd \<leftarrow> wdeep_ending TY mass D d g h hs Ps np T pts qts pa qa;
         empty \<leftarrow> mop_dempty (wpair_assn TY) TY;
         RETURN (False,False,empty,nd,wm) }) }) }"

sepref_register "wdeep_candidate TYPE('l::len2)"

abbreviation "uncurry22_candidate f \<equiv> uncurry (uncurry21 f)"

sepref_def wdeep_candidate_impl is "uncurry22_candidate (PR_CONST (wdeep_candidate TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wcandidate_assn TYPE('l)"
  unfolding PR_CONST_def wdeep_candidate_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kcandidate_base :: "(char list,nat) acost" where
  "Kcandidate_base = Kdeep_probe + (Kdeep_ending + cost'_narray_new 0)"

definition Kcandidate :: "(char list,nat) acost" where
  "Kcandidate = Kcandidate_base + cost ''if'' 1 + cost ''if'' 1"

lemma wfR2_Kcandidate: "wfR2 Kcandidate"
  by (simp add: Kcandidate_def Kcandidate_base_def wfR2_Kdeep_probe wfR2_Kdeep_ending)

lemma Kcandidate_parts: "Kdeep_probe \<le> Kcandidate_base" "Kdeep_ending \<le> Kcandidate_base"
  "cost'_narray_new 0 \<le> Kcandidate_base"
  unfolding Kcandidate_base_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition candidate_rel :: "nat \<Rightarrow> nat list \<Rightarrow> wcandidate \<Rightarrow> candidate_result \<Rightarrow> bool" where
  "candidate_rel k Ps x y \<longleftrightarrow> fst x = fst y \<and> fst (snd x) = fst (snd y) \<and>
     fst (snd (snd y)) = map hrec (fst (snd (snd x))) \<and>
     fst (snd (snd (snd y))) = hab Ps (fst (snd (snd (snd x)))) \<and>
     wnode_full (fst (fst (snd (snd (snd x))))) \<and>
     wsr k (snd (snd (snd (snd x)))) (snd (snd (snd (snd y))))"

lemma wdeep_keep_simr:
  assumes R: "ps = map hrec pts" "wsr k wm ws"
  shows "simr (candidate_rel k Ps) Kcandidate_base
    (step 2 (True,out,ps,(RNode Ps [] 1 0 [] 0 0,pa,qa),ws))
    (wdeep_keep TYPE('l::len2) out pts pa qa wm)"
  unfolding simr_def wdeep_keep_def tick_simps
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF wenode_spec[OF Kcandidate_parts(3)]], hypsubst)
   apply (rule spec_retK[where n=0])
   apply (simp add: candidate_rel_def hab_def wnab_def wnode_full_def R)
  by simp

lemma wdeep_empty_simr:
  assumes R: "v = hab Ps h \<and> wnode_full (fst h)" "wsr k wm ws"
  shows "simr (candidate_rel k Ps) Kcandidate_base
    (step 1 (False,False,[],v,ws))
    (doN { empty \<leftarrow> mop_dempty (wpair_assn TYPE('l::len2)) TYPE('l);
      RETURN (False,False,empty,h,wm) })"
proof -
  have e: "mop_dempty (wpair_assn TYPE('l)) TYPE('l) \<le>
      SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kcandidate_base)))"
    unfolding mop_dempty_def by (rule spec_oneK[OF order_refl Kcandidate_parts(3)])
  show ?thesis unfolding simr_def tick_simps
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF e], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp add: candidate_rel_def R)
    by simp
qed

context candidate_ram
begin

lemma wdeep_candidate_simr:
  assumes P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and Ps: "sorted_wrt (<) Ps" "set Ps = P" and W: "ws_ok ws"
    and Z: "zeroed pa" "zeroed qa"
    and C: "bconst B" "Full.probe_const B" "ep ws + 2 \<le> B"
    and R: "wsr RK.K wm ws" and A: "length ua = N" "length mass = N" "np = length Ps"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (candidate_rel RK.K Ps) Kcandidate (rdeep_candidate Ps T s ua pa qa ws)
    (wdeep_candidate TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
       cst mass D d B.bG B.bH B.hS Ps np T s ua pa qa wm)"
proof -
  let ?u = "Full.rdeep_probe True D T s ua ws"
  let ?x = "tval ?u"
  let ?w = "snd (snd ?x)"
  let ?v = "Full.rdeep_probe False D T s ua ?w"
  let ?y = "tval ?v"
  let ?p = "fst (snd ?x)" and ?q = "fst (snd ?y)"
  note S = Full.rdeep_probe_spec[where out=True and delta=D, OF refl P W]
  note X = Full.rdeep_probe_records[where out=True and delta=D, OF P W]
  note Y = Full.rdeep_probe_records[where out=False and delta=D, OF P S(2)]
  have t: "Suc (ep ws) \<le> B" "Suc (ep ?w) \<le> B" using C(3) S(3) by simp_all
  have sev: "7 < max_snat LENGTH('l)" using cube_fit(1)[OF fit(1)] by linarith
  note f = cube_fit(3)[OF fit(1)] fit(2) sev
  note left = Full.wdeep_probe_simr[where out=True and delta=D, OF refl P W R C(2) t(1) A(1,2) f]
  have pn: "P \<subseteq> {..<N}" using P(1) region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have tb: "T \<le> B" by (rule Full.deep_probe_fits(1)[where delta=D, OF C(2) refl P(1,4)])
  have np: "np \<le> B" using A(3) Ps(2) P(4) distinct_card[OF dis] card_le_vol[OF pn] tb by simp
  have ab: "length pa = N" "length qa = N" using Z by (simp_all add: zeroed_def)
  have vp: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa" using pn Ps(2) ab by auto
  have bounds: "length ?p \<le> B" "vol_pts mass ?p \<le> B" "length ?q \<le> B" "vol_pts mass ?q \<le> B"
    by (intro order.trans[OF X(3) tb] order.trans[OF X(4) tb] order.trans[OF Y(3) tb] order.trans[OF Y(4) tb])+
  have vl: "\<forall>x\<in>set pts. snd x < N" if "ps = map hrec pts" "\<forall>x\<in>set (map snd ps). x < N"
    for pts ps using that by (simp add: hrec_def)
  note k = Kcandidate_parts
  note left' = simr_mono[OF simr_mono[OF simr_mono[OF left k(1)] K_le_if] K_le_if]
  have fits: "4 < max_snat LENGTH('l) \<and> 4*D < max_snat LENGTH('l)"
    using D_upper bconst_facts(4)[OF C(1)] cube_fit(1)[OF fit(1)] by linarith
  have mul: "cost ''mul'' 1 \<le> Kcandidate"
    unfolding Kcandidate_def Kcandidate_base_def Kdeep_ending_def
    by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  have four: "simr (=) Kcandidate (step 1 (4*D)) (SPECc2 ''mul'' (*) 4 D)"
    unfolding simr_def tick_simps by (rule specc2_K[OF mul])
  show ?thesis unfolding rdeep_candidate_def wdeep_candidate_def Kcandidate_def
    apply (unfold simr_def)
    apply (rule spec_assertK[OF fits])
    apply (fold simr_def)
    apply (rule simr_bind_eq[OF four[unfolded Kcandidate_def]])
    apply (unfold tick_simps)
    apply (rule simr_bind[OF left'])
    subgoal premises r1 for x
    proof -
      obtain a pts wm' where x: "x = (a,pts,wm')" by (cases x) auto
      have L: "a = fst ?x" "?p = map hrec pts" "wsr RK.K wm' ?w"
        using r1 by (simp_all add: deep_probe_rel_def x)
      note right = Full.wdeep_probe_simr[where out=False and delta=D, OF refl P S(2) L(3) C(2) t(2) A(1,2) f]
      note right' = simr_mono[OF simr_mono[OF right k(1)] K_le_if]
      show ?thesis unfolding x prod.case L(1)
        apply (rule simr_mif)
           apply (rule simr_mono[OF wdeep_keep_simr[OF L(2,3)] K_le_if])
          apply (rule simr_bind[OF right'])
          subgoal premises r2 for y
          proof -
            obtain b qts wm'' where y: "y = (b,qts,wm'')" by (cases y) auto
            have Q: "b = fst ?y" "?q = map hrec qts" "wsr RK.K wm'' (snd (snd ?y))"
              using r2 by (simp_all add: deep_probe_rel_def y)
            have vs: "\<forall>x\<in>set pts. snd x < length mass" "\<forall>x\<in>set qts. snd x < length mass"
              "\<forall>x\<in>set pts. snd x < length pa" "\<forall>x\<in>set qts. snd x < length qa"
              unfolding A(2) ab by (intro vl[OF L(2) X(2)] vl[OF Q(2) Y(2)])+
            note heavy = wdeep_ending_simr[OF L(2) Q(2) vs(1,2) bounds C(1) fit(1) vs(3,4) A(3) np vp]
            show ?thesis unfolding y prod.case Q(1)
              apply (rule simr_mif)
                 apply (simp only: wforget_ret nres_bind_left_identity)
                 apply (rule wdeep_keep_simr[OF Q(2,3)])
                apply (rule simr_bind[OF simr_mono[OF heavy k(2)]])
                apply (erule wdeep_empty_simr[OF _ Q(3)])
               apply simp
              by simp
          qed
         apply simp
        by (simp split: if_splits)
    qed
    done
qed

lemmas wdeep_candidate_bound =
  simb_budget[OF wdeep_candidate_simr[unfolded simr_simb] rdeep_candidate_spec(2)]

lemmas wdeep_candidate_bound_llvm =
  llvm_costed_refinement[OF wdeep_candidate_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_candidate_bound[unfolded simb_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_ram.wdeep_candidate_bound_llvm wfR2_Kcandidate})
  then () else error "Unexpected oracle in the candidate instruction bound"
\<close>

end
