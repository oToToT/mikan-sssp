section \<open>The three outcomes of an attempt\<close>
theory Deep_Judge_W
  imports Deep_Locate_W Deep_Candidate_W
begin

text \<open>With no proposed center, return empty arrays in both result
  positions. Otherwise try the center in the full parent. A light
  decision transfers a record array to the caller, a heavy decision
  transfers a node. The other position is empty in each case.\<close>

abbreviation "vacant_node \<equiv> (([],1,0,[],0,0) :: wnode)"

definition wjudge_at :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow>
    nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wws \<Rightarrow> (wcandidate,ecost) nrest" where
  "wjudge_at TY cfg Ps np a s pa qa wm = (case cfg of
     (((st1,to1,eid1,cst),(st2,to2,eid2),(lt,ms,_),(r,_,_,_),(g,h,hs,_,_)),T,_,D,d,_) \<Rightarrow>
       wdeep_candidate TY r lt st1 to1 eid1 st2 to2 eid2 cst ms D d g h hs Ps np T s a pa qa wm)"

definition wjudge :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool \<Rightarrow>
    nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wws \<Rightarrow> (wcandidate,ecost) nrest" where
  "wjudge TY cfg Ps np a seen s pa qa wm = MIf seen
     (wjudge_at TY cfg Ps np a s pa qa wm)
     (doN {
        nd \<leftarrow> wenode TY;
        pts \<leftarrow> mop_dempty (wpair_assn TY) TY;
        RETURN (False,False,pts,(nd,pa,qa),wm) })"

sepref_register "wjudge_at TYPE('l::len2)" "wjudge TYPE('l::len2)"

sepref_def wjudge_at_impl is "uncurry7 (PR_CONST (wjudge_at TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d
     *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcandidate_assn TYPE('l)"
  unfolding PR_CONST_def wjudge_at_def
  by sepref

sepref_def wjudge_impl is "uncurry8 (PR_CONST (wjudge TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcandidate_assn TYPE('l)"
  unfolding PR_CONST_def wjudge_def
  by sepref_solver

definition Kjudge :: "(char list,nat) acost" where
  "Kjudge = Kcandidate + cost ''if'' 1"

lemma wfR2_Kjudge: "wfR2 Kjudge"
  by (simp add: Kjudge_def wfR2_Kcandidate)

lemma judge_costs: "Kcandidate \<le> Kjudge" "cost ''if'' 1 \<le> Kjudge" "cost'_narray_new 0 \<le> Kjudge"
  unfolding Kjudge_def Kcandidate_def Kcandidate_base_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma vacant_node_iff:
  "wnab Ps nd = RNode Ps [] 1 0 [] 0 0 \<longleftrightarrow> nd = vacant_node"
  by (cases nd) (auto simp: wnab_def split: prod.splits)

context candidate_attempt
begin

definition judge_choice where
  "judge_choice cs Ps seen s lit out pts nd =
    (if seen then
        (if lit then nd = vacant_node \<and> records_ok out P s (map hrec pts) \<and>
             (\<exists>Z. deep_attempt cs = Inl (Z,s,out))
         else pts = [] \<and> wnode_full nd \<and> nsorted (wnab Ps nd) \<and> deep_attempt cs = Inr (Inl (nabs (wnab Ps nd))))
       else \<not>lit \<and> pts = [] \<and> nd = vacant_node \<and>
         (\<exists>node fs. deep_attempt cs = Inr (Inr (node,attempt_region cs,fs)) \<and>
            computed_division P (2^e) (attempt_region cs) = Inr fs))"

definition judge_answer where
  "judge_answer cs Ps seen s B ws z \<longleftrightarrow>
    (case z of (lit,out,pts,(nd,pa,qa),wm) \<Rightarrow>
      zeroed pa \<and> zeroed qa \<and>
      (\<exists>ws'. wsr RK.K wm ws' \<and> ws_ok ws' \<and> wmag B ws' \<and> ep ws' \<le> ep ws + 2) \<and>
      judge_choice cs Ps seen s lit out pts nd)"

lemma candidate_empty_fields:
  fixes Ps T s a pa qa ws
  defines "z \<equiv> tval (rdeep_candidate Ps T s a pa qa ws)"
  shows "fst z \<Longrightarrow> fst (center_layout z) = RNode Ps [] 1 0 [] 0 0"
    "\<not>fst z \<Longrightarrow> center_records z = []"
  unfolding z_def rdeep_candidate_def
  by (simp_all add: tick_simps split: if_splits)

lemma candidate_judge:
  assumes cs: "attempt_centers_ok cs"
    and div: "computed_division P (2^e) (attempt_region cs) = Inl (Z,s)"
    and a: "marked a = P" and ps: "sorted_wrt (<) Ps" "set Ps = P"
    and W: "ws_ok ws" and zero: "zeroed pa" "zeroed qa"
    and mag: "mag (tval (rdeep_candidate Ps (G.vol P) s a pa qa ws)) \<le> B"
    and rel: "candidate_rel RK.K Ps y (tval (rdeep_candidate Ps (G.vol P) s a pa qa ws))"
  shows "judge_answer cs Ps True s B ws y"
proof -
  let ?v = "tval (rdeep_candidate Ps (G.vol P) s a pa qa ws)"
  obtain lit out pts nd u v wm where y: "y = (lit,out,pts,(nd,u,v),wm)"
    by (cases y) (auto split: prod.splits)
  have r: "fst ?v = lit" "fst (snd ?v) = out" "center_records ?v = map hrec pts"
    "center_layout ?v = (wnab Ps nd,u,v)" "wsr RK.K wm (center_workspace ?v)" "wnode_full nd"
    using rel unfolding y candidate_rel_def hab_def fst_conv snd_conv prod.case by auto
  note C = candidate_in_attempt[OF cs div a refl ps W zero]
  have ok: "ws_ok (center_workspace ?v)" and stamp: "ep (center_workspace ?v) \<le> ep ws + 2"
    and zeros: "zeroed u" "zeroed v"
    using C(2) unfolding center_ok_def r(4) fst_conv snd_conv by blast+
  have m: "mag (center_workspace ?v) \<le> B" by (intro mag_snd_le mag)
  have fit: "wmag B (center_workspace ?v)" using m
    by (cases "center_workspace ?v") (simp add: wmag_def)
  have payload: "if lit then nd = vacant_node \<and> records_ok out P s (map hrec pts) \<and>
             (\<exists>Z. deep_attempt cs = Inl (Z,s,out))
         else pts = [] \<and> wnode_full nd \<and> nsorted (wnab Ps nd) \<and> deep_attempt cs = Inr (Inl (nabs (wnab Ps nd)))"
  proof (cases lit)
    case True
    have L: "fst ?v" by (simp only: r True)
    have empty: "nd = vacant_node"
      using candidate_empty_fields(1)[OF L] by (simp only: r(4) fst_conv vacant_node_iff)
    have records: "records_ok out P s (map hrec pts)"
      using C(2) unfolding center_ok_def r if_P[OF True] by blast
    have hit: "deep_attempt cs = Inl (Z,s,out)"
      using C(1) by (simp only: center_answer_def r True if_True sum.case)
    show ?thesis by (simp only: True if_True empty records; use hit in blast)
  next
    case False
    have H: "\<not> fst ?v" by (simp only: r False not_False_eq_True)
    have empty: "pts = []" using candidate_empty_fields(2)[OF H] by (simp add: r)
    have sorted: "nsorted (wnab Ps nd)"
      using C(2) unfolding center_ok_def r if_not_P[OF False] fst_conv by blast
    have hit: "deep_attempt cs = Inr (Inl (nabs (wnab Ps nd)))"
      using C(1) by (simp only: center_answer_def r False if_False sum.case fst_conv)
    show ?thesis by (simp only: False if_False empty r(6) sorted hit; simp)
  qed
  show ?thesis
    unfolding y judge_answer_def prod.case judge_choice_def if_True
    by (intro conjI zeros payload, rule exI[where x="center_workspace ?v"], intro conjI r(5) ok fit stamp)
qed


theorem wjudge_bound:
  assumes cs: "attempt_centers_ok cs" and proposal: "proposed cs = seek_answer seen s"
    and ps: "sorted_wrt (<) Ps" "set Ps = P" and a: "length a = N" "marked a = P"
    and W: "ws_ok ws" "wmag B ws" and R: "wsr RK.K wm ws" and zero: "zeroed pa" "zeroed qa"
    and C: "bconst B" "Full.probe_const B" "ep ws + 2 \<le> B" and ml: "length mass = N"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "wjudge TYPE('l) locate_cfg Ps (length Ps) a seen s pa qa wm \<le>
    SPECT (emb (judge_answer cs Ps seen s B ws)
      (lift_acost ((candidate_cost * (G.vol P + 1) + 1) *m Kjudge)))"
proof (unfold wjudge_def, rule mif_K[OF _ _ judge_costs(2)])
  assume yes: "seen"
  have seen_eq: "seen = True" using yes by simp
  let ?A = "attempt_region cs"
  obtain Z where div: "computed_division P (2^e) ?A = Inl (Z,s)"
    using proposal yes by (cases "computed_division P (2^e) ?A") (auto split: prod.splits)
  have sub: "?A \<subseteq> P" by (rule attempt_region_sub[OF cs])
  have member: "s \<in> P"
    using computed_division_post[where depth_bits="2^e", OF P(1,3) sub] sub
    by (simp only: div sum.case prod.case; blast)
  have mags: "mag pa \<le> B" "mag qa \<le> B" by (simp_all only: zeroed_mag[OF zero(1)] zeroed_mag[OF zero(2)] zero_le)
  note m = rdeep_candidate_mag(2)[OF P(1) member a(2) refl ps(2) W(1) C(1,2) W(2) C(3) mags]
  note S = wdeep_candidate_simr[OF P(1) member a(2) refl ps W(1) zero C R a(1) ml refl fit]
  note T = rdeep_candidate_spec(2)[OF P(1) member a(2) refl ps W(1) zero]
  show "wjudge_at TYPE('l) locate_cfg Ps (length Ps) a s pa qa wm \<le>
    SPECT (emb (judge_answer cs Ps seen s B ws)
      (lift_acost ((candidate_cost * (G.vol P + 1)) *m Kjudge)))"
    unfolding wjudge_at_def prod.case seen_eq
    by (rule spec_postK[OF spec_moreK[OF simr_mono[OF S judge_costs(1), unfolded simr_def] T]])
      (rule candidate_judge[OF cs div a(2) ps W(1) zero m], assumption)
next
  assume no: "\<not>seen"
  let ?A = "attempt_region cs"
  obtain fs where div: "computed_division P (2^e) ?A = Inr fs"
    using proposal no by (cases "computed_division P (2^e) ?A") (auto split: prod.splits)
  have post: "judge_answer cs Ps seen s B ws (False,False,[],(vacant_node,pa,qa),wm)"
    unfolding judge_answer_def prod.case judge_choice_def if_not_P[OF no]
    apply (rule conjI[OF zero(1)], rule conjI[OF zero(2)], rule conjI)
     apply (rule exI[where x=ws], intro conjI R W, simp)
    by (simp add: deep_attempt_def div)
  have allocation: "mop_dempty (wpair_assn TYPE('l)) TYPE('l) \<le>
      SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kjudge)))"
    unfolding mop_dempty_def by (rule spec_oneK[OF order_refl judge_costs(3)])
  show "(doN {
        nd \<leftarrow> wenode TYPE('l);
        pts \<leftarrow> mop_dempty (wpair_assn TYPE('l)) TYPE('l);
        RETURN (False,False,pts,(nd,pa,qa),wm) }) \<le>
    SPECT (emb (judge_answer cs Ps seen s B ws)
      (lift_acost ((candidate_cost * (G.vol P + 1)) *m Kjudge)))"
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wenode_spec[OF judge_costs(3)]], hypsubst)
     apply (rule spec_bindK[OF allocation], hypsubst)
     apply (rule spec_retK[where n=0], rule post)
    by (simp add: distrib_left)
qed

lemmas wjudge_llvm =
  llvm_costed_refinement[OF wjudge_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wjudge_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wjudge_llvm wfR2_Kjudge})
  then () else error "Unexpected oracle in the three-way decision"
\<close>

end
