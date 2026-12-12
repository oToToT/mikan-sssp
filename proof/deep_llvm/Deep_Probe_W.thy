section \<open>Searching and classifying a restart center on machine words\<close>
theory Deep_Probe_W
  imports Deep_Center_W "Mikan_Deep_RAM.Deep_Probe"
begin

definition wdeep_probe :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wws
    \<Rightarrow> (bool \<times> (nat \<times> nat) list \<times> wws,ecost) nrest" where
  "wdeep_probe TY r lt st to eid cst mass D delta T s ua ws = (case ws of (lab,seen,qm,t) \<Rightarrow> doN {
     cap \<leftarrow> wcd TY D;
     (lab,seen,qm,pts,stop,key) \<leftarrow> wsearch TY r lt st to eid cst ua mass cap t s T lab seen qm;
     light \<leftarrow> wdeep_light TY mass pts delta T;
     epoch \<leftarrow> wsuc TY t;
     RETURN (light, pts, lab, seen, qm, epoch) })"

sepref_register "wdeep_probe TYPE('l::len2)"

sepref_def wdeep_probe_impl is "uncurry12 (PR_CONST (wdeep_probe TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a bkt_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wdeep_probe_def
  by sepref_solver

definition Kdeep_probe :: "(char list,nat) acost" where
  "Kdeep_probe = Ks + (Kdeep_light + (cost ''mul'' 1 + cost ''add'' 1))"

lemma wfR2_Kdeep_probe: "wfR2 Kdeep_probe"
proof -
  have s: "wfR2 Ks"
    unfolding Ks_def blk_fresh_def blk_short_def blk_settle_def blk_cond_def blk_dcond_def blk_init_def
      for_it_cost_def for_exit_cost_def dpush_acost_def Kdyn_def
    by (simp add: wfR2_Kx wfR2_costmult)
  show ?thesis by (simp add: Kdeep_probe_def s wfR2_Kdeep_light)
qed

definition deep_probe_rel where
  "deep_probe_rel K x y \<longleftrightarrow> fst x = fst y \<and> fst (snd y) = map hrec (fst (snd x)) \<and>
     wsr K (snd (snd x)) (snd (snd y))"

context band_ram
begin

lemma wdeep_probe_simr:
  assumes grid: "D = 4*delta" and P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and W: "ws_ok ws" "wsr RK.K wsm ws" and C: "probe_const B" "Suc (ep ws) \<le> B"
    and L: "length ua = N" "length mass = N"
    and fit: "2*B+4 < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)" "7 < max_snat LENGTH('l)"
  shows "simr (deep_probe_rel RK.K) Kdeep_probe (rdeep_probe out delta T s ua ws)
    (wdeep_probe TYPE('l) r ltb (st out) (to out) (eid out) cst mass D delta T s ua wsm)"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  obtain qm where em: "wsm = (lab,seen,qm,t)" and bq: "brel (Suc RK.K) qm (snd q)"
    using W(2) by (cases wsm) (auto simp: ws wsr_def)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    using W(1) by (simp_all add: ws ws_ok_def)
  note lim = deep_probe_fits[OF C(1) grid P(1,4)]
  have ok: "(\<lambda>v. v < N \<and> ua ! v) = (\<lambda>v. v \<in> P)" using P(3) by (auto simp: marked_def)
  interpret S: search_ram N "st out" "to out" "eid out" cst "\<lambda>v. v < N \<and> ua ! v"
      mass s "int (2*D)" t r k w ltb
    unfolding ok by (rule ram_search[OF P(1,2)])
  have t: "Suc t \<le> B" using C(2) by (simp add: ws)
  have sc: "S.sconst B" using C(1) t unfolding S.sconst_def probe_const_def nat_int by simp
  have U: "\<forall>u<N. (u<N \<and> ua ! u) \<longleftrightarrow> ua ! u" by simp
  note search = S.wsearch_simr[OF w0 bq lim(1) L(1) U L(2) sc fit(1,2)]
  obtain la se qq ps inc where result: "tval (S.rsearch T lab seen q) = (la,se,qq,ps,inc)"
    by (cases "tval (S.rsearch T lab seen q)") auto
  note A = side_search[OF P(1) subset_refl P(2-4) w0, of out T]
  have records: "length ps \<le> T" "set (map snd ps) \<subseteq> P" "vol_pts mass ps \<le> T"
    using A(10,12,13) unfolding result by simp_all
  have K: "Ks \<le> Kdeep_probe" "Kdeep_light \<le> Kdeep_probe"
      "cost ''mul'' 1 \<le> Kdeep_probe" "cost ''add'' 1 \<le> Kdeep_probe"
    unfolding Kdeep_probe_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have small: "B < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    "2*D < max_snat LENGTH('l)" "t+1 < max_snat LENGTH('l)" "7*delta < max_snat LENGTH('l)"
    using fit(1) lim(2,3) t by linarith+
  have scan: "simr (=) Kdeep_probe (tdeep_light mass ps delta T) (wdeep_light TYPE('l) mass pts delta T)"
    if e: "ps = map hrec pts" for pts
  proof -
    have v: "\<forall>x\<in>set pts. snd x < length mass"
      using records(2) region P(1) unfolding L(2) e by (auto simp: hrec_def)
    show ?thesis by (rule simr_mono[OF wdeep_light_simr[OF e v
       order.trans[OF records(1) lim(1)] order.trans[OF records(3) lim(1)] small(1) fit(3) small(5)] K(2)])
  qed
  show ?thesis
    unfolding rdeep_probe_def wdeep_probe_def ws em prod.case
    apply (rule simr_bind_eq[OF wcd_simr[OF small(2,3) K(3)]])
    apply (simp only: tick_simps)
    apply (rule simr_bind_rel6[OF simr_mono[OF search K(1)] result,
      where Q = "\<lambda>c d e f. brel (Suc RK.K) c (snd qq) \<and> ps = map hrec d"])
    subgoal by (simp add: S.wsrel_def)
    apply (elim conjE)
    apply (simp (no_asm) only: fst_conv snd_conv prod.case)
    apply (rule simr_bind_eq[OF scan], assumption)
    apply (rule simr_bind_eq[OF wsuc_simr[OF small(4) K(4)]])
    apply (rule simr_ret)
    by (simp add: deep_probe_rel_def wsr_def)
qed

lemmas wdeep_probe_llvm =
  llvm_costed_refinement[OF wdeep_probe_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_probe_simr[unfolded simr_def]]

corollary wdeep_probe_bound:
  assumes grid: "D = 4*delta" and P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and W: "ws_ok ws" "wsr RK.K wsm ws" and C: "probe_const B" "Suc (ep ws) \<le> B"
    and L: "length ua = N" "length mass = N"
    and fit: "2*B+4 < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)" "7 < max_snat LENGTH('l)"
  shows "simb (deep_probe_rel RK.K) Kdeep_probe ((SC + 6) * (T + 1) + 2)
     (rdeep_probe out delta T s ua ws)
     (wdeep_probe TYPE('l) r ltb (st out) (to out) (eid out) cst mass D delta T s ua wsm)"
  by (rule simb_budget[OF wdeep_probe_simr[OF grid P W C L fit, unfolded simr_simb]
       rdeep_probe_spec(4)[OF grid P W(1)]])

lemmas wdeep_probe_bound_llvm =
  llvm_costed_refinement[OF wdeep_probe_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_probe_bound[unfolded simb_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wdeep_probe_llvm band_ram.wdeep_probe_bound_llvm wfR2_Kdeep_probe})
  then () else error "Unexpected oracle in a timed restart search"
\<close>

end
