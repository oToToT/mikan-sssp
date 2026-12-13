section \<open>Timed LLVM search from an entire seed set\<close>
theory Batch_Probe_W
  imports Batch_Reader_W "Mikan_Batch_RAM.Batch_Probe" "Mikan_Deep_LLVM.Deep_Probe_W"
begin

type_synonym seed_params = "nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat"

abbreviation seed_params_assn :: "'l::len2 itself \<Rightarrow> seed_params \<Rightarrow> _ \<Rightarrow> assn" where
  "seed_params_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a
     snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

definition wbatch_probe :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wws
    \<Rightarrow> (wbatch_answer \<times> (nat \<times> nat) list \<times> wws,ecost) nrest" where
  "wbatch_probe TY r ltb st to eid cst mass reader_mass bt params src_id b ua ws =
    (case params of (D,M,L,G,n,den) \<Rightarrow> case ws of (lab,seen,qm,t) \<Rightarrow> doN {
       cap \<leftarrow> wcd TY D;
       debit \<leftarrow> mop_array_nth mass src_id;
       ASSERT (debit+b < max_snat LENGTH('l));
       lim \<leftarrow> SPECc2 ''add'' (+) debit b;
       (la,se,qq,ps,stop,key) \<leftarrow> wsearch TY r ltb st to eid cst ua mass cap t src_id lim lab seen qm;
       ASSERT (2 < max_snat LENGTH('l) \<and> 2*M < max_snat LENGTH('l) \<and> 2*M+1 < max_snat LENGTH('l));
       twice \<leftarrow> SPECc2 ''mul'' (*) 2 M;
       H \<leftarrow> SPECc2 ''add'' (+) twice 1;
       rank \<leftarrow> wbatch_rank TY reader_mass ps bt L M H G n D den stop key;
       epoch \<leftarrow> wsuc TY t;
       RETURN (rank,ps,la,se,qq,epoch) })"

sepref_register "wbatch_probe TYPE('l::len2)"

sepref_def wbatch_probe_impl is "uncurry13 (PR_CONST (wbatch_probe TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbatch_answer_assn TYPE('l) \<times>\<^sub>a bkt_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_probe_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kbatch_probe :: "(char list,nat) acost" where
  "Kbatch_probe = Ks + (Kd + (mop_array_nth_cost + (cost ''mul'' 1 + cost ''add'' 1)))"

lemma wfR2_Kbatch_probe: "wfR2 Kbatch_probe"
proof -
  have s: "wfR2 Ks"
    unfolding Ks_def blk_fresh_def blk_short_def blk_settle_def blk_cond_def blk_dcond_def blk_init_def
      for_it_cost_def for_exit_cost_def dpush_acost_def Kdyn_def
    by (simp add: wfR2_Kx wfR2_costmult)
  show ?thesis unfolding Kbatch_probe_def Kd_def Kc_def using s wfR2_Kp by simp
qed

definition batch_probe_rel where
  "batch_probe_rel K x y \<longleftrightarrow> batch_rank_abs (fst x) = fst y \<and> fst (snd y) = map hrec (fst (snd x)) \<and>
    wsr K (snd (snd x)) (snd (snd y))"


lemma batch_probe_parts:
  "Ks \<le> Kbatch_probe" "Kd \<le> Kbatch_probe" "mop_array_nth_cost \<le> Kbatch_probe"
  "cost ''mul'' 1 \<le> Kbatch_probe" "cost ''add'' 1 \<le> Kbatch_probe"
  unfolding Kbatch_probe_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma probe_plus:
  "simr (=) Kbatch_probe (step 1 (x+y::nat)) (SPECc2 ''add'' (+) x y)"
  using specc2_K[OF batch_probe_parts(5), of "(+)" x y] by (simp only: simr_def tick_simps)

lemma probe_twice:
  "simr (=) Kbatch_probe (step 1 (2*x::nat)) (SPECc2 ''mul'' (*) 2 x)"
  using specc2_K[OF batch_probe_parts(4), of "(*)" "2::nat" x] by (simp only: simr_def tick_simps)


context batch_probe
begin

abbreviation "wprobe TY b ws \<equiv> wbatch_probe TY r ltb st to eid cst mass reader_mass bt (D,M,L,G,n,4*G*n) src_id b ua ws"

lemma wprobe_simr:
  assumes state: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    and rel: "brel (Suc RK.K) qm (snd q)"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "scan_fits b B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (batch_probe_rel RK.K) Kbatch_probe (probe b (lab,seen,q,t))
    (wprobe TYPE('l) b (lab,seen,qm,t))"
proof -
  note f = scan_limits[OF c]
  note K = batch_probe_parts
  let ?W = "max_snat LENGTH('l)"
  have small: "B < ?W" "2 < ?W" "2*D < ?W" "limit b < ?W" "2*M < ?W" "2*M+1 < ?W" "t+1 < ?W" "24*L < ?W"
    using f(2-6) cube_fit(3)[OF fit(1)] by arith+
  have v: "src_id < length mass" using Q.c len(2) by simp
  have lookup: "simr (=) Kbatch_probe (step 1 (mass!src_id)) (mop_array_nth mass src_id)"
    using nth_K[OF v K(3)] by (simp only: simr_def tick_simps)
  have ok: "\<forall>u<N. (u \<in> U) \<longleftrightarrow> ua!u" unfolding mark by simp
  note search = R.wsearch_simr[OF state rel f(2) len(1) ok len(2) f(1) cube_fit(3)[OF fit(1)] fit(2)]
  obtain la se qq ps stop_at where run: "tval (raw b lab seen q) = (la,se,qq,ps,stop_at)"
    by (cases "tval (raw b lab seen q)") auto
  note P = raw_post[OF state run]
  interpret J: rreader reader_mass ps bt L M G n D "4*G*n" 0 by unfold_locales (rule table)
  have read: "simr (\<lambda>x z. z = batch_rank_abs x) Kbatch_probe (test ps stop_at)
      (wbatch_rank TYPE('l) reader_mass pts bt L M (2*M+1) G n D (4*G*n) stop ik)"
    if pts: "ps = map hrec pts" and key: "stop_at = (if stop then Some (int ik) else None)" for pts stop ik
  proof -
    have V: "\<forall>x\<in>set pts. snd x < length reader_mass" using P(4) unfolding len(3) pts by (auto simp: hrec_def)
    show ?thesis unfolding key
      by (rule simr_mono[OF J.wbatch_rank_simr[OF pts V trace_fits[OF c P(2,3)] len(4) fit(1) f(4) small(8)] K(2)])
  qed
  show ?thesis
    unfolding rbatch_probe_def wbatch_probe_def prod.case marked
    apply (rule simr_bind_eq[OF wcd_simr[OF small(2,3) K(4)]])
    apply (rule simr_bind_eq[OF lookup])
    apply (simp only: tick_simps small ASSERT_True nres_bind_left_identity)
    apply (rule simr_bind_eq[OF probe_plus])
    apply (simp (no_asm) only: tick_simps)
    apply (rule simr_bind_rel6[OF simr_mono[OF search K(1)] run,
      where Q = "\<lambda>c d e f. brel (Suc RK.K) c (snd qq) \<and> ps = map hrec d \<and>
        stop_at = (if e then Some (int f) else None)"])
    subgoal by (simp add: R.wsrel_def)
    apply (elim conjE)
    apply (simp (no_asm) only: fst_conv snd_conv prod.case small simp_thms ASSERT_True nres_bind_left_identity)
    apply (rule simr_bind_eq[OF probe_twice])
    apply (simp (no_asm) only: tick_simps)
    apply (rule simr_bind_eq[OF probe_plus])
    apply (simp (no_asm) only: tick_simps)
    apply (rule simr_bind[OF read], assumption, assumption)
    apply (rule simr_bind_eq[OF wsuc_simr[OF small(7) K(5)]])
    apply (rule simr_ret)
    by (simp add: batch_probe_rel_def wsr_def)
qed

theorem wprobe_bound:
  assumes state: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    and rel: "brel (Suc RK.K) qm (snd q)"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "scan_fits b B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "wprobe TYPE('l) b (lab,seen,qm,t) \<le>
    SPECT (emb (\<lambda>x. batch_rank_abs (fst x) = decision b \<and>
       batch_probe_rel RK.K x (tval (probe b (lab,seen,q,t)))) (lift_acost (scan_cost b *m Kbatch_probe)))"
proof -
  note S = wprobe_simr[OF state rel len c fit]
  note P = probe_spec[where b=b, OF state]
  have A: "simr (\<lambda>x y. batch_rank_abs (fst x) = decision b \<and> batch_probe_rel RK.K x y)
       Kbatch_probe (probe b (lab,seen,q,t)) (wprobe TYPE('l) b (lab,seen,qm,t))"
    by (rule simr_rel[OF S], rule conjI, rule trans[OF _ P(1)]) (simp_all only: batch_probe_rel_def; blast)
  show ?thesis by (rule spec_weaken[OF A[unfolded simr_def] costmult_mono_left[OF P(2)]])
qed

lemmas wprobe_llvm =
  llvm_costed_refinement[OF wbatch_probe_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wprobe_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_probe.wprobe_llvm wfR2_Kbatch_probe})
  then () else error "Unexpected oracle in the LLVM seeded search"
\<close>

end
