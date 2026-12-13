section \<open>Two searches and their decision in LLVM\<close>
theory Batch_Pair_W
  imports Batch_Vote_W "Mikan_Batch_RAM.Batch_Pair"
begin

definition wbatch_pair :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wws \<Rightarrow> (wvote \<times> wws,ecost) nrest" where
  "wbatch_pair TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id b ua ws = doN {
     (x,xs,w1) \<leftarrow> wbatch_probe TY r ltb st1 to1 eid1 cst mass reader_mass bt params src_id b ua ws;
     wforget xs;
     (y,ys,w2) \<leftarrow> wbatch_probe TY r ltb st2 to2 eid2 cst mass reader_mass bt params src_id b ua w1;
     wforget ys;
     vote \<leftarrow> wbatch_vote x y;
     RETURN (vote,w2) }"

sepref_register "wbatch_pair TYPE('l::len2)"

sepref_def wbatch_pair_impl is "uncurry16 (PR_CONST (wbatch_pair TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a vote_assn \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_pair_def
  by sepref_solver

definition Kbatch_pair :: "(char list,nat) acost" where "Kbatch_pair = Kbatch_probe + Kvote"
lemma wfR2_Kbatch_pair: "wfR2 Kbatch_pair"
  unfolding Kbatch_pair_def by (simp add: wfR2_Kbatch_probe wfR2_Kvote)

definition pair_rel where
  "pair_rel K x y \<longleftrightarrow> vote_abs (fst x) = fst y \<and> wsr K (snd x) (snd y)"


lemma vote_step:
  assumes a: "batch_rank_abs x = u" and b: "batch_rank_abs y = v"
  shows "simr (\<lambda>z r. vote_abs z = r) Kbatch_pair (step 9 (batch_vote u v)) (wbatch_vote x y)"
  unfolding a[symmetric] b[symmetric]
  by (rule simr_mono[where K=Kvote]) (simp only: simr_def tick_simps wbatch_vote_spec,
      unfold Kbatch_pair_def, rule acost_le_add_left)

context batch_pair
begin

abbreviation "wpaired_trial TY b ws \<equiv>
  wbatch_pair TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt (D,M,L,G,n,4*G*n) src_id b ua ws"

lemma second_simr:
  assumes state: "pair_ok ws" "wsr K.K wsm ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "B.scan_fits (stamp ws) b X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (batch_probe_rel K.K) Kbatch_pair (B.probe b ws) (B.wprobe TYPE('l) b wsm)"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  obtain qm where em: "wsm = (lab,seen,qm,t)" and bq: "brel (Suc K.K) qm (snd q)"
    using state(2) by (cases wsm) (auto simp: ws wsr_def)
  have W: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "K.rq_inv q" "K.recs (fst (snd q)) = {#}" "fst q = 0" using state(1) by (simp_all add: pair_ok_def ws)
  show ?thesis unfolding ws em
    by (rule simr_mono[OF B.wprobe_simr[OF W bq len c[unfolded ws snd_conv] fit]])
      (unfold Kbatch_pair_def, rule acost_le_add_nat)
qed

lemma first_simr:
  assumes state: "pair_ok ws" "wsr K.K wsm ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "A.scan_fits (stamp ws) b X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (batch_probe_rel K.K) Kbatch_pair (A.probe b ws) (A.wprobe TYPE('l) b wsm)"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  obtain qm where em: "wsm = (lab,seen,qm,t)" and bq: "brel (Suc K.K) qm (snd q)"
    using state(2) by (cases wsm) (auto simp: ws wsr_def)
  have W: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "K.rq_inv q" "K.recs (fst (snd q)) = {#}" "fst q = 0" using state(1) by (simp_all add: pair_ok_def ws)
  show ?thesis unfolding ws em
    by (rule simr_mono[OF A.wprobe_simr[OF W bq len c[unfolded ws snd_conv] fit]])
      (unfold Kbatch_pair_def, rule acost_le_add_nat)
qed

end

context batch_pair
begin

lemma pair_simr:
  assumes state: "pair_ok ws" "wsr K.K wsm ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "A.scan_fits (stamp ws) b X" "B.scan_fits (Suc (stamp ws)) b X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (pair_rel K.K) Kbatch_pair (trial b ws) (wpaired_trial TYPE('l) b wsm)"
proof -
  let ?x = "tval (A.probe b ws)"
  let ?u = "snd (snd ?x)"
  note a = first_probe[OF state(1), where b=b]
  have fits: "B.scan_fits (stamp ?u) b X" unfolding a(3) by (rule c(2))
  note f = first_simr[OF state len c(1) fit]
  have d: "simr (batch_probe_rel K.K) Kbatch_pair (B.probe b ?u) (B.wprobe TYPE('l) b u)"
    if "wsr K.K u ?u" for u by (rule second_simr[OF a(2) that len fits fit])
  show ?thesis unfolding rpair_def wbatch_pair_def case_prod_unfold wforget_ret nres_bind_left_identity
    apply (rule simr_bind[OF f])
    apply (erule batch_probe_rel_def[THEN iffD1, THEN conjE])
    apply (elim conjE)
    apply (rule simr_bind[OF d], assumption)
    apply (erule batch_probe_rel_def[THEN iffD1, THEN conjE])
    apply (elim conjE)
    apply (rule simr_bind[OF vote_step], assumption, assumption)
    apply (rule simr_ret)
    by (simp only: pair_rel_def tick_simps fst_conv snd_conv; blast)
qed

theorem pair_bound:
  assumes state: "pair_ok ws" "wsr K.K wsm ws" and init: "sum ((!) mass) seeds \<le> b"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "A.scan_fits (stamp ws) b X" "B.scan_fits (Suc (stamp ws)) b X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "wpaired_trial TYPE('l) b wsm \<le>
    SPECT (emb (\<lambda>x. vote_abs (fst x) = (if charge \<le> b then Some win else None) \<and>
      wsr K.K (snd x) (snd (tval (trial b ws)))) (lift_acost ((pair_price * (2*b)) *m Kbatch_pair)))"
proof -
  note P = pair_spec[OF state(1) init]
  note S = pair_simr[OF state len c fit]
  show ?thesis by (rule spec_weaken[OF S[unfolded simr_def pair_rel_def P(1)] costmult_mono_left[OF P(4)]])
qed

lemmas wbatch_pair_llvm =
  llvm_costed_refinement[OF wbatch_pair_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] pair_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_pair.wbatch_pair_llvm wbatch_vote_llvm wfR2_Kbatch_pair})
  then () else error "Unexpected oracle in the LLVM trial"
\<close>
end
