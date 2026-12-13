section \<open>The decision and both retained traces in LLVM\<close>
theory Batch_Replay_W
  imports Batch_Instance_W "Mikan_Batch_RAM.Batch_Replay"
begin

type_synonym wseed_record = "wbatch_answer \<times> (nat \<times> nat) list"
abbreviation "wseed_record_assn TY \<equiv> wbatch_answer_assn TY \<times>\<^sub>a bkt_assn TY"

definition wbatch_replay :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wws \<Rightarrow> (wseed_record \<times> wseed_record \<times> wws,ecost) nrest" where
  "wbatch_replay TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id b ua ws = doN {
     (x,xs,w1) \<leftarrow> wbatch_probe TY r ltb st1 to1 eid1 cst mass reader_mass bt params src_id b ua ws;
     (y,ys,w2) \<leftarrow> wbatch_probe TY r ltb st2 to2 eid2 cst mass reader_mass bt params src_id b ua w1;
     RETURN ((x,xs),(y,ys),w2) }"

definition wbatch_recover :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wws \<Rightarrow> (wvote \<times> wseed_record \<times> wseed_record \<times> wws,ecost) nrest" where
  "wbatch_recover TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T a ua ws = doN {
     ((f,h,o'),b,j,w1) \<leftarrow> wbatch_loop TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua ((True,False,False),a,0,ws);
     u \<leftarrow> MIf h (RETURN T) (RETURN j);
     z \<leftarrow> wbatch_replay TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id u ua w1;
     RETURN ((f,h,o'),z) }"

sepref_register "wbatch_replay TYPE('l::len2)" "wbatch_recover TYPE('l::len2)"

sepref_def wbatch_replay_impl is "uncurry16 (PR_CONST (wbatch_replay TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_replay_def
  by sepref_solver

sepref_def wbatch_recover_impl is "uncurry17 (PR_CONST (wbatch_recover TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a vote_assn \<times>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_recover_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver


definition seed_record_rel where
  "seed_record_rel x y \<longleftrightarrow> batch_rank_abs (fst x) = fst y \<and> snd y = map hrec (snd x)"

definition replay_rel where
  "replay_rel K x y \<longleftrightarrow> seed_record_rel (fst x) (fst y) \<and>
   seed_record_rel (fst (snd x)) (fst (snd y)) \<and> wsr K (snd (snd x)) (snd (snd y))"

definition recover_rel where
  "recover_rel K x y \<longleftrightarrow> vote_abs (fst x) = fst y \<and> replay_rel K (snd x) (snd y)"

context batch_pair
begin

abbreviation "wreplay TY b ws \<equiv>
  wbatch_replay TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt (D,M,L,G,n,4*G*n) src_id b ua ws"
abbreviation "wrecover TY ws \<equiv>
  wbatch_recover TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt (D,M,L,G,n,4*G*n) src_id pool_mass start_mass ua ws"

lemma replay_simr:
  assumes state: "pair_ok ws" "wsr K.K wsm ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "A.scan_fits (stamp ws) b X" "B.scan_fits (Suc (stamp ws)) b X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (replay_rel K.K) Kbatch_loop (replay b ws) (wreplay TYPE('l) b wsm)"
proof -
  let ?u = "snd (snd (tval (A.probe b ws)))"
  note a = first_probe[OF state(1), where b=b]
  have fits: "B.scan_fits (stamp ?u) b X" unfolding a(3) by (rule c(2))
  note f = first_simr[OF state len c(1) fit]
  have d: "simr (batch_probe_rel K.K) Kbatch_pair (B.probe b ?u) (B.wprobe TYPE('l) b u)"
    if "wsr K.K u ?u" for u by (rule second_simr[OF a(2) that len fits fit])
  show ?thesis unfolding rreplay_def wbatch_replay_def case_prod_unfold
    apply (rule simr_mono[OF _ loop_parts(1)])
    apply (rule simr_bind[OF f])
    apply (erule batch_probe_rel_def[THEN iffD1, THEN conjE])
    apply (elim conjE)
    apply (rule simr_bind[OF d], assumption)
    apply (rule simr_ret)
    unfolding batch_probe_rel_def replay_rel_def seed_record_rel_def fst_conv snd_conv
    by blast
qed

lemma replay_choose:
  fixes T h i :: nat
  assumes yes: "vote_abs v = Some chosen" and j: "i = h"
  shows "simr (=) Kbatch_loop (step 1 (if Some chosen = Some None then T else h))
    (MIf (fst (snd v)) (RETURN T) (RETURN i))"
proof -
  have eq: "(chosen = None) = fst (snd v)" using yes
    unfolding vote_abs_def case_prod_unfold by (auto split: if_splits)
  have one: "(1::nat) = 0+1" by simp
  show ?thesis unfolding simr_def tick_simps option.inject eq j
    apply (subst one)
    by (rule mif_K[OF _ _ loop_parts(4)]) (rule spec_retK; simp)+
qed

end

context batch_pair
begin

lemma recover_simr:
  assumes state: "pair_ok ws" "wsr K.K wsm ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "loop_fits (stamp ws) X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (recover_rel K.K) Kbatch_loop (recover ws) (wrecover TYPE('l) wsm)"
proof -
  note H = loop_spec[OF state(1)]
  note L = loop_simr[OF state len c fit]
  note F = round_fits[OF c H(6) retry_limits(3)[OF state(1)]]
  have body: "simr (replay_rel K.K) Kbatch_loop (saved ws) (wreplay TYPE('l) (retry_mass ws) u)"
    if "wsr K.K u (scratch (last_state ws))" for u
    by (rule replay_simr[OF H(5) that len F(1,2) fit])
  show ?thesis unfolding rrecover_def wbatch_recover_def case_prod_unfold prod.collapse
    apply (rule simr_bind[OF L])
    subgoal for x
      apply (erule loop_rel_def[THEN iffD1, THEN conjE])
      apply (elim conjE)
      unfolding H(1)
      apply (rule simr_bind[OF replay_choose], assumption+)
      apply (simp only: tick_simps option.inject)
      apply (rule simr_bind[OF body], assumption)
      apply (rule simr_ret)
      unfolding recover_rel_def fst_conv snd_conv by blast
    done
qed

end

context batch_instance
begin

theorem recovery_time:
  assumes C: "bconst B" and t: "ep ws \<le> B" and state: "P.pair_ok ws" "wsr RK.K wsm ws"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "P.wrecover TYPE('l) wsm \<le>
    SPECT (emb (\<lambda>x. vote_abs (fst x) = Some P.win \<and> replay_rel RK.K (snd x) (tval (P.saved ws)))
      (lift_acost ((P.loop_price * (12 * search_payment) + 2) *m Kbatch_loop)))"
proof -
  have f: "(2*B+2+8)*(2*B+2+8)*(2*B+2+8) < max_snat LENGTH('l)" using fit(1) by (simp add: add_ac)
  note r = P.recover_simr[OF state fit_arrays augmented_fits[OF C t] f fit(2)]
  show ?thesis by (rule spec_weaken[OF r[unfolded simr_def recover_rel_def P.recover_spec(1)[OF state(1)]
      fst_conv snd_conv] costmult_mono_left[OF recovery_paid[OF state(1)]]])
qed

lemmas wrecovery_llvm =
  llvm_costed_refinement[OF wbatch_recover_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] recovery_time]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_instance.wrecovery_llvm})
  then () else error "Unexpected oracle in the replay bound"
\<close>
end
