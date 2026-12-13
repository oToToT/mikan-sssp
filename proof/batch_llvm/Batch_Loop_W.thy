section \<open>Doubling the search budget in LLVM\<close>
theory Batch_Loop_W
  imports Batch_Pair_W "Mikan_Batch_RAM.Batch_Loop"
begin

type_synonym wbatch_state = "wvote \<times> nat \<times> nat \<times> wws"
abbreviation "wbatch_state_assn TY \<equiv> vote_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a wws_assn TY"

definition wbudget :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wbudget TY b T = doN {
    ASSERT (b + b < max_snat LENGTH('l));
    z \<leftarrow> SPECc2 ''add'' (+) b b;
    le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) z T;
    MIf le (RETURN z) (RETURN T) }"

definition wretry :: "wbatch_state \<Rightarrow> (bool,ecost) nrest" where
  "wretry x = (case x of ((again,h,o'),b,j,ws) \<Rightarrow> RETURN again)"

definition wbatch_round :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wbatch_state \<Rightarrow> (wbatch_state,ecost) nrest" where
  "wbatch_round TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua x = (case x of (a,b,j,ws) \<Rightarrow> doN {
    (v,w') \<leftarrow> wbatch_pair TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id b ua ws;
    nb \<leftarrow> wbudget TY b T;
    RETURN (v,nb,b,w') })"

definition wbatch_loop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wbatch_state \<Rightarrow> (wbatch_state,ecost) nrest" where
  "wbatch_loop TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua x =
    monadic_WHILEIT (\<lambda>_. True) wretry (wbatch_round TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua) x"

sepref_register "wbudget TYPE('l::len2)" wretry "wbatch_round TYPE('l::len2)" "wbatch_loop TYPE('l::len2)"

sepref_def wbudget_impl is "uncurry (PR_CONST (wbudget TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wbudget_def by sepref

sepref_def wretry_impl is "wretry" :: "(wbatch_state_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wretry_def by sepref

sepref_def wbatch_round_impl is "uncurry16 (PR_CONST (wbatch_round TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wbatch_state_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbatch_state_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_round_def
  by sepref_solver

sepref_def wbatch_loop_impl is "uncurry16 (PR_CONST (wbatch_loop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wbatch_state_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbatch_state_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_loop_def
  by sepref_solver


definition Kbatch_loop :: "(char list,nat) acost" where
  "Kbatch_loop = Kbatch_pair + cost ''add'' 1 + cost ''icmp_sle'' 1 + (cost ''if'' 1 + cost ''call'' 1)"

lemma wfR2_Kbatch_loop: "wfR2 Kbatch_loop" unfolding Kbatch_loop_def by (simp add: wfR2_Kbatch_pair)

lemma loop_parts:
  "Kbatch_pair \<le> Kbatch_loop" "cost ''add'' 1 \<le> Kbatch_loop" "cost ''icmp_sle'' 1 \<le> Kbatch_loop"
  "cost ''if'' 1 \<le> Kbatch_loop" "cost ''if'' 1 + cost ''call'' 1 \<le> Kbatch_loop"
  unfolding Kbatch_loop_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wbudget_simr:
  assumes fit: "b+b < max_snat LENGTH('l::len2)"
  shows "simr (=) Kbatch_loop (step 3 (min (b+b) T)) (wbudget TYPE('l) b T)"
proof -
  have n: "(3::nat) = 1+(1+(0+1))" by simp
  show ?thesis unfolding simr_def wbudget_def tick_simps
    apply (subst n)
    apply (rule spec_assertK[OF fit])
    apply (rule spec_bindK[OF specc2_K[OF loop_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF loop_parts(3)]], hypsubst)
    by (rule mif_K[OF _ _ loop_parts(4)]) (rule spec_retK; simp add: min_def)+
qed

context batch_pair
begin

abbreviation "wround TY x \<equiv>
  wbatch_round TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt (D,M,L,G,n,4*G*n) src_id pool_mass ua x"
abbreviation "wstart wsm \<equiv> ((True,False,False),start_mass,0::nat,wsm) :: wbatch_state"
abbreviation "wloop TY wsm \<equiv>
  wbatch_loop TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt (D,M,L,G,n,4*G*n) src_id pool_mass ua (wstart wsm)"

definition loop_rel :: "nat \<Rightarrow> wbatch_state \<Rightarrow> batch_state \<Rightarrow> bool" where
  "loop_rel t x s \<longleftrightarrow> loop_inv t s \<and> vote_abs (fst x) = fst s \<and> fst (snd x) = fst (snd s) \<and>
     fst (snd (snd x)) = fst (snd (snd s)) \<and> wsr K.K (snd (snd (snd x))) (scratch s)"

lemma retry_sim:
  assumes rel: "loop_rel t x s"
  shows "wretry x \<le> SPECT [live s \<mapsto> lift_acost 0]"
proof -
  have v: "fst s = vote_abs (fst x)" using rel unfolding loop_rel_def by auto
  have eq: "fst (fst x) = live s" unfolding v vote_abs_def case_prod_unfold by (cases "fst (fst x)") simp_all
  show ?thesis unfolding wretry_def case_prod_unfold eq
    by (rule gwp_specifies_I) (refine_vcg \<open>-\<close>; simp add: lift_acost_zero)
qed

end

context batch_pair
begin

lemma round_simr:
  assumes rel: "loop_rel t x s" and go: "live s"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "loop_fits t X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (loop_rel t) Kbatch_loop (advance s) (wround TYPE('l) x)"
proof -
  have a: "loop_inv t s" "wsr K.K (snd (snd (snd x))) (scratch s)" "fst (snd x) = fst (snd s)"
    using rel unfolding loop_rel_def by blast+
  note h = live_limits[OF a(1) go]
  note fits = round_fits[OF c h(2,4)]
  note trial = simr_mono[OF pair_simr[OF h(1) a(2) len fits(1,2) fit] loop_parts(1)]
  have lim: "fst (snd s) + fst (snd s) < max_snat LENGTH('l)"
    using fits(3) cube_fit(3)[OF fit(1)] by arith
  have inv2: "loop_inv t (tval (advance s))" by (rule advance_progress(1)[OF a(1) go])
  show ?thesis unfolding probe_round_def wbatch_round_def case_prod_unfold a(3)
    apply (rule simr_bind[OF trial])
    apply (rule simr_bind[OF wbudget_simr[OF lim]])
    apply (rule simr_ret)
    using inv2[unfolded probe_round_def tick_simps]
    unfolding loop_rel_def pair_rel_def tick_simps fst_conv snd_conv
    by blast
qed

theorem loop_simr:
  assumes state: "pair_ok ws" "wsr K.K wsm ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "loop_fits (stamp ws) X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "simr (loop_rel (stamp ws)) Kbatch_loop (counted_loop ws) (wloop TYPE('l) wsm)"
proof -
  have start: "loop_rel (stamp ws) (wstart wsm) (initial_state ws)"
    unfolding loop_rel_def vote_abs_def fst_conv snd_conv prod.case
    by (simp only: loop_start[OF state(1)] state(2) if_True simp_thms)
  show ?thesis unfolding wbatch_loop_def
    apply (rule twhile_simrel[where Rel="loop_rel (stamp ws)" and Cc=0, OF loop_run[OF state(1)] start])
    subgoal by (rule retry_sim, assumption)
    subgoal by (rule round_simr[OF _ _ len c fit], assumption+)
    using loop_parts(5) by (simp add: costmult_one)
qed

end

context batch_pair
begin

theorem loop_bound_llvm:
  assumes state: "pair_ok ws" "wsr K.K wsm ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and c: "loop_fits (stamp ws) X"
    and fit: "(X+8)*(X+8)*(X+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "wloop TYPE('l) wsm \<le> SPECT (emb (\<lambda>x. vote_abs (fst x) = Some win \<and>
    charge \<le> fst (snd (snd x)) \<and> fst (snd (snd x)) \<le> pool_mass \<and>
    fst (snd (snd x)) \<le> 2*charge \<and> wsr K.K (snd (snd (snd x))) (scratch (tval (counted_loop ws))))
    (lift_acost (loop_bound *m Kbatch_loop)))"
proof -
  note h = loop_spec[OF state(1)]
  note r = loop_simr[OF state len c fit]
  show ?thesis
    apply (rule spec_postK[OF spec_weaken[OF r[unfolded simr_def] costmult_mono_left[OF h(7)]]])
    unfolding loop_rel_def
    using h(1-4) by (elim conjE; simp only: simp_thms)
qed

lemmas wbatch_loop_llvm =
  llvm_costed_refinement[OF wbatch_loop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] loop_bound_llvm]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_pair.wbatch_loop_llvm wfR2_Kbatch_loop})
  then () else error "Unexpected oracle in the LLVM budget loop"
\<close>
end
