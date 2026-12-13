section \<open>Retaining both lists and installing the seed rows\<close>
theory Veb_Recover_W
  imports Veb_Double_W
begin

text \<open>Failed trials need no saved records. After the loop, repeat the
  final trial to recover both lists. If both directions are heavy, use
  the entire current volume so all prefixes through twice the radius
  are available. This last case is charged to the remaining volume.\<close>

definition wvrecover :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> vworkspace \<Rightarrow> (wvote \<times> wseed_record \<times> wseed_record \<times> vworkspace,ecost) nrest" where
  "wvrecover TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T a ua ws = doN {
     ((f,h,o'),b,j,w1) \<leftarrow> wvloop TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua ((True,False,False),a,0,ws);
     u \<leftarrow> MIf h (RETURN T) (RETURN j);
     vkept \<leftarrow> wvreplay TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id u ua w1;
     RETURN ((f,h,o'),vkept) }"

sepref_register "wvrecover TYPE('l::len2)"

sepref_def wvrecover_impl is "uncurry17 (PR_CONST (wvrecover TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a vote_assn \<times>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a vworkspace_assn TYPE('l)"
  unfolding PR_CONST_def wvrecover_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

type_synonym vresult = "wvote \<times> wseed_record \<times> wseed_record \<times> vworkspace"

lemma recover_price:
  fixes p q pay :: nat
  assumes q: "q \<le> pay"
  shows "(p+7)*(8*q)+2 + (1+(p*(2*pay)+0)) \<le> (p+7)*(10*pay)+3"
proof -
  have "8*q \<le> 8*pay" by (rule mult_le_mono2[OF q])
  then have "(p+7)*(8*q) \<le> (p+7)*(8*pay)" by (rule mult_le_mono2)
  then show ?thesis by (simp only: distrib_right mult.left_commute[of p 8]
      mult.left_commute[of p 2] mult.left_commute[of p 10]; arith)
qed

lemma voted_heavy:
  assumes "vote_abs v = Some q"
  shows "fst (snd v) \<longleftrightarrow> q = None"
  using assms by (cases v) (auto simp: vote_abs_def split: if_splits)

context vseed_rows
begin

abbreviation "payment \<equiv> if win = None then pool_mass else charge"
abbreviation "recover_cost \<equiv> (round_price+7)*(10*payment)+3"
abbreviation "vkept (s::vresult) out \<equiv> if out then fst (snd s) else fst (snd (snd s))"
abbreviation "recovered_ws (s::vresult) \<equiv> snd (snd (snd s))"
abbreviation "vrecover TY ws \<equiv> wvrecover TY (vq_sentinel N) (bits N)
    (aug_offsets True) (aug_dest True) (aug_indices True)
    (aug_offsets False) (aug_dest False) (aug_indices False)
    (cst@[0]) aug_mass read_weights btab vparams N pool_mass start_mass ua ws"

definition allowed :: "nat \<Rightarrow> bool" where
  "allowed h \<longleftrightarrow> charge \<le> h \<and> h \<le> pool_mass \<and> h \<le> 2*payment \<and> (win = None \<longrightarrow> h = pool_mass)"

definition recovered :: "nat \<Rightarrow> nat \<Rightarrow> vresult \<Rightarrow> bool" where
  "recovered m stamp s \<longleftrightarrow> vote_abs (fst s) = Some win \<and>
    (\<exists>h. allowed h \<and> (\<forall>out. record_ok out h (vkept s out))) \<and>
    (\<exists>u\<le> stamp. vstate m u (recovered_ws s))"

lemma payment_ge: "charge \<le> payment" by (simp only: mass_interval(3) order_refl simp_thms split: if_splits)

lemma replay_budget:
  assumes c: "complete m stamp s"
  shows "MIf (fst (snd (fst s))) (RETURN pool_mass) (RETURN (budget s)) \<le> trial_spec allowed 1"
proof -
  have eq: "fst (snd (fst s)) \<longleftrightarrow> win = None" by (rule voted_heavy[OF c[unfolded complete_def, THEN conjunct1]])
  have small: "charge \<le> budget s" "budget s \<le> pool_mass" "budget s \<le> 2*charge"
    using c unfolding complete_def by blast+
  have one: "(1::nat)=0+1" by simp
  show ?thesis
    apply (subst one)
    apply (rule vsif)
     subgoal premises both
       by (rule spec_retK, unfold allowed_def if_P[OF eq[THEN iffD1, OF both]],
           intro conjI impI refl order_refl mass_interval(3)) arith
    subgoal premises light
    proof -
      have ne: "win \<noteq> None" using light eq by blast
      show ?thesis by (rule spec_retK, unfold allowed_def if_not_P[OF ne], intro conjI small) (use ne in blast)
    qed
    done
qed

lemma replay_pass:
  assumes c: "complete m stamp s" and h: "allowed h" and C: "vseed_const B m"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "stamp+2 < max_snat LENGTH('l)"
  shows "vpaired TYPE('l) h (scratch s) \<le>
    trial_spec (\<lambda>z. recovered m (stamp+2) (fst s,z)) (round_price*(2*payment))"
proof -
  obtain u where st: "u \<le> stamp" "vstate m u (scratch s)" using c unfolding complete_def by blast
  have vote: "vote_abs (fst s) = Some win" using c unfolding complete_def by blast
  have budget: "start_mass \<le> h" "h \<le> pool_mass" "h \<le> 2*payment"
    using h mass_interval(2) unfolding allowed_def by (meson order_trans)+
  have f: "u+2 < max_snat LENGTH('l)" using fit(2) st(1) by arith
  note call = spec_weaken[OF wvreplay_spec[OF st(2) C budget(1,2) fit(1) f] costmult_mono_right[OF Kvtrial_parts(1)]]
  have price: "(481+658)*(8*h) \<le> round_price*(2*payment)"
    by (subst mult.assoc[symmetric], rule mult_le_mono2[OF budget(3)])
  show ?thesis
  proof (rule spec_postK[OF spec_moreK[OF call price]])
    fix z
    assume p: "record_ok True h (fst z) \<and> record_ok False h (fst (snd z)) \<and>
      vstate m (Suc (Suc u)) (snd (snd z))"
    have live: "record_ok out h (vkept (fst s,z) out)" for out
    proof (cases out rule: bool.exhaust)
      case True show ?thesis unfolding True if_True snd_conv by (rule p[THEN conjunct1])
    next
      case False show ?thesis unfolding False if_False snd_conv by (rule p[THEN conjunct2, THEN conjunct1])
    qed
    show "recovered m (stamp+2) (fst s,z)" unfolding recovered_def fst_conv snd_conv
      apply (rule conjI[OF vote], rule conjI)
       apply (rule exI[of _ h], rule conjI[OF h], rule allI, rule live[unfolded snd_conv])
      apply (rule exI[of _ "Suc (Suc u)"], rule conjI)
       apply (use st(1) in arith)
      using p by blast
  qed
qed

theorem wvrecover_spec:
  assumes state: "vstate m t ws" and C: "vseed_const B m"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "t+8*charge+2 < max_snat LENGTH('l)"
  shows "vrecover TYPE('l) ws \<le> trial_spec (recovered m (t+8*charge+2)) recover_cost"
proof -
  have space: "t+8*charge < max_snat LENGTH('l)" using fit(2) by arith
  note loop = wvloop_spec[OF state C fit(1) space]
  show ?thesis unfolding wvrecover_def case_prod_unfold
    apply (rule spec_moreK[OF _ recover_price[OF payment_ge]])
    apply (rule spec_bindK[OF loop])
    apply (rule spec_bindK, rule replay_budget, assumption)
    apply (rule spec_bindK, rule replay_pass[OF _ _ C fit], assumption+)
    apply (rule spec_retK)
    by simp
qed

lemmas wvrecover_llvm =
  llvm_costed_refinement[OF wvrecover_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvrecover_spec]

end

definition wvseeds :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wseed_rows \<Rightarrow> vworkspace
    \<Rightarrow> (vresult \<times> wseed_rows,ecost) nrest" where
  "wvseeds TY z w eid1 eid2 cst read_mass bt params N T a ua vs j rows ws = doN {
    (s1,t1,s2,t2,weights) \<leftarrow> wseed_rows TY vs j N rows;
    u \<leftarrow> wvrecover TY z w s1 t1 eid1 s2 t2 eid2 cst weights read_mass bt params N T a ua ws;
    RETURN (u,(s1,t1,s2,t2,weights)) }"

sepref_register "wvseeds TYPE('l::len2)"

sepref_def wvseeds_impl is "uncurry15 (PR_CONST (wvseeds TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a (vote_assn \<times>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a wseed_record_assn TYPE('l)
       \<times>\<^sub>a vworkspace_assn TYPE('l)) \<times>\<^sub>a wseed_rows_assn TYPE('l)"
  unfolding PR_CONST_def wvseeds_def by sepref_solver

definition Kvseeds :: "(char list,nat) acost" where
  "Kvseeds = Kseed_install + Kvtrial"

lemma wfR2_Kvseeds: "wfR2 Kvseeds"
  unfolding Kvseeds_def by (rule wfR2_add[OF wfR2_Kseed_install wfR2_Kvtrial])

lemma Kvseeds_parts: "Kseed_install \<le> Kvseeds" "Kvtrial \<le> Kvseeds"
  unfolding Kvseeds_def by (rule acost_le_add_nat, rule acost_le_add_left)

context vseed_rows
begin

abbreviation "visible s out \<equiv> live_records ua (map hrec (snd (vkept s out)))"
abbreviation "full \<equiv> nested_search E c D G.vol M Gr.L Gr.Go Gr.Gi Gr.J2 seed_ids U"
abbreviation "vside out \<equiv> seeded_balls.nested_direction E c U seed_ids out D G.vol M Gr.L Gr.Go Gr.Gi Gr.J2"

lemma direction_eq:
  "seeded_balls.nested_direction E c U seed_ids out D (sum ((!) aug_mass)) =
   seeded_balls.nested_direction E c U seed_ids out D G.vol"
proof -
  have sz: "sum ((!) aug_mass) \<circ> S.A.ball out \<circ> f = G.vol \<circ> S.A.ball out \<circ> f" for f :: "nat \<Rightarrow> nat"
    by (rule ext) (simp only: comp_def original_volume[OF S.A.ball_sub])
  show ?thesis by (intro ext) (simp only: S.A.nested_direction_def Let_def sz)
qed

lemma selected_side:
  "case win of None \<Rightarrow> full = None
    | Some out \<Rightarrow> (\<exists>z. full = Some z \<and> vside out = Some (z,charge))"
proof -
  let ?f = "\<lambda>i. S.A.as_cut True (S.radius i) (S.radius (Suc i))"
  let ?g = "\<lambda>i. S.A.as_cut False (S.radius i) (S.radius (Suc i))"
  note p = selected_first[where f="?f" and g="?g",
      OF S.direction[where out=True, unfolded direction_eq] S.direction[where out=False, unfolded direction_eq]]
  show ?thesis unfolding nested_search_def using p by (cases win; simp only: option.case; auto split: if_splits)
qed

lemma search_payment:
  assumes hit: "full = Some z"
  shows "payment \<le> 2 * G.vol (U - after_wide_cut U (Some z))"
proof -
  obtain out where w: "win = Some out" and s: "vside out = Some (z,charge)" using selected_side hit by (cases win) auto
  have v: "G.vol = sum ((!) mass)" by (rule ext, rule G.vol_def)
  have "wide_receipt E c U seed_ids G.vol M D Gr.Go Gr.J2 Gr.L z charge"
    by (rule conjunct1[OF seeded_balls.nested_direction_receipt[
         OF G.finite_sub[OF subV] v seeds _ _ positive _ Gr.nested_widths(2) survive order_refl s]]) simp_all
  then show ?thesis unfolding w wide_receipt_def Let_def by (simp only: option.distinct if_False; blast)
qed

lemma light_record:
  assumes p: "recovered m stamp s" and chosen: "win = Some out"
  shows "batch_rank_abs (fst (vkept s out)) = Some (S.choice out,charge)" "light_block (S.choice out)"
proof -
  obtain h where le: "charge \<le> h" and rec: "record_ok out h (vkept s out)"
    using p unfolding recovered_def allowed_def by blast
  have q: "S.end_mass out = charge" and l: "light_block (S.choice out)"
    using light_selected[OF chosen] by (cases out; simp_all only: if_True if_False)+
  show "batch_rank_abs (fst (vkept s out)) = Some (S.choice out,charge)"
    unfolding rec[THEN conjunct1] q if_P[OF le] by (rule refl)
  show "light_block (S.choice out)" by (rule l)
qed

lemma light_visible:
  assumes p: "recovered m stamp s" and chosen: "win = Some out"
    and light: "S.choice out = Light_Cut l i" and r: "a \<le> S.radius (i+Gr.Go)"
  shows "prefix_ball (visible s out) a = S.A.ball out a"
proof -
  obtain h where rec: "record_ok out h (vkept s out)" using p unfolding recovered_def by blast
  note hit = trans[OF rec[THEN conjunct1, symmetric] light_record(1)[OF p chosen, unfolded light]]
  show ?thesis by (rule S.retained_light[OF rec[THEN conjunct2] hit r])
qed

lemma heavy_visible:
  assumes p: "recovered m stamp s" and heavy: "win = None" and r: "a \<le> 2*D"
  shows "prefix_ball (visible s out) a = S.A.ball out a"
proof -
  obtain h where eq: "h = pool_mass" and rec: "record_ok out h (vkept s out)"
    using p heavy unfolding recovered_def allowed_def by blast
  show ?thesis by (rule S.retained_full[OF rec[THEN conjunct2] _ r])
    (simp only: eq original_volume[OF subset_refl] order_refl)
qed

lemma seed_length: "j \<le> payment"
proof -
  have len: "j = card seed_ids" using distinct_card[OF unique] lengths by simp
  have "j = (\<Sum>v\<in>seed_ids. 1::nat)" using len by simp
  also have "\<dots> \<le> start_mass" unfolding G.vol_def
    by (rule sum_mono) (rule mass_pos, rule ub, use seeds in blast)
  also have "\<dots> \<le> charge" by (rule mass_interval(2))
  also have "\<dots> \<le> payment" by (rule payment_ge)
  finally show ?thesis .
qed

abbreviation "vseeds_cost \<equiv> 2*payment+14 + (recover_cost+0)"

theorem wvseeds_spec:
  assumes state: "vstate m t ws" and C: "vseed_const B m"
    and old: "length a = N" "h \<le> N" "\<And>v. v \<in> set a \<Longrightarrow> v<N"
    and patch: "j \<le> length vs" "seed_patch vs j a = extra"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "t+8*charge+2 < max_snat LENGTH('l)"
  shows "wvseeds TYPE('l) (vq_sentinel N) (bits N) (aug_indices True) (aug_indices False) (cst@[0]) read_weights btab
    vparams N pool_mass start_mass ua vs j (installed_rows a h) ws \<le>
    SPECT (emb (\<lambda>x. recovered m (t+8*charge+2) (fst x) \<and> snd x = installed_rows extra j)
      (lift_acost (vseeds_cost *m Kvseeds)))"
proof -
  have bc: "bconst B" using C unfolding vseed_const_def by blast
  have n: "N \<le> B" "\<And>out. length (to out) \<le> B" using bc unfolding bconst_def by blast+
  have rows_fit: "length (to out) + N < max_snat LENGTH('l)" for out
    using cube_fit(3)[OF fit(1)] n(1) n(2)[of out] by arith
  have size_fit: "N+1 < max_snat LENGTH('l)" using cube_fit(3)[OF fit(1)] n(1) by arith
  note install = change_sources[OF lengths(1) old patch(1) lengths(3) rows_fit size_fit, unfolded patch(2)]
  have rows: "wseed_rows TYPE('l) vs j N (installed_rows a h) \<le>
    SPECT (emb (\<lambda>x. x = installed_rows extra j) (lift_acost ((2*payment+14) *m Kvseeds)))"
    by (rule spec_moreK[OF spec_weaken[OF install costmult_mono_right[OF Kvseeds_parts(1)]]])
      (assumption, rule add_le_mono1[OF mult_le_mono2[OF seed_length]])
  note run = spec_weaken[OF wvrecover_spec[OF state C fit] costmult_mono_right[OF Kvseeds_parts(2)]]
  show ?thesis unfolding wvseeds_def case_prod_unfold
    apply (rule spec_bindK[OF rows], hypsubst)
    apply (simp only: fst_conv snd_conv)
    apply (rule spec_bindK[OF run])
    by (rule spec_retK) (simp only: fst_conv snd_conv simp_thms)
qed

lemmas wvseeds_llvm =
  llvm_costed_refinement[OF wvseeds_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvseeds_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vseed_rows.wvrecover_llvm vseed_rows.wvseeds_llvm wfR2_Kvseeds})
  then () else error "Unexpected oracle in the complete search from surviving seeds"
\<close>

end
