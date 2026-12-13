section \<open>Installing the surviving seeds in both directions\<close>
theory Batch_Rows_W
  imports Batch_View_W "Mikan_Batch_RAM.Batch_Target"
begin

type_synonym wseed_rows = "nat list \<times> nat list \<times> nat list \<times> nat list \<times> nat list"
abbreviation "wseed_rows_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpnat_assn TY
    \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpnat_assn TY"

definition wseed_rows :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wseed_rows \<Rightarrow> (wseed_rows,ecost) nrest" where
  "wseed_rows TY vs j N rows = (case rows of (st1,to1,st2,to2,mass) \<Rightarrow> doN {
    (s1,t1,one) \<leftarrow> wseed_install TY vs j N st1 to1 mass;
    (s2,t2,two) \<leftarrow> wseed_install TY vs j N st2 to2 one;
    RETURN (s1,t1,s2,t2,two) })"

sepref_register "wseed_rows TYPE('l::len2)"

sepref_def wseed_rows_impl is "uncurry3 (PR_CONST (wseed_rows TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wseed_rows_assn TYPE('l)"
  unfolding PR_CONST_def wseed_rows_def by sepref_solver


context csr_regions
begin

abbreviation "installed_rows a h \<equiv>
  (st True @ [length (to True)+h,length (to True)+N], to True @ a,
   st False @ [length (to False)+h,length (to False)+N], to False @ a, mass @ [Suc h,Suc N])"

theorem change_sources:
  assumes sizes: "length mass = N" "length a = N" "h \<le> N" and spare: "\<And>v. v \<in> set a \<Longrightarrow> v<N"
    and j: "j \<le> length vs" "j \<le> N"
    and fit: "\<And>out. length (to out) + N < max_snat LENGTH('l::len2)" "N+1 < max_snat LENGTH('l)"
  shows "wseed_rows TYPE('l) vs j N (installed_rows a h) \<le>
    SPECT (emb (\<lambda>x. x = installed_rows (seed_patch vs j a) j) (lift_acost ((2*j+14) *m Kseed_install)))"
proof -
  interpret O: seed_rows N "st True" "to True" "eid True" cst mass a h by (rule reserved_rows[OF sizes spare])
  interpret I: seed_rows N "st False" "to False" "eid False" cst mass a h by (rule reserved_rows[OF sizes spare])
  note out = O.wseed_install_result[OF j fit]
  note rev = I.wseed_install_overwrite[where old="Suc j", OF j fit]
  have eq: "2*j+14 = j+7+(j+7+0)" by arith
  show ?thesis unfolding wseed_rows_def prod.case eq
    apply (rule spec_bindK[OF out], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF rev], hypsubst)
    apply (simp only: prod.case)
    by (rule spec_retK, rule refl)
qed

lemmas wseed_rows_llvm =
  llvm_costed_refinement[OF wseed_rows_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] change_sources]

end

context batch_instance
begin

lemma install_paid: "j \<le> search_payment"
proof -
  have len: "j = card seed_ids" using distinct_card[OF unique] lengths by simp
  have "j = (\<Sum>v\<in>seed_ids. 1::nat)" using len by simp
  also have "\<dots> \<le> G.vol seed_ids" unfolding G.vol_def
    by (rule sum_mono) (rule mass_pos, rule ub, use seeds in blast)
  also have "\<dots> = P.start_mass" by (rule budget_inputs(1)[symmetric])
  also have "\<dots> \<le> P.charge" by (rule P.mass_interval(2))
  also have "\<dots> \<le> search_payment" by (rule payment_limit)
  finally show ?thesis .
qed

lemma arrays_fit:
  assumes C: "bconst B" and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
  shows "\<And>out. length (to out) + N < max_snat LENGTH('l)" "N+1 < max_snat LENGTH('l)"
proof -
  have f: "2*B+2+8 < max_snat LENGTH('l)" by (rule cube_fit(1)) (use fit in \<open>simp add: add_ac\<close>)
  have n: "N \<le> B" "\<forall>out. length (to out) \<le> B" using C unfolding bconst_def by blast+
  show "length (to out) + N < max_snat LENGTH('l)" for out using f n(1) spec[OF n(2), of out] by arith
  show "N+1 < max_snat LENGTH('l)" using n(1) f by arith
qed

end

definition wsearch_seeds :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wseed_rows \<Rightarrow> wws
    \<Rightarrow> (wseed_view \<times> wseed_rows \<times> wws,ecost) nrest" where
  "wsearch_seeds TY r lt eid1 eid2 cst read_mass bt params N T a g ua vs j rows ws = doN {
    (s1,t1,s2,t2,weights) \<leftarrow> wseed_rows TY vs j N rows;
    (v,w') \<leftarrow> wbatch_locate TY r lt s1 t1 eid1 s2 t2 eid2 cst weights read_mass bt params N T a g ua ws;
    RETURN (v,(s1,t1,s2,t2,weights),w') }"

sepref_register "wsearch_seeds TYPE('l::len2)"

sepref_def wsearch_seeds_impl is "uncurry16 (PR_CONST (wsearch_seeds TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l) \<times>\<^sub>a wseed_rows_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wsearch_seeds_def by sepref_solver

definition Ksearch_seeds :: "(char list,nat) acost" where
  "Ksearch_seeds = Kseed_install + Kseed_view"

lemma wfR2_Ksearch_seeds: "wfR2 Ksearch_seeds"
  unfolding Ksearch_seeds_def by (simp add: wfR2_Kseed_install wfR2_Kseed_view)

lemma search_parts: "Kseed_install \<le> Ksearch_seeds" "Kseed_view \<le> Ksearch_seeds"
  unfolding Ksearch_seeds_def by (rule acost_le_add_nat, rule acost_le_add_left)

context batch_instance
begin

abbreviation "seed_price \<equiv> (12 * P.loop_price + 218) * search_payment + 38"

theorem search_seeds_time:
  assumes C: "bconst B" and t: "ep ws \<le> B" and state: "P.pair_ok ws" "wsr RK.K wsm ws"
    and old: "length a = N" "h \<le> N" "\<And>v. v \<in> set a \<Longrightarrow> v<N"
    and seeds: "j \<le> length vs" "seed_patch vs j a = extra"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "wsearch_seeds TYPE('l) r ltb (aug_indices True) (aug_indices False) (cst@[0]) read_weights btab
    (D,G.vol X,L,B.bG,rounds_n,4*B.bG*rounds_n) N (G.vol U) (G.vol seed_ids) P.peel_width ua vs j
    (installed_rows a h) wsm \<le> SPECT (emb (\<lambda>x. P.view_ok ws (fst x) \<and>
      fst (snd x) = installed_rows extra j \<and> wsr RK.K (snd (snd x)) (snd (snd (tval (P.saved ws)))))
      (lift_acost (seed_price *m Ksearch_seeds)))"
proof -
  note f = arrays_fit[OF C fit(1)]
  note install = change_sources[OF lengths(1) old seeds(1) lengths(3) f, unfolded seeds(2)]
  have rows_call: "wseed_rows TYPE('l) vs j N (installed_rows a h) \<le>
    SPECT (emb (\<lambda>x. x = installed_rows extra j) (lift_acost ((2*j+14) *m Ksearch_seeds)))"
    by (rule spec_weaken[OF install costmult_mono_right[OF search_parts(1)]])
  note call = locate_time[OF C t state fit, unfolded budget_inputs]
  have lim: "2*j+14+(locate_cost+0) \<le> seed_price"
  proof -
    have eq: "seed_price = 2*search_payment+14+(locate_cost+0)" by algebra
    show ?thesis unfolding eq by (intro add_le_mono mult_le_mono2 install_paid order_refl)
  qed
  show ?thesis unfolding wsearch_seeds_def case_prod_unfold
    apply (rule spec_moreK[OF _ lim])
    apply (rule spec_bindK[OF rows_call])
    apply hypsubst
    apply (simp only: fst_conv snd_conv)
    apply (rule spec_bindK[OF spec_weaken[OF call costmult_mono_right[OF search_parts(2)]]])
    by (rule spec_retK) (simp only: fst_conv snd_conv budget_inputs; blast)
qed

lemmas wsearch_seeds_llvm =
  llvm_costed_refinement[OF wsearch_seeds_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] search_seeds_time]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_instance.wsearch_seeds_llvm wfR2_Ksearch_seeds csr_regions.wseed_rows_llvm})
  then () else error "Unexpected oracle in the search including row updates"
\<close>
end
