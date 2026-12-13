section \<open>One round of signed scaling with its cost and memory ownership\<close>
theory Scale_Step_W
  imports "Mikan_Scaling_Rows.Scaling_Rows"
begin
hide_const (open) Correctness.cost

type_synonym scale_source = "nat \<times> nat \<times> nat \<times> correction_input \<times> int list \<times> nat list \<times> nat list"
type_synonym scale_status = "bool \<times> int list"
abbreviation "scale_source_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a
        correction_input_assn TY \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY"
abbreviation "scale_status_assn TY \<equiv> bool1_assn \<times>\<^sub>a mlab_assn TY"

definition wscale_commit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> scale_status \<Rightarrow> int list \<Rightarrow> (scale_status,ecost) nrest" where
  "wscale_commit TY n out q = (case out of (ok,ys) \<Rightarrow> MIf ok
      (doN { q \<leftarrow> wscale_price TY n ys q; mop_free ys; RETURN (True,q) })
      (doN { mop_free ys; RETURN (False,q) }))"

definition wscale_fill where
  "wscale_fill TY wl ef et q a j cap m =
    wscale_costs TY (wl,ef,et,q) (a,j,cap) m"

sepref_register "wscale_fill TYPE('l::len2)"

sepref_def wscale_fill_impl is "uncurry7 (PR_CONST (wscale_fill TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
    *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_fill_def wscale_costs_def wfor_def wscale_cost_write_def wscale_cost_at_def prod.case
  apply (annot_sint_const "TYPE('l)")
  apply (annot_snat_const "TYPE('l)") by sepref_solver

definition wscale_round :: "'l::len2 itself \<Rightarrow> scale_source \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> scale_status
    \<Rightarrow> (scale_status,ecost) nrest" where
  "wscale_round TY src pars i state =
    (case state of (ok,q) \<Rightarrow> MIf ok
      (case src of (n,m,v,rows,wl,ef,et) \<Rightarrow> case pars of (a,k,cap) \<Rightarrow> doN {
        ASSERT (i\<le>k);
        t \<leftarrow> SPECc2 ''sub'' (-) k i;
        ASSERT (1\<le>t);
        j \<leftarrow> SPECc2 ''sub'' (-) t 1;
        c \<leftarrow> wscale_fill TY wl ef et q a j cap m;
        out \<leftarrow> wcorrection TY n m v rows c;
        mop_free c;
        wscale_commit TY n out q })
      (RETURN (False,q)))"

definition wscale_loop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> wscale_params \<Rightarrow> (scale_status,ecost) nrest" where
  "wscale_loop TY n k src pars = doN {
      q \<leftarrow> mop_array_new (sint_assn' TY) (0::int) n;
      wfor TY 0 k (wscale_round TY src pars) (True,q) }"

sepref_register "wscale_commit TYPE('l::len2)" "wscale_round TYPE('l::len2)" "wscale_loop TYPE('l::len2)"

sepref_def wscale_commit_impl is "uncurry2 (PR_CONST (wscale_commit TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_status_assn TYPE('l))\<^sup>d *\<^sub>a (mlab_assn TYPE('l))\<^sup>d
        \<rightarrow>\<^sub>a scale_status_assn TYPE('l)"
  unfolding PR_CONST_def wscale_commit_def by sepref_solver

sepref_def wscale_round_impl is "uncurry3 (PR_CONST (wscale_round TYPE('l::len2)))"
  :: "(scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_status_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a scale_status_assn TYPE('l)"
  unfolding PR_CONST_def wscale_round_def apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wscale_loop_impl is "uncurry3 (PR_CONST (wscale_loop TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a scale_status_assn TYPE('l)"
  unfolding PR_CONST_def wscale_loop_def wfor_def
  apply (rewrite at "mop_array_new _ (\<hole>) _" fold_sint(1))
  apply (annot_snat_const "TYPE('l)") by sepref_solver

definition Kscale :: "(char list,nat) acost" where
  "Kscale = Kcorrection + (2 *m Kscale_edge + (2 *m Kscale_price + (cost ''if'' 1 +
       (cost ''sub'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))))"

lemma scale_parts: "Kcorrection \<le> Kscale" "2 *m Kscale_edge \<le> Kscale" "2 *m Kscale_price \<le> Kscale"
  "cost ''if'' 1 \<le> Kscale" "cost ''sub'' 1 \<le> Kscale" "cost'_narray_new 1 \<le> Kscale"
  "for_it_cost \<le> Kscale" "for_exit_cost \<le> Kscale"
  unfolding Kscale_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale: "wfR2 Kscale"
  unfolding Kscale_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_Kcorrection wfR2_wscale_costs wfR2_wscale_price)

context scale_rows
begin

abbreviation "scale_data \<equiv> (N,arc_count,volume,source_rows,costs w,ef,et)"
abbreviation "scale_parameters \<equiv> (H.G.a,round_count,4*int N+4)"
abbreviation "scaled_run \<equiv> fst (S.run round_count (\<lambda>_.0))"

definition scale_inv :: "nat \<Rightarrow> scale_status \<Rightarrow> bool" where
  "scale_inv i state \<longleftrightarrow> (case state of (ok,q) \<Rightarrow>
    if ok then (\<exists>p. q = H.price p \<and> prices i p \<and> S.red (round_count-i) p \<and>
                          fst (S.run (round_count-i) p) = scaled_run)
    else length q=N \<and> scaled_run=None)"

lemma start_inv: "scale_inv 0 (True,replicate N 0)"
proof -
  have pr: "H.price (\<lambda>_.0) = replicate N 0" by (simp add: map_replicate_const)
  show ?thesis unfolding scale_inv_def prod.case if_True
    by (rule exI[of _ "\<lambda>_.0"]) (simp only: pr price_start diff_zero S.first_scale[unfolded card_lessThan] simp_thms)
qed

lemma capped_mag:
  assumes red: "S.red (Suc j) p"
  shows "mag (costs (S.capped j p)) \<le> 4*N+4"
proof -
  have bounds: "mag (S.capped j p (ef!i) (et!i)) \<le> 4*N+4" if i: "i<arc_count" for i
    using S.low[OF red arc_ids(1)[OF i]] unfolding mag_int_le S.capped_def
    by (simp only: card_lessThan of_nat_add of_nat_mult of_nat_numeral; linarith)
  show ?thesis unfolding mag_list_le costs_def using bounds by auto
qed

end

context scale_machine
begin

lemma scaled_row:
  assumes pi: "prices i p" "i\<le>round_count" and j: "j<round_count"
  shows "wscale_costs TYPE('l) (costs w,ef,et,H.price p) (H.G.a,j,4*int N+4) arc_count \<le>
     SPECT (emb (\<lambda>x. x=costs (S.capped j p)) (lift_acost ((12 * arc_count + 1) *m Kscale)))"
proof -
  note prep = wscale_costs_simr[OF fits(5) cost_fit[OF pi j], unfolded simr_def tick_simps]
  have eq: "map (wscale_cap_value (costs w,ef,et,H.price p) (H.G.a,j,4*int N+4)) [0..<arc_count] =
        costs (S.capped j p)"
  proof (unfold costs_def[of "S.capped j p"], rule map_cong[OF refl])
    fix k assume "k \<in> set [0..<arc_count]"
    then have k: "k<arc_count" by simp
    show "wscale_cap_value (costs w,ef,et,H.price p) (H.G.a,j,4*int N+4) k = S.capped j p (ef!k) (et!k)"
      by (simp add: wscale_cap_value_def S.capped_def scale_div_pow2_def arc_ids(2-4)[OF k])
  qed
  show ?thesis by (rule spec_weaken[OF prep[unfolded eq] costmult_mono_right[OF scale_parts(2)]])
qed

lemma scaled_correction:
  assumes red: "S.red (Suc j) p"
  shows "wcorrection TYPE('l) N arc_count volume source_rows (costs (S.capped j p)) \<le>
     SPECT (emb (\<lambda>x. mround_result x=grid_solve (S.capped j p))
       (lift_acost (correction_time N arc_count volume *m Kscale)))"
proof -
  have fit: "work_max (S.capped j p) < max_snat LENGTH('l)"
    unfolding capacity by (rule le_less_trans[OF correction_fits[OF capped_mag[OF red]] room])
  show ?thesis by (rule spec_weaken[OF correction_bound[OF S.low[OF red] fit] costmult_mono_right[OF scale_parts(1)]])
qed

lemma scaled_price:
  assumes pi: "prices i p" "i<round_count" and len: "length ys=N"
    and ys: "\<And>u. u<N \<Longrightarrow> -2*int N \<le> ys!u \<and> ys!u \<le> 0"
  shows "wscale_price TYPE('l) N ys (H.price p) \<le> SPECT (emb (\<lambda>x. x=H.price (\<lambda>u. 2*p u + ys!u))
    (lift_acost ((3*N+1) *m Kscale)))"
proof -
  have n: "length (H.price p)=N" by simp
  have two: "(2::int)\<in>sints LENGTH('l)" by (rule wsints) (use fits(8) in simp)
  have q: "2 * H.price p ! u \<in> sints LENGTH('l)" if u: "u<N" for u
  proof -
    have le: "mag (2*p u) \<le> 2*M" unfolding mag_mult_int
      using prices_bound[OF less_imp_le[OF pi(2)] pi(1) u] by simp
    show ?thesis using scale_mag_fits[OF le, where 'l='l] u fits(3) by (simp; arith)
  qed
  have q': "2 * H.price p ! u + ys!u \<in> sints LENGTH('l)" if u: "u<N" for u
  proof -
    note ok = prices_bound[OF pi(2)[THEN Suc_leI] price_step[OF pi(1) len ys] u]
    show ?thesis using scale_mag_fits[OF ok, where 'l='l] u fits(3) by (simp; arith)
  qed
  note price = wscale_price_simr[OF fits(4) n len two q q', unfolded simr_def tick_simps]
  have eq: "map (\<lambda>u. 2*H.price p ! u + ys!u) [0..<N] = H.price (\<lambda>u. 2*p u + ys!u)"
    by (rule map_cong[OF refl]) simp
  show ?thesis by (rule spec_weaken[OF price[unfolded eq] costmult_mono_right[OF scale_parts(3)]])
qed

end

context scale_machine
begin

lemma commit_step:
  assumes i: "i<round_count" "round_count-i=Suc j" and pi: "prices i p" and red: "S.red (Suc j) p"
    and future: "fst (S.run (Suc j) p)=scaled_run"
    and out: "mround_result state=grid_solve (S.capped j p)"
  shows "wscale_commit TYPE('l) N state (H.price p) \<le>
    SPECT (emb (scale_inv (Suc i)) (lift_acost (((3*N+1+0)+1) *m Kscale)))"
proof -
  let ?c = "S.capped j p"
  obtain ok ys where state: "state=(ok,ys)" by (cases state)
  have low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> ?c u v" by (rule S.low[OF red])
  have checked: "list_all (\<lambda>z. -2 \<le> z) (costs ?c)" unfolding checked_costs using low by auto
  have j: "round_count-Suc i=j" using i by arith
  show ?thesis unfolding state wscale_commit_def prod.case mop_free_def nres_bind_left_identity
  proof (rule mif_K[OF _ _ scale_parts(4)])
    assume ok
    have ans: "grid_solve ?c = Return ys" using out state \<open>ok\<close> by (simp add: mround_result_def)
    have val: "valid_region edges ?c V [0..<N] ys" using grid_root_answer[where c="?c", OF low]
      by (simp only: ans region_answer_def mresult.case)
    have len: "length ys=N" and bounds: "\<And>u. u<N \<Longrightarrow> -2*int N \<le> ys!u \<and> ys!u \<le> 0"
      using val unfolding valid_region_def by auto
    have corr: "grid_correct ?c = Some ((!) ys)" by (simp only: grid_correct_def checked ans if_True done_labels.simps option.map)
    let ?p' = "\<lambda>u. 2*p u + ys!u"
    have valid_next: "S.red j ?p'" by (rule S.next_scale[OF grid_oracle_sound[OF corr]])
    have later: "fst (S.run j ?p') = scaled_run"
      using future by (simp only: S.run_eqs corr prod.case option.case, cases "S.run j ?p'"; simp)
    have inv: "scale_inv (Suc i) (True,H.price ?p')"
      unfolding scale_inv_def prod.case if_True j
      by (rule exI[of _ ?p']) (intro conjI refl price_step[OF pi len bounds] valid_next later)
    show "(doN {q \<leftarrow> wscale_price TYPE('l) N ys (H.price p); RETURN (True,q)}) \<le>
       SPECT (emb (scale_inv (Suc i)) (lift_acost ((3*N+1+0) *m Kscale)))"
      by (rule spec_bindK[OF scaled_price[OF pi i(1) len bounds]], assumption,
          hypsubst, rule spec_retK, rule inv)
  next
    assume "\<not>ok"
    have fail: "grid_solve ?c = NegCycle" using out state \<open>\<not>ok\<close> by (simp add: mround_result_def)
    have corr: "grid_correct ?c = None" by (simp only: grid_correct_def checked fail if_True done_labels.simps option.map)
    have none: "scaled_run=None" using future by (simp only: S.run_eqs corr prod.case option.case fst_conv)
    show "RETURN (False,H.price p) \<le>
       SPECT (emb (scale_inv (Suc i)) (lift_acost ((3*N+1+0) *m Kscale)))"
      by (rule spec_retK) (simp add: scale_inv_def none)
  qed
qed

end

definition iteration_cost :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "iteration_cost n m v =
    (1 + (1 + ((12 * m + 1) + (correction_time n m v + ((3*n+1+0)+1))))) + 1"

definition scales_cost :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "scales_cost n m v k = n+1+(k*(iteration_cost n m v+1)+1)"

context scale_machine
begin

lemma round_bound:
  assumes i: "i < round_count" and inv: "scale_inv i state"
  shows "wscale_round TYPE('l) scale_data scale_parameters i state \<le>
    SPECT (emb (scale_inv (Suc i)) (lift_acost (iteration_cost N arc_count volume *m Kscale)))"
proof -
  obtain ok q where state: "state=(ok,q)" by (cases state)
  show ?thesis
    unfolding state wscale_round_def prod.case iteration_cost_def wscale_fill_def mop_free_def nres_bind_left_identity
    apply (rule mif_K[OF _ _ scale_parts(4)])
    subgoal premises a
    proof -
      let ?j="round_count-i-1"
      have cut: "round_count-i=Suc ?j" "1\<le>round_count-i" "?j < round_count" using i by arith+
      obtain p where p0: "q=H.price p" "prices i p" "S.red (round_count-i) p"
        "fst (S.run (round_count-i) p) = scaled_run" using inv a by (simp only: state scale_inv_def prod.case if_True, blast)
      have p3: "S.red (Suc ?j) p" by (subst cut(1)[symmetric], rule p0(3))
      have p4: "fst (S.run (Suc ?j) p) = scaled_run" by (subst cut(1)[symmetric], rule p0(4))
      note p = p0(1,2) p3 p4
      note call = scaled_correction[OF p(3)]
      note update = commit_step[OF i cut(1) p(2-4)]
      show ?thesis unfolding p(1)
        apply (rule spec_assertK[OF less_imp_le[OF i]])
        apply (rule spec_bindK[OF specc2_K[OF scale_parts(5)]], hypsubst)
        apply (rule spec_assertK[OF cut(2)])
        apply (rule spec_bindK[OF specc2_K[OF scale_parts(5)]], hypsubst)
        apply (rule spec_bindK[OF scaled_row[OF p(2) less_imp_le[OF i] cut(3)]], hypsubst)
        by (rule spec_bindK[OF call], rule update, assumption)
    qed
    by (rule spec_retK) (use inv in \<open>simp only: scale_inv_def state prod.case if_False; blast\<close>)
qed

theorem loop_bound:
  "wscale_loop TYPE('l) N round_count scale_data scale_parameters \<le>
    SPECT (emb (scale_inv round_count) (lift_acost (scales_cost N arc_count volume round_count *m Kscale)))"
proof -
  let ?c = "iteration_cost N arc_count volume"
  have paid: "?c *m Kscale + for_it_cost \<le> (?c+1) *m Kscale"
    unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl scale_parts(7)])
  have lp: "wfor TYPE('l) 0 round_count (wscale_round TYPE('l) scale_data scale_parameters) (True,replicate N 0) \<le>
    SPECT (emb (scale_inv round_count)
      (lift_acost ((sum_list (map (\<lambda>_. ?c+1) [0..<round_count])+1) *m Kscale)))"
    by (rule wfor_nrule[where I=scale_inv and C="\<lambda>_. ?c *m Kscale", OF zero_le scale_shifts(1) start_inv])
      (rule wfR2_costmult[OF wfR2_Kscale], rule round_bound, assumption+, rule paid, rule scale_parts(8))
  note new = spec_weaken[OF array_new_spec narray_new_K[OF scale_parts(6)]]
  show ?thesis unfolding wscale_loop_def scales_cost_def
    apply (rule spec_bindK[OF new], hypsubst)
    using lp by (simp only: sum_list_triv length_upt diff_zero mult.commute of_nat_id)
qed

lemmas loop_llvm = llvm_costed_refinement[OF
  wscale_loop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] loop_bound]

end

ML_val \<open>if null (Thm_Deps.all_oracles @{thms scale_machine.loop_llvm}) then () else error "Oracle"\<close>

end
