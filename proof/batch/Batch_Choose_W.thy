section \<open>Identifying compact leaves with a strict exact majority\<close>
theory Batch_Choose_W
  imports "Mikan_Division.Build_Division_W"
begin

hide_const (open) Correctness.cost

type_synonym wexact_table = "(nat list \<times> nat) option list"
abbreviation "wexact_table_assn TY \<equiv> eoarray_assn (wbcv TY \<times>\<^sub>a snat_assn' TY)"

definition exact_table :: "nat set list \<Rightarrow> wexact_table \<Rightarrow> bool" where
  "exact_table zs table \<longleftrightarrow> length zs \<le> length table \<and>
    (\<forall>i<length zs. \<exists>vs. table!i = Some (vs,length vs) \<and> distinct vs \<and> set vs = zs!i)"

text \<open>Inspect the padded child and its own exact set. Both are
  growable arrays in the node. Read them in place, and make a flat
  copy of the exact set only when the leaf qualifies.\<close>

definition wweigh :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat,ecost) nrest" where
  "wweigh TY mass vs = doN {
     n \<leftarrow> mop_dlen vs;
     wfor TY 0 n (wroute_add TY mass vs) 0 }"

definition wcandidate_set :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> (bool \<times> nat,ecost) nrest" where
  "wcandidate_set TY mass M fuel xs vs = doN {
     ASSERT (0 < fuel \<and> 2 < max_snat LENGTH('l));
     a \<leftarrow> wweigh TY mass xs;
     p \<leftarrow> wweigh TY mass vs;
     cap \<leftarrow> SPECc2 ''udiv'' (div) M fuel;
     big \<leftarrow> SPECc2 ''icmp_slt'' (<) cap p;
     half \<leftarrow> SPECc2 ''udiv'' (div) p 2;
     most \<leftarrow> SPECc2 ''icmp_slt'' (<) half a;
     both \<leftarrow> SPECc2 ''and'' (\<and>) big most;
     RETURN (both,a) }"

sepref_register "wweigh TYPE('l::len2)" "wcandidate_set TYPE('l::len2)"

sepref_def wweigh_impl is "uncurry (PR_CONST (wweigh TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wweigh_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wcandidate_set_impl is "uncurry4 (PR_CONST (wcandidate_set TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcandidate_set_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kmajority :: "(char list,nat) acost" where
  "Kmajority = Kroute + cost ''and'' 1"

lemma wfR2_Kmajority: "wfR2 Kmajority"
  by (simp add: Kmajority_def wfR2_Kroute)

lemma route_parts: "blk_sb + for_it_cost \<le> Kmajority" "for_exit_cost \<le> Kmajority"
  "cost ''udiv'' 1 \<le> Kmajority" "cost ''icmp_slt'' 1 \<le> Kmajority" "cost ''and'' 1 \<le> Kmajority"
  unfolding Kmajority_def Kroute_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

context band_ram
begin

lemma weigh_bound:
  assumes vs: "distinct vs" "set vs = Z" and Z: "Z \<subseteq> V"
    and m: "length mass = N" and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)"
  shows "wweigh TYPE('l) mass vs \<le>
    SPECT (emb (\<lambda>x. x = G.vol Z) (lift_acost ((2*length vs+1) *m Kmajority)))"
proof -
  have v: "\<forall>x\<in>set vs. x < length mass" using vs(2) Z region m by auto
  have vol: "sum_list (map ((!) mass) vs) = G.vol Z" unfolding G.vol_def
    by (subst sum_list_distinct_conv_sum_set) (use vs in simp_all)
  have zB: "G.vol Z \<le> B" by (rule bconst_T1[OF C order_trans[OF G.vol_mono[OF Z subset_refl] Tm]])
  have f: "length vs < max_snat LENGTH('l)" "sum_list (map ((!) mass) vs) < max_snat LENGTH('l)"
    using vol zB fit thin_capacity[OF vs Z] by arith+
  have k: "blk_sb + for_it_cost \<le> 2 *m Kmajority" "for_exit_cost \<le> 1 *m Kmajority"
    by (rule le_nK[OF route_parts(1)], simp, rule le_nK[OF route_parts(2)], simp)
  note sum = wsum_simr[OF refl f(1) v f(2) k, unfolded simr_def tick_simps wsum_def vol]
  show ?thesis unfolding wweigh_def mop_dlen_bind wroute_add_eq by (rule sum)
qed

abbreviation "qualifies M fuel Z Q \<equiv> M < fuel * G.vol Q \<and> G.vol Q < 2 * G.vol Z"

lemma candidate_bound:
  assumes xs: "distinct xs" "set xs = Z" "Z \<subseteq> V" and vs: "distinct vs" "set vs = Q" "Q \<subseteq> V"
    and m: "length mass = N" and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and fuel: "0 < fuel"
  shows "wcandidate_set TYPE('l) mass M fuel xs vs \<le> SPECT (emb
    (\<lambda>x. x = (qualifies M fuel Z Q,G.vol Z)) (lift_acost ((2*length xs+2*length vs+7) *m Kmajority)))"
proof -
  note p = weigh_bound[OF vs m C fit(1)] and a = weigh_bound[OF xs m C fit(1)]
  have eq: "2*length xs+2*length vs+7 = 2*length xs+1+(2*length vs+1+(1+(1+(1+(1+(1+0))))) )" by arith
  show ?thesis unfolding wcandidate_set_def eq
    apply (rule spec_assertK[OF conjI[OF fuel fit(2)]])
    apply (rule spec_bindK[OF a], hypsubst)
    apply (rule spec_bindK[OF p], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF route_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF route_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF route_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF route_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF route_parts(5)]], hypsubst)
    by (rule spec_retK, simp add: div_less_iff_less_mult fuel mult.commute)
qed

lemmas wcandidate_set_llvm =
  llvm_costed_refinement[OF wcandidate_set_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] candidate_bound]

end

type_synonym wselection = "nat \<times> nat \<times> wexact_table"
abbreviation "wselection_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a wexact_table_assn TY"

definition wselect_pair :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> wselection \<Rightarrow> (wselection,ecost) nrest" where
  "wselect_pair TY mass M fuel xs vs y = (case y of (i,C,table) \<Rightarrow> doN {
     (yes,a) \<leftarrow> wcandidate_set TY mass M fuel xs vs;
     MIf yes (doN {
       ASSERT (i+1 < max_snat LENGTH('l) \<and> C+a < max_snat LENGTH('l));
       j \<leftarrow> SPECc2 ''add'' (+) i 1;
       total \<leftarrow> SPECc2 ''add'' (+) C a;
       (z,copy) \<leftarrow> wvs_flat_copy TY xs;
       table \<leftarrow> mop_oarray_upd table i (copy,z);
       RETURN (j,total,table) })
       (RETURN (i,C,table)) })"

sepref_register "wselect_pair TYPE('l::len2)"

sepref_def wselect_pair_impl is "uncurry5 (PR_CONST (wselect_pair TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (wselection_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wselection_assn TYPE('l)"
  unfolding PR_CONST_def wselect_pair_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Ktarget_ops :: "(char list,nat) acost" where
  "Ktarget_ops = cost ''if'' 1 + cost ''add'' 1 + mop_array_nth_cost + mop_array_upd_cost
      + cost'_narray_new 1 + for_it_cost + for_exit_cost"

lemma wfR2_Ktarget_ops: "wfR2 Ktarget_ops"
  by (simp add: Ktarget_ops_def for_it_cost_def for_exit_cost_def)

lemma target_ops: "cost ''if'' 1 \<le> Ktarget_ops" "cost ''add'' 1 \<le> Ktarget_ops"
  "mop_array_nth_cost \<le> Ktarget_ops" "mop_array_upd_cost \<le> Ktarget_ops"
  "cost'_narray_new 1 \<le> Ktarget_ops" "for_it_cost \<le> Ktarget_ops" "for_exit_cost \<le> Ktarget_ops"
  unfolding Ktarget_ops_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kchoose :: "(char list,nat) acost" where
  "Kchoose = Kmajority + Kflat_copy + Ktarget_ops"

lemma wfR2_Kchoose: "wfR2 Kchoose"
  by (simp add: Kchoose_def wfR2_Kmajority wfR2_Kflat_copy wfR2_Ktarget_ops)

lemma choose_parts:
  "Kmajority \<le> Kchoose" "Kflat_copy \<le> Kchoose" "Ktarget_ops \<le> Kchoose"
  unfolding Kchoose_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma choose_ops:
  "cost ''add'' 1 \<le> Kchoose" "cost ''if'' 1 \<le> Kchoose" "mop_array_upd_cost \<le> Kchoose"
  "mop_array_nth_cost \<le> Kchoose" "cost'_narray_new 1 \<le> Kchoose" "for_it_cost \<le> Kchoose" "for_exit_cost \<le> Kchoose"
  by (rule acost_le_trans_nat[OF _ choose_parts(3)], rule target_ops)+

abbreviation "flat_cell (xs::nat list) \<equiv> Some (xs,length xs)"
abbreviation "exact_cells n ts \<equiv> map (\<lambda>xs. flat_cell xs) ts @ replicate (n-length ts) None"

lemma cell_store:
  assumes room: "length ts < n"
  shows "mop_oarray_upd (exact_cells n ts) (length ts) (xs,length xs) \<le>
    SPECT (emb (\<lambda>x. x = exact_cells n (ts@[xs])) (lift_acost (1 *m Kchoose)))"
proof -
  have slot: "length ts < length (exact_cells n ts)" "exact_cells n ts ! length ts = None"
    using room by (simp_all add: nth_append)
  have d: "n - length ts = Suc (n - Suc (length ts))" using room by simp
  have eq: "(exact_cells n ts)[length ts := flat_cell xs] = exact_cells n (ts@[xs])"
    unfolding d replicate_Suc
    using list_update_length[of "map (\<lambda>ys. flat_cell ys) ts" None "replicate (n-Suc (length ts)) None" "flat_cell xs"]
    by simp
  show ?thesis by (rule upd_K[OF slot choose_ops(3), where x="(xs,length xs)", unfolded eq])
qed

context band_ram
begin

abbreviation "row_volume ts \<equiv> sum_list (map (\<lambda>xs. G.vol (set xs)) ts)"
abbreviation "selection n ts \<equiv> (length ts,row_volume ts,exact_cells n ts)"
abbreviation "selected_row M fuel xs vs \<equiv> if qualifies M fuel (set xs) (set vs) then [xs] else []"
abbreviation "select_price xs vs \<equiv> 4*length xs + 2*length vs + 12"

lemma select_bound:
  assumes xs: "distinct xs" "set xs \<subseteq> V" and vs: "distinct vs" "set vs \<subseteq> V"
    and m: "length mass = N" and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and fuel: "0 < fuel" and room: "length ts < n" "n < max_snat LENGTH('l)"
    and total: "row_volume ts + G.vol (set xs) \<le> B"
  shows "wselect_pair TYPE('l) mass M fuel xs vs (selection n ts) \<le>
    SPECT (emb (\<lambda>x. x = selection n (ts @ selected_row M fuel xs vs)) (lift_acost (select_price xs vs *m Kchoose)))"
proof -
  note call = candidate_bound[where M=M, OF xs(1) refl xs(2) vs(1) refl vs(2) m C fit fuel]
  have f: "length xs < max_snat LENGTH('l)" using thin_capacity[OF xs(1) refl xs(2)] total fit(1) by arith
  have space: "length ts+1 < max_snat LENGTH('l)" "row_volume ts + G.vol (set xs) < max_snat LENGTH('l)"
    using room total fit(1) by arith+
  note copy = spec_weaken[OF wvs_flat_copy_spec[OF f] costmult_mono_right[OF choose_parts(2)]]
  have eq: "select_price xs vs = (2*length xs+2*length vs+7)+((1+(1+(2*length xs+1+(1+0))))+1)" by arith
  show ?thesis unfolding wselect_pair_def prod.case eq
    apply (rule spec_bindK[OF spec_weaken[OF call costmult_mono_right[OF choose_parts(1)]]], hypsubst)
    apply (simp only: prod.case)
    apply (rule mif_K[OF _ _ choose_ops(2)])
    apply (rule spec_assertK[OF conjI[OF space]])
    apply (rule spec_bindK[OF specc2_K[OF choose_ops(1)]], hypsubst)+
    apply (rule spec_bindK[OF copy], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF cell_store[OF room(1)]], hypsubst)
    subgoal premises yes by (rule spec_retK, simp add: yes)
    subgoal premises no by (rule spec_retK, simp only: if_not_P[OF no] append_Nil2)
    done
qed

lemmas wselect_pair_llvm =
  llvm_costed_refinement[OF wselect_pair_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] select_bound]
end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wselect_pair_llvm band_ram.wcandidate_set_llvm wfR2_Kchoose})
  then () else error "Unexpected oracle in the exact target test"
\<close>
end
