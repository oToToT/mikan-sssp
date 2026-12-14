section \<open>A public SSSP function with a sized cycle witness\<close>
theory Cycle_Entry
  imports "Mikan_Cycle_Output.Cycle_Output_W"
begin
hide_const (open) Correctness.cost

definition wcycle_recover :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (wcycle,ecost) nrest" where
  "wcycle_recover TY n m s A = doN {
     (ns,mk,adj) \<leftarrow> wpub_prepare TY n m s A;
     mop_free mk;
     (adj,N,cid,M,C) \<leftarrow> wpub_condense TY n ns adj;
     wdown_free TY n adj;
     mop_free cid;
     out \<leftarrow> wcycle_core TY N M ns C;
     vforget ns;
     mop_free C;
     RETURN out }"

definition wcycle_dispatch :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (wcycle,ecost) nrest" where
  "wcycle_dispatch TY tag n m s A = doN {
     bad \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 1;
     MIf bad (wcycle_recover TY n m s A) (doN {
       zs \<leftarrow> mop_array_new (wpub_arc_assn TY) (0,0,0) 0;
       RETURN (0,zs) }) }"

definition wcycle_entry :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wpub_result \<times> wcycle,ecost) nrest" where
  "wcycle_entry TY n m s A = doN {
     (tag,ds) \<leftarrow> wpub_entry TY n m s A;
     out \<leftarrow> wcycle_dispatch TY tag n m s A;
     RETURN ((tag,ds),out) }"

sepref_register "wcycle_recover TYPE('l::len2)" "wcycle_dispatch TYPE('l::len2)" "wcycle_entry TYPE('l::len2)"

sepref_def wcycle_recover_impl is "uncurry3 (PR_CONST (wcycle_recover TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcycle_assn TYPE('l)"
  supply dyn_free[OF is_init_medge, sepref_frame_free_rules]
  unfolding PR_CONST_def wcycle_recover_def by sepref

sepref_def wcycle_dispatch_impl is "uncurry4 (PR_CONST (wcycle_dispatch TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcycle_assn TYPE('l)"
  unfolding PR_CONST_def wcycle_dispatch_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

sepref_def wcycle_entry_impl is "uncurry3 (PR_CONST (wcycle_entry TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l) \<times>\<^sub>a wcycle_assn TYPE('l)"
  unfolding PR_CONST_def wcycle_entry_def by sepref_solver

definition recovery_cost :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat" where
  "recovery_cost n A s = (if grid_public n A s=Some Negative_Cycle then
     33*n + 37*length A + 27 + (case dfs_data.dfs A s of None \<Rightarrow> 0
       | Some (_,seen,_) \<Rightarrow> unbounded_compaction.cycle_inside_cost A (rev seen))
    else 1)"

definition witness_time where
  "witness_time n A s = public_time n A s + (1 + (recovery_cost n A s + 1))"

definition cycle_result where
  "cycle_result n A s out \<longleftrightarrow>
     (if grid_public n A s=Some Negative_Cycle then reported_cycle A s out else out=(0,[]))"

lemma cycle_limit_mono:
  assumes "N\<le>n"
  shows "8*(cycle_limit N Y+4) \<le> 8*(cycle_limit n Y+4)"
  unfolding cycle_limit_def by (intro mult_le_mono add_le_mono order_refl assms)

lemmas cycle_code_base = acost_le_trans_nat[OF _ cycle_code_parts(1)]

theorem recover_bound:
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l::len2)"
    and wide: "8*(cycle_limit n (Suc (mag A))+4) < max_snat LENGTH('l)"
    and neg: "grid_public n A s=Some Negative_Cycle"
  shows "wcycle_recover TYPE('l) n (length A) s A \<le>
    SPECT (emb (cycle_result n A s) (lift_acost (recovery_cost n A s *m Kcycle_code)))"
proof -
  have V: "valid_unbounded_input n A s"
    using neg unfolding grid_public_def solve_reachable_def by (auto split: if_splits)
  obtain ns mk adj where H: "tval (tpub_prepare n A s) = (ns,mk,adj)"
    "unbounded_compaction n A s ns" "distinct ns"
    "\<And>v. v \<in> set ns \<Longrightarrow> v < n" "length mk = n"
    "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns" "length adj = n"
    "\<And>u. u < n \<Longrightarrow> adj ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    "\<exists>ord. dfs_data.dfs A s = Some ([],rev ns,ord)"
    "ttime (tpub_prepare n A s) \<le> 19 * n + 28 * length A + 20"
    by (rule tpub_prepare_ready[OF V], rule that, assumption+)
  obtain ord where dfs: "dfs_data.dfs A s = Some ([],rev ns,ord)" using H(9) by blast
  interpret G: public_graph n A s ns "TYPE('l)" by (rule public_graph.intro[OF H(2)],
    rule public_graph_axioms.intro[OF fit])
  interpret F: cycle_graph n A s ns "TYPE('l)" by (rule cycle_graph.intro[OF G.public_graph_axioms],
    standard, rule le_less_trans[OF cycle_limit_mono[OF G.compact_vertex_count] wide])
  note room = entry_room[OF fit]
  have price: "recovery_cost n A s = 33*n + 37*length A + 27 + G.cycle_inside_cost"
    by (simp only: recovery_cost_def if_P[OF neg] dfs option.case prod.case rev_rev_ident)
  have eq: "map_option G.D.restore G.P.grid_answer = Some Negative_Cycle"
    using neg by (simp only: grid_public_def solve_reachable_def V if_True dfs option.case prod.case
          Let_def rev_rev_ident G.core_as_rows)
  have cycle: "G.P.grid_answer = Some Negative_Cycle"
    using eq by (cases G.P.grid_answer; auto simp: G.D.restore_def split: shortest_path_result.splits)
  let ?cid = "tval (tcid n ns)"
  let ?out = "tval (tpub_condense n ns adj)"
  note result = tpub_condense_core_ready[OF H(2,3), where adj=adj]
  have ci: "fst ?out = ?cid" "fst (snd ?out) = G.C" by (rule result, erule H(4), erule H(8))+
  have count: "ttime (tpub_condense n ns adj) \<le> 10*n + 9*length A + 5"
    by (rule G.condense_cost, erule H(4), erule H(8))
  note P = simr_mono[OF wpub_prepare_simr[OF V refl room(1)] cycle_code_base[OF entry_parts(3)],
    unfolded simr_def H(1) wpub_prepare_rel_def prod.case]
  note Q = simr_mono[OF wpub_condense_ready[OF V H(1) room(1)] cycle_code_base[OF entry_parts(4)],
    unfolded simr_def ci]
  note D = spec_weaken[OF wdown_free_spec[OF H(7)[symmetric] room(3)] costmult_mono_right[OF cycle_code_base[OF entry_parts(5)]]]
  show ?thesis unfolding wcycle_recover_def vforget_ret_flat mop_free_def nres_bind_left_identity
        f_nres_bind_right_identity nres_bind_right_identity price cycle_result_def[abs_def] if_P[OF neg]
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF Q], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF D], hypsubst)
     apply (rule F.cycle_core_bound[OF cycle])
    using H(10) count by linarith
qed

lemma dispatch_bound:
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l::len2)"
    and wide: "8*(cycle_limit n (Suc (mag A))+4) < max_snat LENGTH('l)"
    and tag: "wpub_observe (k,ds) = grid_public n A s"
  shows "wcycle_dispatch TYPE('l) k n (length A) s A \<le>
    SPECT (emb (cycle_result n A s) (lift_acost ((1+(recovery_cost n A s+1)) *m Kcycle_code)))"
proof -
  have test: "k=1 \<longleftrightarrow> grid_public n A s=Some Negative_Cycle"
    unfolding tag[symmetric] wpub_observe_def by (auto split: if_splits)
  note cmp = specc2_K[OF cycle_code_base[OF acost_le_trans_nat[OF Kpub_rest_parts(6) entry_parts(7)]]]
  note init = narray_new_K[OF cycle_code_base[OF acost_le_trans_nat[OF Kpub_rest_parts(5) entry_parts(7)]]]
  show ?thesis unfolding wcycle_dispatch_def
    apply (rule spec_bindK[OF cmp], hypsubst)
    apply (rule mif_K[OF _ _ cycle_code_base[OF entry_if]])
    subgoal by (rule recover_bound[OF fit wide], simp only: test[symmetric])
    subgoal
      apply (rule spec_moreK, rule spec_bindK[OF spec_weaken[OF array_new_spec init]], hypsubst)
       apply (rule spec_retK[where n=0], simp add: cycle_result_def test[symmetric])
      by (simp add: recovery_cost_def test[symmetric])
    done
qed

definition witness_result where
  "witness_result n A s r \<longleftrightarrow> (case r of (z,out) \<Rightarrow> wpub_observe z=grid_public n A s \<and>
     wpub_layout n z \<and> cycle_result n A s out)"

theorem witness_bound:
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l::len2)"
    and wide: "8*(cycle_limit n (Suc (mag A))+4) < max_snat LENGTH('l)"
  shows "wcycle_entry TYPE('l) n (length A) s A \<le>
    SPECT (emb (witness_result n A s) (lift_acost (witness_time n A s *m Kcycle_code)))"
proof -
  note P = spec_weaken[OF entry_bound[OF fit] costmult_mono_right[OF cycle_code_parts(1)]]
  show ?thesis unfolding wcycle_entry_def witness_time_def
    apply (rule spec_bindK[OF P])
    apply (simp only: split_paired_all prod.case)
    apply (rule spec_bindK[OF dispatch_bound[OF fit wide], where b=0, unfolded add_0_right], erule conjunct1)
    by (rule spec_retK, simp add: witness_result_def)
qed

lemmas witness_llvm = llvm_costed_refinement[OF
  wcycle_entry_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] witness_bound]

ML_val \<open>if null (Thm_Deps.all_oracles @{thms witness_llvm grid_public_correct cycle_witness_sound wfR2_Kcycle_code})
  then () else error "Oracle in public cycle reconstruction"\<close>

end
