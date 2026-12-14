section \<open>From a division to the next set of live vertices\<close>
theory Batch_Node_W
  imports Batch_Stage_W
begin

definition wnode_stage :: "'l::len2 itself \<Rightarrow> wseed_cfg \<Rightarrow> nat \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wsized_node \<Rightarrow> wcollected \<Rightarrow> wauxiliary
    \<Rightarrow> (bool \<times> wsized_node \<times> wremoval,ecost) nrest" where
  "wnode_stage TY cfg N mass tau M fuel A x y aux = doN {
    (ok,nd,num,table) \<leftarrow> wexamine TY mass M tau fuel A x;
    z \<leftarrow> wapply_pass TY cfg N mass ok num table y aux;
    RETURN (ok,nd,z) }"

sepref_register "wnode_stage TYPE('l::len2)"
sepref_def wnode_stage_impl is "uncurry9 (PR_CONST (wnode_stage TYPE('l::len2)))"
  :: "(wseed_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (wauxiliary_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wremoval_assn TYPE('l)"
  unfolding PR_CONST_def wnode_stage_def by sepref_solver

context nested_word_ram
begin

abbreviation "node_stage_at Ty X A \<equiv> wnode_stage Ty (seed_cfg (G.vol X)) N mass Gr.tn (G.vol X) (2^Gr.tn) (G.vol A)"
abbreviation "stage_limit A \<equiv> (2*seed_rate+161)*G.vol A+31"
abbreviation "at_frontier Ps X A x \<equiv> at_division Ps X Gr.tn A x"

definition node_stage_ok where
  "node_stage_ok x n X A old t z \<longleftrightarrow>
    fst z = accepted X A \<and> fst (snd z) = x \<and> pass_result n X A old t (snd (snd z))"

theorem node_stage_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "enabled X" and node: "at_frontier Ps X A x"
    and space: "length old + targets_num X A \<le> n"
    and st: "collected n A old y" and aux: "auxiliary_ok t aux"
    and clk: "t + 18*G.vol A < max_snat LENGTH('l)" and fit: "n < max_snat LENGTH('l)"
  shows "node_stage_at TYPE('l) X A x y aux \<le>
    SPECT (emb (node_stage_ok x n X A old t) (lift_acost (stage_limit A *m Kstage)))"
proof -
  note read = spec_weaken[OF examine[OF X inv A node] costmult_mono_right[OF stage_parts(2)]]
  have eq: "stage_limit A = 84*G.vol A+26 + (pass_limit A + 0)" by (simp only: distrib_right; arith)
  show ?thesis unfolding wnode_stage_def eq
    apply (rule spec_bindK[OF read])
    subgoal premises p for z
    proof -
      note data = p(1)[unfolded examined_def case_prod_unfold]
      have a: "fst z = accepted X A" "fst (snd z) = x" "fst (snd (snd z)) = targets_num X A"
        and tab: "filled_targets (exact_targets X A) (snd (snd (snd z)))" using data by blast+
      note pass = apply_pass[OF X inv A M tab space st aux clk fit]
      show ?thesis unfolding case_prod_unfold a
        by (rule spec_bindK[OF pass], rule spec_retK, simp only: node_stage_ok_def fst_conv snd_conv simp_thms)
    qed
    done
qed

lemmas wnode_stage_llvm = llvm_costed_refinement[OF
  wnode_stage_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] node_stage_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wnode_stage_llvm wfR2_Kstage})
  then () else error "Oracle in residual pass"
\<close>

end
end
