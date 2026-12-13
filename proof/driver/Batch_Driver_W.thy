section \<open>Iteration over the residual divisions\<close>
theory Batch_Driver_W
  imports "Mikan_Transition.Batch_Transition_W"
begin

text \<open>The loop owns the current domain. The residual division reads
  that domain and builds a node. The transition either keeps the node
  or destroys it. In the latter case it also replaces the domain.
  The recursive traversal takes ownership of the search configuration
  and returns it together with the scratch arrays. Thread that pair
  through the loop. Only the depth limit is passed separately.\<close>

definition wdrop_node :: "'l::len2 itself \<Rightarrow> wnode \<Rightarrow> (unit,ecost) nrest" where
  "wdrop_node TY nd = (case nd of (ks,_,_,os,_,_) \<Rightarrow> doN {
     mop_oarray_free ks;
     mop_oarray_free os })"

sepref_register "wdrop_node TYPE('l::len2)"

sepref_def wdrop_node_impl is "PR_CONST (wdrop_node TYPE('l::len2))"
  :: "(wnode_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wdrop_node_def
  by sepref

lemma wdrop_node_spec:
  "wdrop_node TY vacant_node \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding wdrop_node_def prod.case
  by (rule spec_bindK[where a=0 and b=0, unfolded add_0_right])
     (rule oarray_free_K, simp)+

type_synonym wdriver = "(wresolved \<times> wbatch_env) \<times> seek_ws"
abbreviation "wdriver_assn TY \<equiv> (wresolved_assn TY \<times>\<^sub>a wbatch_env_assn TY) \<times>\<^sub>a seek_ws_assn TY"

definition wagain :: "wdriver \<Rightarrow> (bool,ecost) nrest" where
  "wagain x = (case x of (((vs,retry,nd,pa,qa),env),work) \<Rightarrow> RETURN retry)"

definition wdriver_body :: "'l::len2 itself \<Rightarrow> wdiv_cfg \<Rightarrow> wbatch_config \<Rightarrow>
    wdriver \<Rightarrow> (wdriver,ecost) nrest" where
  "wdriver_body TY dc cfg x = (case x of (((vs,retry,((_,_,nd),(_,_,extra)),pa,qa),env),work) \<Rightarrow> doN {
    wdrop_node TY nd;
    wdrop_node TY extra;
    (node,work) \<leftarrow> wbuild_division TY dc vs work;
    z \<leftarrow> wtransition TY cfg vs node pa qa env;
    RETURN (z,work) })"

definition wdriver :: "'l::len2 itself \<Rightarrow> wdiv_cfg \<Rightarrow> wbatch_config \<Rightarrow>
    wdriver \<Rightarrow> (wdriver,ecost) nrest" where
  "wdriver TY dc cfg x =
    monadic_WHILEIT (\<lambda>_. True) wagain (wdriver_body TY dc cfg) x"

sepref_register wagain
sepref_def wagain_impl is "wagain"
  :: "(wdriver_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wagain_def by sepref_solver

sepref_register "wdriver_body TYPE('l::len2)" "wdriver TYPE('l::len2)"

sepref_def wdriver_body_impl is "uncurry2 (PR_CONST (wdriver_body TYPE('l::len2)))"
  :: "(wdiv_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbatch_config_assn TYPE('l))\<^sup>k
    *\<^sub>a (wdriver_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdriver_assn TYPE('l)"
  unfolding PR_CONST_def wdriver_body_def
  by sepref_solver

sepref_def wdriver_impl is "uncurry2 (PR_CONST (wdriver TYPE('l::len2)))"
  :: "(wdiv_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbatch_config_assn TYPE('l))\<^sup>k
    *\<^sub>a (wdriver_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdriver_assn TYPE('l)"
  unfolding PR_CONST_def wdriver_def by sepref_solver

lemma driver_again:
  assumes go: "wagain x = RETURNT True"
    and step: "body x \<le> SPECT (emb P (lift_acost (a *m K)))"
    and rest: "\<And>y. P y \<Longrightarrow> monadic_WHILEIT (\<lambda>_. True) wagain body y \<le> SPECT (emb Q (lift_acost (b *m K)))"
    and c: "cost ''if'' 1 + cost ''call'' 1 \<le> K"
  shows "monadic_WHILEIT (\<lambda>_. True) wagain body x \<le> SPECT (emb Q (lift_acost ((1+(a+b)) *m K)))"
proof -
  have W: "monadic_WHILEIT (\<lambda>_. True) wagain body x \<le> SPECT
    (emb Q (lift_acost (cost ''if'' 1 + cost ''call'' 1 + (a *m K + b *m K))))"
    apply (subst monadic_WHILEIT_unfold)
    unfolding go
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF step])
    subgoal for y
      apply (rule gwp_use_spec[OF rest], assumption)
      apply (rule emb_leI)
      apply simp
      by (simp add: lift_acost_propagate lift_acost_cost add_ac one_enat_def)
    by simp_all
  show ?thesis unfolding costmult_add_left costmult_one by (rule spec_weaken[OF W acost_add_mono_nat[OF c acost_le_refl]])
qed

lemma driver_exit:
  assumes no: "wagain x = RETURNT False" and post: "Q x" and c: "cost ''if'' 1 + cost ''call'' 1 \<le> K"
  shows "monadic_WHILEIT (\<lambda>_. True) wagain body x \<le> SPECT (emb Q (lift_acost (1 *m K)))"
proof -
  have W: "monadic_WHILEIT (\<lambda>_. True) wagain body x \<le> SPECT
    (emb Q (lift_acost (cost ''if'' 1 + cost ''call'' 1)))"
    apply (subst monadic_WHILEIT_unfold)
    unfolding no
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply simp
    apply (rule emb_leI)
    subgoal by (rule post)
    by (simp_all add: lift_acost_propagate lift_acost_cost add_ac one_enat_def)
  show ?thesis unfolding costmult_one by (rule spec_weaken[OF W c])
qed

end
