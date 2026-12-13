section \<open>Iteration over the residual divisions\<close>
theory Batch_Driver_W
  imports "Mikan_Batch_Layout.Batch_Transition_W" "Mikan_Deep_LLVM.Deep_Driver_W" "Mikan_Deep_LLVM.Deep_Seek_W"
begin

text \<open>The loop owns the current domain. The residual division reads
  that domain and builds a node. The transition either keeps the node
  or destroys it. In the latter case it also replaces the domain.
  The recursive traversal takes ownership of the search configuration
  and returns it together with the scratch arrays. Thread that pair
  through the loop. Only the depth limit is passed separately.\<close>

type_synonym wdiv_cfg = nat
type_synonym wdivide = "wdiv_cfg \<Rightarrow> wflat_vertices \<Rightarrow> seek_ws \<Rightarrow> (wsized_node \<times> seek_ws,ecost) nrest"
type_synonym wdriver = "(wresolved \<times> wbatch_env) \<times> seek_ws"
abbreviation "wdiv_cfg_assn TY \<equiv> wbcw TY"
abbreviation "wdriver_assn TY \<equiv> (wresolved_assn TY \<times>\<^sub>a wbatch_env_assn TY) \<times>\<^sub>a seek_ws_assn TY"

definition wagain :: "wdriver \<Rightarrow> (bool,ecost) nrest" where
  "wagain x = (case x of (((vs,retry,nd,pa,qa),env),work) \<Rightarrow> RETURN retry)"

definition wdriver_body :: "'l::len2 itself \<Rightarrow> wdivide \<Rightarrow> wdiv_cfg \<Rightarrow> wbatch_config \<Rightarrow>
    wdriver \<Rightarrow> (wdriver,ecost) nrest" where
  "wdriver_body TY build_div dc cfg x = (case x of (((vs,retry,(nk,no,nd),pa,qa),env),work) \<Rightarrow> doN {
    wdrop_node TY nd;
    (node,work) \<leftarrow> build_div dc vs work;
    z \<leftarrow> wtransition TY cfg vs node pa qa env;
    RETURN (z,work) })"

definition wdriver :: "'l::len2 itself \<Rightarrow> wdivide \<Rightarrow> wdiv_cfg \<Rightarrow> wbatch_config \<Rightarrow>
    wdriver \<Rightarrow> (wdriver,ecost) nrest" where
  "wdriver TY build_div dc cfg x =
    monadic_WHILEIT (\<lambda>_. True) wagain (wdriver_body TY build_div dc cfg) x"

sepref_register wagain
sepref_def wagain_impl is "wagain"
  :: "(wdriver_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wagain_def by sepref_solver

context
  fixes H :: wdivide and HI
  assumes H_rule [sepref_fr_rules]: "(uncurry2 HI, uncurry2 (PR_CONST H)) \<in>
    (wdiv_cfg_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wflat_vertices_assn TYPE('l))\<^sup>k
    *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a seek_ws_assn TYPE('l)"
begin

sepref_register "PR_CONST H" "wdriver_body TYPE('l::len2) H" "wdriver TYPE('l::len2) H"

sepref_def wdriver_body_impl is "uncurry2 (PR_CONST (wdriver_body TYPE('l::len2) H))"
  :: "(wdiv_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbatch_config_assn TYPE('l))\<^sup>k
    *\<^sub>a (wdriver_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdriver_assn TYPE('l)"
  unfolding PR_CONST_def wdriver_body_def
  apply (subst PR_CONST_def[of H, symmetric])
  by sepref_solver

sepref_def wdriver_impl is "uncurry2 (PR_CONST (wdriver TYPE('l::len2) H))"
  :: "(wdiv_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbatch_config_assn TYPE('l))\<^sup>k
    *\<^sub>a (wdriver_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdriver_assn TYPE('l)"
  unfolding PR_CONST_def wdriver_def by sepref_solver

end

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
