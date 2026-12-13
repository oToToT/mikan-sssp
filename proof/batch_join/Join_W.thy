section \<open>Running the two merge nodes in sequence\<close>
theory Join_W
  imports "Mikan_Batch_Reuse.Reuse_Node_W"
begin

definition wexecute_pair :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wmerge_pair \<Rightarrow> 'a node_ws \<Rightarrow>
    (bool \<times> int list \<times> 'a node_ws,ecost) nrest" where
  "wexecute_pair TY H Ps np pair env = (case pair of ((n,vs),(nk,no,nd),j,wd) \<Rightarrow> doN {
    empty \<leftarrow> wmsetup_labels TY 0;
    (ok,ls,env) \<leftarrow> wserve_node TY H vs n (nk,no,nd) nk empty env;
    mop_free vs;
    MIf ok
      (wserve_node TY H Ps np wd j ls env)
      (doN { wdispose_sized TY wd; RETURN (False,ls,env) }) })"

context
  fixes H :: "'a node_ws wbsolve_callback" and HI
  fixes A :: "'a \<Rightarrow> 'ai::llvm_rep \<Rightarrow> assn"
  assumes H_rule [sepref_fr_rules]:
    "(uncurry3 HI, uncurry3 (PR_CONST H)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a node_out_assn TYPE('l) A"
begin

lemmas wserve_node_refine[sepref_fr_rules] = wserve_node_impl.refine[OF H_rule]
sepref_register "wserve_node TYPE('l::len2) H" "wexecute_pair TYPE('l::len2) H"

sepref_def wexecute_pair_impl is "uncurry3 (PR_CONST (wexecute_pair TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wmerge_pair_assn TYPE('l))\<^sup>d
      *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wexecute_pair_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end

lemma layout_child_count:
  assumes "sized_layout Ps tree x"
  shows "fst x = length (node_kids tree)"
  by (rule table_cases[OF assms]) (simp add: nabs_def)

context word_rows
begin

lemma dispose_node:
  assumes L: "sized_layout Ps tree x" and fit: "node_overhead tree < max_snat LENGTH('l::len2)"
    and C: "Kreuse \<le> C"
  shows "wdispose_sized TYPE('l) x \<le> SPECT (emb (\<lambda>u. u=()) (lift_acost (node_price price tree *m C)))"
proof -
  obtain ks t bi os v bo where x: "x = (length ks,length os,ks,t,bi,os,v,bo)"
    and F: "wnode_full (ks,t,bi,os,v,bo)" and S: "nsorted (wnab Ps (ks,t,bi,os,v,bo))"
    and T: "nabs (wnab Ps (ks,t,bi,os,v,bo)) = tree" by (rule layout_cases[OF L])
  have n: "length ks + length os + 2 \<le> node_overhead tree"
    using node_counts[of tree] unfolding T[symmetric] by (simp add: wnab_def nabs_def)
  have counts: "length ks < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)" using n fit by linarith+
  have c: "Kouter_drop \<le> C" by (rule acost_le_trans_nat[OF reuse_parts(2) C])
  show ?thesis unfolding x
    apply (rule spec_moreK[OF spec_weaken[OF dispose_filled[OF F counts] costmult_mono_right[OF c]]])
    using n by linarith
qed

end
end
