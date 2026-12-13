section \<open>Passing the saved label array to its unique destination\<close>
theory Reuse_W
  imports "Mikan_Batch_Merge.Execute_Node_W"
begin

type_synonym 'a reuse_state = "nat \<times> nat \<times> int list \<times> 'a"
abbreviation "reuse_assn TY A \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a A"

definition wserve :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
     'a reuse_state node_ws wbsolve_callback" where
  "wserve TY H vs n e env = (case env of (m,i,j,saved,z) \<Rightarrow> doN {
    u \<leftarrow> wsuc TY i;
    hit \<leftarrow> SPECc2 ''icmp_eq'' (=) i j;
    MIf hit
      (doN { empty \<leftarrow> wmsetup_labels TY 0;
             RETURN (vs,True,saved,m,u,j,empty,z) })
      (doN { (vs,ok,ls,m,z) \<leftarrow> H vs n e (m,z);
             RETURN (vs,ok,ls,m,u,j,saved,z) }) })"

text \<open>The loop stops requesting solutions at the first failure.
  If that happens before slot j, the saved array is still owned by
  this node. Otherwise the array left here is empty. Both paths
  dispose of exactly one array.\<close>

definition wserve_node :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wsized_node \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> 'a node_ws \<Rightarrow>
    (bool \<times> int list \<times> 'a node_ws,ecost) nrest" where
  "wserve_node TY H Ps np nd j saved env = (case env of (m,z) \<Rightarrow> doN {
     (ok,ls,m,_,_,left,z) \<leftarrow> wexecute_node TY (wserve TY H) Ps np nd (m,0,j,saved,z);
     mop_free left;
     RETURN (ok,ls,m,z) })"

context
  fixes H :: "'a node_ws wbsolve_callback" and HI
  fixes A :: "'a \<Rightarrow> 'ai::llvm_rep \<Rightarrow> assn"
  assumes H_rule [sepref_fr_rules]:
    "(uncurry3 HI, uncurry3 (PR_CONST H)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a node_out_assn TYPE('l) A"
begin

sepref_register "PR_CONST H" "wserve TYPE('l::len2) H" "wserve_node TYPE('l::len2) H"

sepref_def wserve_impl is "uncurry3 (PR_CONST (wserve TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (node_ws_assn TYPE('l) (reuse_assn TYPE('l) A))\<^sup>d \<rightarrow>\<^sub>a
    mnat_assn TYPE('l) \<times>\<^sub>a node_out_assn TYPE('l) (reuse_assn TYPE('l) A)"
  unfolding PR_CONST_def wserve_def
  apply (subst PR_CONST_def[of H, symmetric])
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemmas wserve_exec[sepref_fr_rules] = wexecute_node_impl.refine[OF wserve_impl.refine]
sepref_register "wexecute_node TYPE('l::len2) (wserve TYPE('l) H)"

sepref_def wserve_node_impl is "uncurry5 (PR_CONST (wserve_node TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d
    \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wserve_node_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

end

definition Kreuse :: "(char list,nat) acost" where
  "Kreuse = Kbexec + Kouter_drop + cost ''add'' 1 + cost ''icmp_eq'' 1 + cost ''if'' 1 + cost'_narray_new 0"

lemma wfR2_Kreuse: "wfR2 Kreuse"
  unfolding Kreuse_def by (simp add: wfR2_Kbexec wfR2_Kouter_drop)

lemma reuse_parts:
  "Kbexec \<le> Kreuse" "Kouter_drop \<le> Kreuse" "cost ''add'' 1 \<le> Kreuse"
  "cost ''icmp_eq'' 1 \<le> Kreuse" "cost ''if'' 1 \<le> Kreuse" "cost'_narray_new 0 \<le> Kreuse"
  unfolding Kreuse_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

end
