section \<open>The total cost of a merge with a saved child\<close>
theory Reuse_Node_W
  imports Reuse_Slot
begin

context word_rows
begin

definition node_overhead where
  "node_overhead tree = 4 * length (node_kids tree) + merge_ticks tree"

abbreviation "node_price price tree \<equiv> kid_time price (node_kids tree) + node_overhead tree"

lemma node_counts:
  "length (node_kids tree) + length (node_outer tree) + 2 \<le> node_overhead tree"
  unfolding node_overhead_def merge_ticks_def distrib_left by linarith

lemma serve_cost:
  assumes C: "Kreuse \<le> C"
  shows "sum_list (map (\<lambda>i. (price (node_kids tree ! i)+4) *m C) [0..<length (node_kids tree)]) +
           merge_ticks tree *m Kbexec \<le> node_price price tree *m C"
proof -
  have m: "Kbexec \<le> C" by (rule acost_le_trans_nat[OF reuse_parts(1) C])
  show ?thesis
    unfolding sum_list_costmult serve_total node_overhead_def
    unfolding add.assoc[symmetric] costmult_add_left
    by (intro acost_add_mono_nat acost_le_refl costmult_mono_right m)
qed

end

context band_word_ram
begin

lemma discard_saved:
  assumes F: "f \<le> SPECT (emb (node_result K cfg B p (\<lambda>y. R (snd (snd (snd y)))) res)
        (lift_acost (t *m (C::(char list,nat) acost))))"
  shows "doN { (ok,ls,m,i,j,left,z) \<leftarrow> f; mop_free left; RETURN (ok,ls,m,z) } \<le>
      SPECT (emb (node_result K cfg B p R res) (lift_acost (t *m C)))"
  apply (rule spec_moreK[OF spec_bindK[OF F, where b=0]])
  apply (simp only: split_paired_all prod.case mop_free_def nres_bind_left_identity)
  apply (rule spec_retK)
  apply (simp only: node_result_def prod.case snd_conv, blast)
  by simp

theorem serve_node:
  assumes L: "sized_layout Ps tree x" and law: "band_lawful edges c d tree" and dom: "set Ps \<subseteq> V"
    and ans: "\<forall>(X,e)\<in>set (node_kids tree). region_answer edges c X (sorted_list_of_set X) (S X e)"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and C: "Kreuse \<le> C" "wfR2 C"
    and plan: "slot_plan H C K cfg B R S price (node_kids tree) j ys"
    and init: "node_mem K cfg B R p y"
    and budget: "merge_room B p (node_price price tree)"
  defines "q \<equiv> p + kid_time price (node_kids tree)"
  shows "wserve_node TYPE('l) H Ps (length Ps) x j ys y \<le>
      SPECT (emb (node_result K cfg B q (R q) (node_answer S tree))
         (lift_acost (node_price price tree *m C)))"
proof -
  let ?req = "node_kids tree"
  let ?rate = "\<lambda>i. (price (?req ! i)+4) *m C"
  let ?Q = "slot_inv K cfg B R p price ?req j ys"
  let ?R = "\<lambda>y. R q (snd (snd (snd y)))"
  have kids: "merge_room B p (kid_time price ?req)" using budget unfolding distrib_left by linarith
  have endtime: "merge_room B q (merge_ticks tree)" using budget
    unfolding node_overhead_def q_def distrib_left by linarith
  have n: "length ?req < max_snat LENGTH('l)" using node_counts[of tree] budget fit(3) unfolding distrib_left by linarith
  have wf: "wfR2 (?rate i)" for i by (rule wfR2_costmult[OF C(2)])
  obtain m z where y: "y=(m,z)" by (rule prod.exhaust)
  have I: "?Q 0 (m,0,j,ys,z)" using init unfolding y slot_mem_def prod.case by simp
  have P: "merge_memory K cfg B q m' \<and> ?R z'" if inv: "?Q (length ?req) (m',z')" for m' z'
    using inv unfolding slot_mem_def q_def by (cases z' rule: prod_cases4) simp
  note calls = slot_calls[OF C(1) n kids plan]
  note run = execute_node[where Q="?Q" and C="?rate" and S=S and R="?R" and p=q and K=K,
    OF L law dom ans cfg fit wf I calls _ endtime]
  show ?thesis unfolding y wserve_node_def prod.case
    apply (rule discard_saved)
    apply (rule spec_weaken[OF _ serve_cost[OF C(1)]])
    apply (rule run)
    by (rule P, assumption)
qed

lemmas serve_node_llvm = llvm_costed_refinement[OF
    wserve_node_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] serve_node]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.serve_node_llvm
    band_word_ram.slot_calls wfR2_Kreuse})
  then () else error "Oracle in saved-child execution"
\<close>
end
