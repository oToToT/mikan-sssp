section \<open>Cost of all requested restrictions\<close>
theory Transfer_Cost
  imports Exec_W
begin

text \<open>The source rows can overlap, as can the target rows. Each row is
  counted with multiplicity. Even an empty row consumes one header.\<close>

theorem wmany_bound:
  assumes src: "\<forall>z\<in>set srcs. src_ok N z"
    and tg: "\<forall>t\<in>set ts. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    and sq: "length sq = N"
    and ns: "ns = length srcs" "ns < max_snat LENGTH('l::len2)"
    and nt: "nt = length ts" "2 * nt + 1 < max_snat LENGTH('l)"
    and W: "2 * N + 1 < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
  shows "wmany TYPE('l) ns nt (cp_children_of srcs,map fst ts,wtarget_rows ts,wmarked (replicate N []),sq) \<le>
    SPECT (emb (\<lambda>r. \<exists>sq'. length sq'=N \<and> r=(cp_children_of srcs,
       cp_children_of (map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) ts),wmarked (replicate N []),sq'))
     (lift_acost ((15 * (sum_list (map (length \<circ> fst) srcs) + sum_list (map (length \<circ> snd) ts)
         + length srcs + length ts + 1)) *m Kwmany)))"
proof -
  note R = rmany_spec[OF src tg sq]
  note S = wmany_simr[OF assms, unfolded simr_def]
  show ?thesis
    apply (rule spec_postK[OF spec_weaken[OF S costmult_mono_left[OF R(4)]]])
    using R(1-3) by (simp only: R(1,2); blast)
qed

lemmas wmany_bound_llvm = llvm_costed_refinement[
   OF wmany_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wmany_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wmany_bound_llvm merge_graph.wmmerge_bound_llvm
    signed_rows.wgs_trial_bound_llvm signed_rows.wex_combine_llvm})
  then () else error "Unexpected oracle in a timed reconstruction operation"
\<close>

end
