section \<open>Costed execution of the entire pair\<close>
theory Join_Run_W
  imports Join_Plan
begin

lemma wexecute_pair_flat:
  "wexecute_pair TY H Ps np ((n,vs),nd,j,wd) env = (doN {
    empty \<leftarrow> wmsetup_labels TY 0;
    (ok,ls,env) \<leftarrow> wserve_node TY H vs n nd (fst nd) empty env;
    MIf ok
      (wserve_node TY H Ps np wd j ls env)
      (doN { wdispose_sized TY wd; RETURN (False,ls,env) }) })"
  by (cases nd rule: prod_cases3)
     (simp only: wexecute_pair_def prod.case fst_conv mop_free_def nres_bind_left_identity)

context band_word_ram
begin

lemma node_success:
  assumes "node_result K cfg B p (R p) res (True,ls,y)"
  shows "res = Return ls" "node_mem K cfg B R p y"
  using assms by (cases y, simp add: node_result_def merge_result_def mround_result_def)+

lemma node_failure:
  assumes "node_result K cfg B p R res (False,ls,y)"
  shows "res = NegCycle" "node_result K cfg B q R' NegCycle (False,ls,y)"
  using assms by (cases y, simp add: node_result_def merge_result_def mround_result_def)+

end

context batch_word_call
begin

lemma after_inner:
  assumes ans: "answers_for S join_reqs" and rec: "priced_for H C K cfg B R S price join_reqs"
    and slot: "A.dispatch_index X j" and L: "sized_layout Ps wide_tr wd" and ps: "set Ps = X"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and C: "Kreuse \<le> C" "wfR2 C"
    and initial: "node_result K cfg B p (R p) (node_answer S inner_tr) (ok,ls,y)"
    and budget: "merge_room B p (node_price (saved_price price) wide_tr)"
  defines "q \<equiv> p + kid_time (saved_price price) (node_kids wide_tr)"
  shows "MIf ok (wserve_node TYPE('l) H Ps (length Ps) wd j ls y)
       (doN { wdispose_sized TYPE('l) wd; RETURN (False,ls,y) })
     \<le> SPECT (emb (node_result K cfg B q (R q) (join_answer S))
           (lift_acost ((node_price (saved_price price) wide_tr+1) *m C)))"
proof (rule mif_K[OF _ _ acost_le_trans_nat[OF reuse_parts(5) C(1)]])
  assume ok: ok
  have a: "node_result K cfg B p (R p) (node_answer S inner_tr) (True,ls,y)"
    using initial ok by simp
  note r = node_success[where R=R, OF a]
  have sub: "set Ps \<subseteq> V" using ps dom(1) by simp
  note plan = wide_plan[OF rec slot r(1)]
  show "wserve_node TYPE('l) H Ps (length Ps) wd j ls y \<le>
      SPECT (emb (node_result K cfg B q (R q) (join_answer S))
        (lift_acost (node_price (saved_price price) wide_tr *m C)))"
    unfolding saved_value q_def
    by (rule serve_node[where S="saved_solve S" and R=R, OF L join_facts(4) sub wide_answers[OF ans]
          cfg fit C plan r(2) budget])
next
  assume ok: "\<not>ok"
  have a: "node_result K cfg B p (R p) (node_answer S inner_tr) (False,ls,y)"
    using initial ok by simp
  have neg: "join_answer S = NegCycle" by (rule saved_failure[OF slot node_failure(1)[OF a]])
  have n: "node_overhead wide_tr < max_snat LENGTH('l)" using fit(3) budget unfolding distrib_left by linarith
  show "doN { wdispose_sized TYPE('l) wd; RETURN (False,ls,y) } \<le>
     SPECT (emb (node_result K cfg B q (R q) (join_answer S))
       (lift_acost (node_price (saved_price price) wide_tr *m C)))"
    unfolding neg
    apply (rule spec_moreK[OF spec_bindK[OF dispose_node[OF L n C(1), where price="saved_price price"], where b=0]])
    apply (rule spec_retK, rule node_failure(2)[OF a])
    by simp
qed


theorem execute_pair:
  assumes pair: "A.merge_pair X Ps x" and ps: "set Ps = X"
    and ans: "answers_for S join_reqs" and rec: "priced_for H C K cfg B R S price join_reqs"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and C: "Kreuse \<le> C" "wfR2 C"
    and init: "node_mem K cfg B R p env"
  defines "t \<equiv> kid_time price join_reqs"
  defines "costs0 \<equiv> t + join_overhead (batch_shape_at c X delta)"
  assumes budget: "merge_room B p costs0"
  shows "wexecute_pair TYPE('l) H Ps (length Ps) x env \<le>
    SPECT (emb (node_result K cfg B (p+t) (R (p+t)) (join_answer S))
       (lift_acost (costs0 *m C)))"
proof -
  let ?U = "A.rest_set X" and ?vs = "sorted_list_of_set (A.rest_set X)"
  let ?a = "kid_time price (node_kids inner_tr)" and ?b = "kid_time (saved_price price) (node_kids wide_tr)"
  let ?T = "node_price price inner_tr" and ?W = "node_price (saved_price price) wide_tr"
  obtain vs nd j wd where x: "x=(vs,nd,j,wd)" by (cases x rule: prod_cases4) blast
  have r: "vs = (card ?U,?vs)" and n: "sized_layout (snd vs) inner_tr nd"
    and slot: "A.dispatch_index X j" and w: "sized_layout Ps wide_tr wd"
    using pair unfolding x A.merge_pair_def prod.case by blast+
  have L: "sized_layout ?vs inner_tr nd" using n unfolding r snd_conv .
  have count: "fst nd = length (node_kids inner_tr)" by (rule layout_child_count[OF L])
  have u: "?U \<subseteq> V" by (rule subset_trans[OF join_facts(2) dom(1)])
  have f: "finite ?U" by (rule A.G.finite_sub[OF u])
  have sub: "set ?vs \<subseteq> V" using f u by simp
  have card: "card ?U = length ?vs" using f by simp
  have total: "t = ?a + ?b" unfolding t_def by (rule saved_work)
  have bill: "costs0 = 1+(?T+(?W+1))"
    unfolding costs0_def total shape A.batch_shape_def join_overhead.simps by arith
  have ti: "merge_room B p ?T" and tw: "merge_room B (p+?a) ?W"
    using budget unfolding bill distrib_left by linarith+
  have empty: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>r. r=[]) (lift_acost (1 *m C)))"
    using spec_oneK[OF wmsetup_labels_spec[where n=0] acost_le_trans_nat[OF reuse_parts(6) C(1)]] by simp
  note I = serve_node[where S=S and R=R, OF L join_facts(3) sub inner_answers(1)[OF ans]
       cfg fit C inner_plan[OF rec] init ti]
  have F: "MIf ok (wserve_node TYPE('l) H Ps (length Ps) wd j ls y)
       (doN { wdispose_sized TYPE('l) wd; RETURN (False,ls,y) })
     \<le> SPECT (emb (node_result K cfg B (p+t) (R (p+t)) (join_answer S))
           (lift_acost ((?W+1) *m C)))"
    if a: "node_result K cfg B (p+?a) (R (p+?a)) (node_answer S inner_tr) (ok,ls,y)" for ok ls y
    using after_inner[where R=R and S=S, OF ans rec slot w ps cfg fit C a tw]
    by (simp only: total add.assoc)
  show ?thesis
    unfolding x r wexecute_pair_flat card count bill
    apply (rule spec_bindK[OF empty], hypsubst)
    apply (rule spec_bindK[OF I], simp only: split_paired_all prod.case)
    by (rule F; assumption)
qed

lemmas execute_pair_llvm = llvm_costed_refinement[OF
    wexecute_pair_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] execute_pair]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_word_call.execute_pair_llvm
     batch_word_call.saved_failure batch_word_call.saved_work batch_word_call.saved_index})
  then () else error "Oracle in the two-node execution"
\<close>
end
