section \<open>A merge node with a stateful recursive solver\<close>
theory Execute_Node_W
  imports Merge_Finish_W
begin

text \<open>The extra state is threaded through the child calls. The two
  merges only need the ordinary workspace. In particular, a caller can
  keep an array of labels for one distinguished child in the extra state.\<close>

type_synonym 'a node_ws = "wb_workspace \<times> 'a"
abbreviation "node_ws_assn TY A \<equiv> wb_workspace_assn TY \<times>\<^sub>a A"
abbreviation "node_out_assn TY A \<equiv> bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a node_ws_assn TY A"

definition wexecute_node :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wsized_node \<Rightarrow> 'a node_ws \<Rightarrow> (bool \<times> int list \<times> 'a node_ws,ecost) nrest" where
  "wexecute_node TY H Ps np nd W = (case nd of (nk,no,ks,t,bi,outs,wd,bo) \<Rightarrow> doN {
     (_,todo) \<leftarrow> wflat_children TY nk ks;
     (ok,cs,m,z) \<leftarrow> wbsolve_kids TY H nk todo W;
     (ok,ls,m) \<leftarrow> wbex_finish TY Ps np (nk,no,bi,bo) (ok,cs,outs) m;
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

lemmas wexecute_node_kids[sepref_fr_rules] = wbsolve_kids_impl.refine[OF H_rule]
sepref_register "wexecute_node TYPE('l::len2) H" "wbsolve_kids TYPE('l::len2) H"

sepref_def wexecute_node_impl is "uncurry3 (PR_CONST (wexecute_node TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d
    *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wexecute_node_def by sepref

end

lemma node_cost:
  fixes C :: "(char list,nat) acost"
  assumes a: "l + 2*n + 1 \<le> t"
  shows "(l+n+1) *m Kflat_all + ((C + (8*n+5) *m Kbsolve) + (4*t) *m Kbfinish)
        \<le> C + t *m Kbexec"
proof -
  have u: "l+n+1 \<le> t" "8*n+5 \<le> t*8" "4*t \<le> t*4" using a by linarith+
  have D: "(l+n+1) *m Kflat_all + ((8*n+5) *m Kbsolve + (4*t) *m Kbfinish)
      \<le> t *m Kbexec"
    unfolding Kbexec_def costmult_add_distrib costmult_assoc
    by (intro acost_add_mono_nat costmult_mono_left u)
  show ?thesis using acost_add_mono_nat[OF acost_le_refl D, of C] by (simp add: add_ac)
qed

abbreviation "node_fail cfg \<equiv> \<lambda>w. wbws_fail cfg (fst w)"

definition node_calls where
  "node_calls cfg H Q C S req \<longleftrightarrow> (\<forall>i<length req. \<forall>vs m.
    sorted_wrt (<) vs \<longrightarrow> set vs = fst (req ! i) \<longrightarrow> Q i m \<longrightarrow>
    H vs (length vs) (snd (req ! i)) m \<le>
      SPECT (emb (\<lambda>(vs',ok,ls,w'). vs' = vs \<and>
        mround_result (ok,ls) = S (set vs) (snd (req ! i)) \<and>
        (if ok then Q (Suc i) w' else node_fail cfg w')) (lift_acost (C i))))"

context band_word_ram
begin

definition node_result where
  "node_result K cfg B p R res y \<longleftrightarrow> (case y of (ok,ls,m,z) \<Rightarrow>
    merge_result K cfg B p res (ok,ls,m) \<and> (ok \<longrightarrow> R z))"

lemma finish_extension:
  fixes C :: "(char list,nat) acost"
  assumes F: "f \<le> SPECT (emb (merge_result K cfg B p res) (lift_acost (t *m C)))"
    and safe: "R z \<or> res = NegCycle"
  shows "doN { (ok,ls,m) \<leftarrow> f; RETURN (ok,ls,m,z) } \<le>
    SPECT (emb (node_result K cfg B p R res) (lift_acost (t *m C)))"
proof -
  have E: "node_result K cfg B p R res (ok,ls,m,z)"
    if y: "merge_result K cfg B p res (ok,ls,m)" for ok ls m
  proof -
    have "ok \<Longrightarrow> res = Return ls" using y by (simp add: merge_result_def mround_result_def)
    then show ?thesis using safe y by (auto simp only: node_result_def prod.case mresult.distinct)
  qed
  show ?thesis
    apply (rule spec_moreK[OF spec_bindK[OF F, where b=0]])
    apply (simp only: split_paired_all prod.case)
    apply (rule spec_retK, rule E, assumption)
    by simp
qed

lemma node_children:
  assumes nd: "nsorted (RNode Ps ks t bi os v bo)"
    and fit: "length ks < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (C i)" and init: "Q 0 wm"
    and rec: "node_calls cfg H Q C S (kid_sets ks)"
  shows "wbsolve_kids TYPE('l) H (length ks) (wbsolve_rows ks) wm \<le>
    SPECT (emb (kid_result Q (node_fail cfg) S ks)
     (lift_acost (sum_list (map C [0..<length ks]) + (8*length ks+5) *m Kbsolve)))"
proof (rule kid_table[where Q=Q and cost_at=C, OF fit wf init])
  fix i m assume i: "i < length ks" and q: "Q i m"
  have s: "sorted_wrt (<) (fst (ks ! i))" using nd nth_mem[OF i] by (force simp: nsorted_def)
  have l: "i < length (kid_sets ks)" using i by simp
  have h: "set (fst (ks ! i)) = fst (kid_sets ks ! i)" using i by (simp add: case_prod_unfold)
  note R = rec[unfolded node_calls_def, rule_format, OF l s h q]
  show "H (fst (ks ! i)) (length (fst (ks ! i))) (snd (ks ! i)) m \<le>
       SPECT (emb (kid_post Q (node_fail cfg) S ks i) (lift_acost (C i)))"
    using R i by (simp only: nth_map case_prod_unfold snd_conv)
qed


theorem execute_table:
  fixes C :: "nat \<Rightarrow> (char list,nat) acost"
  assumes nd: "nsorted (RNode Ps ks t bi os v bo)"
    and law: "band_lawful edges c d (nabs (RNode Ps ks t bi os v bo))" and dom: "set Ps \<subseteq> V"
    and ans: "\<forall>(X,e)\<in>set (kid_sets ks). region_answer edges c X (sorted_list_of_set X) (S X e)"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
      "length ks < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)"
    and wf: "\<And>i. wfR2 (C i)" and init: "Q 0 wm"
    and rec: "node_calls cfg H Q C S (kid_sets ks)"
    and post: "\<And>m z. Q (length ks) (m,z) \<Longrightarrow> merge_memory K cfg B p m \<and> R z"
  defines "tree \<equiv> nabs (RNode Ps ks t bi os v bo)"
  assumes budget: "p + 16 * merge_ticks tree + mag cst + 5 * N + 4 \<le> B"
  shows "wexecute_node TYPE('l) H Ps (length Ps)
       (length ks,length os,map Some ks,t,bi,wb_outer_raw os,v,bo) wm \<le>
     SPECT (emb (node_result K cfg B p R (node_answer S tree))
      (lift_acost (sum_list (map C [0..<length ks]) + merge_ticks tree *m Kbexec)))"
proof -
  note L = merge_rows[OF nd law dom, folded tree_def]
  have Vfit: "length (fst z) < max_snat LENGTH('l)" if "z \<in> set ks" for z
  proof -
    have d: "distinct (fst z)" and x: "set (fst z) \<subseteq> {..<N}" using L(2,3) that
      by (auto simp: strict_sorted_iff)
    have "length (fst z) \<le> N" using card_mono[OF _ x] distinct_card[OF d] by simp
    then show ?thesis using fit(1,3) by linarith
  qed
  have A: "wflat_children TYPE('l) (length ks) (map Some ks) \<le> SPECT
    (emb (\<lambda>r. r = (length ks,wbsolve_rows ks))
      (lift_acost ((sum_list (map (length \<circ> fst) ks)+length ks+1) *m Kflat_all)))"
    using wflat_children_spec[OF fit(4) Vfit] by (simp add: wflat_kid_of_def comp_def)
  note kids = node_children[where Q=Q and C=C, OF nd fit(4) wf init rec]
  have finish: "doN {
     (ok',ls,m') \<leftarrow> wbex_finish TYPE('l) Ps (length Ps) (length ks,length os,bi,bo)
          (ok,cs,wb_outer_raw os) m;
     RETURN (ok',ls,m',z) } \<le>
    SPECT (emb (node_result K cfg B p R (node_answer S tree))
        (lift_acost ((4 * merge_ticks tree) *m Kbfinish)))"
    if y: "kid_result Q (node_fail cfg) S ks (ok,cs,m,z)" for ok cs m z
  proof -
    have y': "if ok then NegCycle \<notin> set (kid_answers S ks) \<and>
            cs = cp_children_of (wbsk_children ks (kid_answers S ks)) \<and> merge_memory K cfg B p m
        else NegCycle \<in> set (kid_answers S ks) \<and> cs = [] \<and> wbws_fail cfg m"
      using y post[of m z] unfolding kid_result_def prod.case fst_conv by (cases ok) simp_all
    have safe: "R z \<or> node_answer S tree = NegCycle"
      using y post[of m z] kid_answer_negative[where S=S and ks=ks and Ps=Ps and t=t and bi=bi and os=os and v=v and bo=bo]
      unfolding kid_result_def prod.case tree_def by (cases ok) auto
    note F = merge_finish[where S=S, OF nd law dom ans cfg fit(1-3,5) y' budget[unfolded tree_def], folded tree_def]
    show ?thesis by (rule finish_extension[where R=R and z=z, OF F safe])
  qed
  show ?thesis
    unfolding wexecute_node_def prod.case
    apply (rule spec_weaken[OF _ node_cost[OF L(6)]])
    apply (rule spec_bind[OF A], hypsubst, simp only: prod.case)
    apply (rule spec_bind[OF kids], simp only: split_paired_all prod.case)
    by (rule finish; assumption)
qed


theorem execute_node:
  fixes C :: "nat \<Rightarrow> (char list,nat) acost"
  assumes L: "sized_layout Ps tree x" and law: "band_lawful edges c d tree" and dom: "set Ps \<subseteq> V"
    and ans: "\<forall>(X,e)\<in>set (node_kids tree). region_answer edges c X (sorted_list_of_set X) (S X e)"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (C i)" and init: "Q 0 wm"
    and rec: "node_calls cfg H Q C S (node_kids tree)"
    and post: "\<And>m z. Q (length (node_kids tree)) (m,z) \<Longrightarrow> merge_memory K cfg B p m \<and> R z"
    and budget: "p + 16 * merge_ticks tree + mag cst + 5 * N + 4 \<le> B"
  shows "wexecute_node TYPE('l) H Ps (length Ps) x wm \<le>
     SPECT (emb (node_result K cfg B p R (node_answer S tree))
      (lift_acost (sum_list (map C [0..<length (node_kids tree)]) + merge_ticks tree *m Kbexec)))"
proof -
  obtain ks t bi os v bo where x: "x = (length ks,length os,map Some ks,t,bi,wb_outer_raw os,v,bo)"
    and nd: "nsorted (RNode Ps ks t bi os v bo)" and tree: "tree = nabs (RNode Ps ks t bi os v bo)"
    by (rule table_cases[OF L])
  have kids: "node_kids tree = kid_sets ks" and outer: "node_outer tree = outer_sets os"
    unfolding tree nabs_def by simp_all
  have bound: "length ks + length os \<le> merge_ticks tree"
    unfolding merge_ticks_def kids outer length_map distrib_left by linarith
  have counts: "length ks < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)"
    using bound budget fit(3) by linarith+
  show ?thesis
    unfolding kids length_map unfolding tree x
    apply (rule execute_table[where Q=Q and C=C and S=S, OF nd law[unfolded tree] dom
        ans[unfolded kids] cfg fit counts wf init rec[unfolded kids]])
    apply (rule post[unfolded kids length_map], assumption)
    by (rule budget[unfolded tree])
qed

lemmas execute_node_llvm = llvm_costed_refinement[OF
    wexecute_node_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] execute_node]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.execute_node_llvm
    band_word_ram.merge_rows band_word_ram.kid_table wfR2_Kbexec})
  then () else error "Oracle in the batched node executor"
\<close>
end
