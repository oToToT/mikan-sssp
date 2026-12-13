section \<open>One recursive node with an owned workspace\<close>
theory Run_Node_W
  imports "Mikan_Node_Schedule.Resolve_W"
begin

hide_const (open) Correctness.cost

type_synonym 'a node_ws = "wmp_csr \<times> wlayer_ws \<times> 'a"
type_synonym 'a node_reply = "bool \<times> int list \<times> 'a node_ws"
abbreviation "node_ws_assn TY A \<equiv> wmp_csr_assn TY \<times>\<^sub>a wlayer_ws_assn TY \<times>\<^sub>a A"
abbreviation "node_out_assn TY A \<equiv> bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a node_ws_assn TY A"

definition wexecute_node :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wsized_node \<Rightarrow> wextra \<Rightarrow> 'a node_ws \<Rightarrow> ('a node_reply,ecost) nrest" where
  "wexecute_node TY H vs n x extra_arg env = doN {
     (todo,nk,restRows) \<leftarrow> wopen_schedule TY x extra_arg;
     (ok,cs,gr,W,state) \<leftarrow> wbsolve_kids TY H nk todo env;
     (ok,ls,W) \<leftarrow> wresolve TY gr vs n (nk,restRows) (ok,cs,W);
     RETURN (ok,ls,gr,W,state) }"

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

sepref_def wexecute_node_impl is "uncurry4 (PR_CONST (wexecute_node TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d
    *\<^sub>a (wextra_assn TYPE('l))\<^sup>d *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wexecute_node_def by sepref

end

definition Krun_node :: "(char list,nat) acost" where
  "Krun_node = Kopen_schedule + Kbsolve + Kresolve"
lemma run_node_parts:
  "Kopen_schedule \<le> Krun_node" "Kbsolve \<le> Krun_node" "Kresolve \<le> Krun_node"
  unfolding Krun_node_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Krun_node: "wfR2 Krun_node"
  by (simp add: Krun_node_def wfR2_Kopen_schedule wfR2_Kbsolve wfR2_Kresolve)

abbreviation "child_call_post Q F S i K e \<equiv>
  \<lambda>(vs,ok,ls,w). vs=sorted_list_of_set K \<and> mround_result (ok,ls) = S K e \<and>
     (if ok then Q (Suc i) w else F w)"

definition node_calls where
  "node_calls H Q F C S req \<longleftrightarrow> (\<forall>i<length req. \<forall>w. Q i w \<longrightarrow>
      (let K=fst (req!i); e=snd (req!i); vs=sorted_list_of_set K in
      H vs (length vs) e w \<le> SPECT (emb (child_call_post Q F S i K e) (lift_acost (C i)))))"

abbreviation "call_cost C ks \<equiv> sum_list (map C [0..<length ks])"

definition node_memory where
  "node_memory N gr R env \<longleftrightarrow> (case env of (g,W,z) \<Rightarrow> g=gr \<and> layer_clear N W \<and> R z)"

definition node_reply where
  "node_reply N gr R res y \<longleftrightarrow> (case y of (ok,ls,env) \<Rightarrow>
    mround_result (ok,ls) = res \<and> node_memory N gr R env)"

lemma calls_at:
  assumes "node_calls H Q F C S req" "i<length req" "Q i wm" "req!i=(K,e)"
  shows "H (sorted_list_of_set K) (length (sorted_list_of_set K)) e wm \<le>
     SPECT (emb (child_call_post Q F S i K e) (lift_acost (C i)))"
  using assms(1)[unfolded node_calls_def, rule_format, OF assms(2,3)] by (simp only: assms(4) Let_def prod.sel)

context node_schedule
begin

abbreviation "child_requests \<equiv> node_kids nd"
abbreviation "child_rows \<equiv> ordered_kids child_requests"

lemma run_children:
  assumes fit: "units < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (C i)" and init: "Q 0 env"
    and rec: "node_calls H Q F C S child_requests"
  shows "wbsolve_kids TYPE('l) H (length child_requests) (wbsolve_rows child_rows) env \<le>
     SPECT (emb (kid_result Q F S child_rows)
       (lift_acost (call_cost C child_requests + (8*length child_requests+5) *m Kbsolve)))"
proof -
  have n: "length child_rows < max_snat LENGTH('l)" using sizes(2) fit by simp
  show ?thesis
  proof (rule kid_table[where Q=Q and cost_at=C, OF n wf init, unfolded length_map])
    fix i w assume i: "i<length child_requests" and w: "Q i w"
    obtain K e where E: "child_requests!i=(K,e)" by (cases "child_requests!i")
    have f: "finite K" using kids_finite[OF nth_mem[OF i]] by (simp add: E)
    show "H (fst (child_rows!i)) (length (fst (child_rows!i))) (snd (child_rows!i)) w \<le>
        SPECT (emb (kid_post Q F S child_rows i) (lift_acost (C i)))"
      using calls_at[OF rec i w E] by (simp only: nth_map[OF i] E prod.case prod.sel set_sorted_list_of_set[OF f])
  qed
qed


lemma finish_children:
  assumes y: "kid_result Q F S child_rows (ok,cs,gr,W,z)"
    and post: "\<And>w. Q (length child_requests) w \<or> F w \<Longrightarrow> node_memory N join_graph R w"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "doN { (ok,ls,W) \<leftarrow> wresolve TYPE('l) gr primary_vertices (length primary_vertices)
        (plan_code nd extra) (ok,cs,W); RETURN (ok,ls,gr,W,z) } \<le>
     SPECT (emb (node_reply N join_graph R answer) (lift_acost ((2053*units) *m Kresolve)))"
proof -
  have cond: "if ok then passed \<and> cs=cp_children_of table else \<not>passed \<and> cs=[]"
     and p: "Q (length child_requests) (gr,W,z) \<or> F (gr,W,z)"
    using y unfolding kid_result_def prod.case length_map by (cases ok; auto)+
  have g: "gr=join_graph" and mem: "layer_clear N W" and r: "R z"
    using post[OF p] unfolding node_memory_def prod.case by blast+
  note run = resolve_bound[OF cond mem fit room]
  show ?thesis unfolding g
    apply (rule spec_bindK[OF run, where b=0, unfolded add_0_right])
    apply (simp only: split_paired_all prod.case levels_reply_def)
    by (rule spec_retK) (simp add: node_reply_def node_memory_def r)
qed

lemma node_allowance:
  fixes T :: "(char list,nat) acost"
  shows "(6*units) *m Kopen_schedule +
        ((T + (8*length child_requests+5) *m Kbsolve) + (2053*units) *m Kresolve)
        \<le> T + (2072*units) *m Krun_node"
proof -
  have h: "6*units+(8*length child_requests+5)+2053*units \<le> 2072*units" using sizes(1,2) by linarith
  have A: "(6*units) *m Kopen_schedule + (8*length child_requests+5) *m Kbsolve + (2053*units) *m Kresolve
        \<le> (2072*units) *m Krun_node"
    by (rule acost_le_trans_nat[OF _ costmult_mono_left[OF h]],
      unfold costmult_add_left[of "6*units" _] costmult_add_left[of "6*units+(8*length child_requests+5)" _],
      intro acost_add_mono_nat costmult_mono_right run_node_parts)
  show ?thesis using acost_add_mono_nat[OF acost_le_refl A, of T] by (simp add: add_ac)
qed

theorem execute_node_bound:
  assumes x: "sized_node primary_vertices nd x"
    and wf: "\<And>i. wfR2 (C i)" and init: "Q 0 env"
    and rec: "node_calls H Q F C S child_requests"
    and post: "\<And>w. Q (length child_requests) w \<or> F w \<Longrightarrow> node_memory N join_graph R w"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "wexecute_node TYPE('l) H primary_vertices (length primary_vertices) x (extra_code extra) env \<le>
     SPECT (emb (node_reply N join_graph R answer)
       (lift_acost (call_cost C child_requests + (2072*units) *m Krun_node)))"
proof -
  note sz = fit_units[OF room fit(2)]
  note pack = open_schedule_bound[OF x sz]
  note kids = run_children[OF sz wf init rec]
  show ?thesis unfolding wexecute_node_def
    apply (rule spec_weaken[OF _ node_allowance])
    apply (rule spec_bind[OF pack], hypsubst, simp only: prod.case)
    apply (rule spec_bind[OF kids])
    apply (simp only: split_paired_all prod.case)
    by (rule finish_children[OF _ post fit room], assumption)
qed

lemmas wexecute_node_llvm =
  llvm_costed_refinement[OF wexecute_node_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF _ execute_node_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wexecute_node_llvm}) then () else error "Oracle in node callbacks"
\<close>

end
end
