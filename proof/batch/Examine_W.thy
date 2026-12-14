section \<open>Applying the stopping rule to the actual stored division\<close>
theory Examine_W
  imports Batch_Tolerate_W
begin

type_synonym wexamined = "bool \<times> wsized_node \<times> nat \<times> wexact_table"
abbreviation "wexamined_assn TY \<equiv>
  bool1_assn \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wexact_table_assn TY"

definition wexamine :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wsized_node \<Rightarrow> (wexamined,ecost) nrest" where
  "wexamine TY mass M tau fuel A nd = (case nd of (nk,no,ks,t,bi,os,w,bo) \<Rightarrow> doN {
    ((ks,os),num,C,table) \<leftarrow> wtable TY mass M fuel nk (ks,os);
    yes \<leftarrow> wtolerate TY tau M A C;
    RETURN (yes,(nk,no,ks,t,bi,os,w,bo),num,table) })"

sepref_register "wexamine TYPE('l::len2)"
sepref_def wexamine_impl is "uncurry5 (PR_CONST (wexamine TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wexamined_assn TYPE('l)"
  unfolding PR_CONST_def wexamine_def by sepref_solver

definition Kexamine :: "(char list,nat) acost" where
  "Kexamine = Kchoose + Kbatch_setup"

lemma wfR2_Kexamine: "wfR2 Kexamine" by (simp add: Kexamine_def wfR2_Kchoose wfR2_Kbatch_setup)
lemma examine_parts: "Kchoose \<le> Kexamine" "Kbatch_setup \<le> Kexamine"
  unfolding Kexamine_def by (rule acost_le_add_nat, rule acost_le_add_left)

definition filled_targets where
  "filled_targets zs tab \<longleftrightarrow> exact_table zs tab \<and> (\<exists>n ts. length zs = length ts \<and> tab = exact_cells n ts)"

lemma release_targets:
  assumes t: "filled_targets zs tab" and len: "length zs < max_snat LENGTH('l::len2)"
  shows "wclear_targets TYPE('l) (length zs) tab \<le>
    SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length zs+1) *m Kouter_drop)))"
proof -
  obtain n ts where eq: "length zs = length ts" "tab = exact_cells n ts" using t unfolding filled_targets_def by blast
  show ?thesis unfolding eq by (rule clear_targets[OF len[unfolded eq]])
qed

context grid_word_ram
begin

definition examined :: "nat set \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> wsized_node \<Rightarrow> wexamined \<Rightarrow> bool" where
  "examined X e A nd result \<longleftrightarrow> (case result of (ok,y,num,tab) \<Rightarrow>
     ok = grid_accepts X e A \<and> y = nd \<and> num = length (grid_targets X (2^e) A) \<and>
       filled_targets (grid_targets X (2^e) A) tab)"

theorem examine:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and nd: "at_division Ps X (2^e) A x"
  shows "wexamine TYPE('l) mass (G.vol X) (2^e) (2^(2^e)) (G.vol A) x \<le>
    SPECT (emb (examined X e A x) (lift_acost ((84*G.vol A+26) *m Kexamine)))"
proof -
  obtain ks t bi os v bo where x: "x = (length ks,length os,ks,t,bi,os,v,bo)"
    and full: "wnode_full (ks,t,bi,os,v,bo)" and sort: "nsorted (wnab Ps (ks,t,bi,os,v,bo))"
    and data: "nabs (wnab Ps (ks,t,bi,os,v,bo)) = cap_node X (2^e) A"
    by (rule layout_cases[OF nd])
  let ?rs = "node_candidates (ks,os)"
  note rs = node_division_rows[OF subset_trans[OF A X] full sort data]
  have f: "H < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)" using cube_fit(1)[OF word(1)]
    shape_cube_fit(2)[OF word(1)] by arith+
  note tb = spec_weaken[OF batch_table_credits[OF X inv A rs(1,2) mass_len bounds(1) f(1),
    unfolded candidate_count] costmult_mono_right[OF examine_parts(1)]]
  have tab: "filled_targets (grid_targets X (2^e) A) (filled_table X (2^e) ?rs)"
    unfolding filled_targets_def
    apply (intro conjI supplied_targets(1)[OF rs(2)])
    apply (rule exI[of _ "length ?rs"], rule exI[of _ "target_rows X (2^e) ?rs"])
    by (simp only: table_targets[OF rs(2), symmetric] length_map simp_thms)
  have tau: "(2::nat)^e \<noteq> 0" by simp
  note test = spec_weaken[OF tolerate_bound[OF f(2) tau] costmult_mono_right[OF examine_parts(2)]]
  have eq: "84*G.vol A+26 = 84*G.vol A+21+(5+0)" by arith
  show ?thesis unfolding wexamine_def x prod.case eq
    apply (rule spec_bindK[OF tb], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF test], hypsubst)
    by (rule spec_retK, simp only: examined_def prod.case tab[unfolded candidate_count] simp_thms)
qed

lemmas examine_llvm = llvm_costed_refinement[OF
   wexamine_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] examine]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms examine_llvm wdispose_sized_llvm release_targets wfR2_Kexamine})
  then () else error "Oracle in target selection or disposal"
\<close>

end
end
