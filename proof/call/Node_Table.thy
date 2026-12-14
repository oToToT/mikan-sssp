section \<open>Recovering the exact mathematical layout\<close>
theory Node_Table
  imports Child_Loop_W Flat_Table_W
begin

hide_const (open) Correctness.cost

abbreviation "wb_outer_raw os \<equiv> map (\<lambda>z. Some (wbout_tag (fst z),snd z)) os"

lemma wnab_full_recover:
  assumes full: "wnode_full nd" and decode: "wnab Ps nd = RNode Ps ks t bi os w bo"
  shows "nd = (map Some ks,t,bi,map (\<lambda>(z,vs). Some ((case z of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j),vs)) os,w,bo)"
proof -
  obtain ks' t' bi' os' w' bo' where N: "nd = (ks',t',bi',os',w',bo')" by (rule split6)
  note K = wnode_full_tables[OF full[unfolded N]]
  have D: "map the ks' = ks" "t' = t" "bi' = bi" "w' = w" "bo' = bo"
    "map (\<lambda>z. (tagab (fst (the z)), snd (the z))) os' = os"
    using decode unfolding N wnab_def prod.case by simp_all
  have tag: "(case tagab c of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j) = c" for c
    by (cases c) (simp_all add: tagab_def)
  have K': "ks' = map Some ks" unfolding D(1)[symmetric] map_map by (rule K(1))
  have "map (\<lambda>(z,vs). Some ((case z of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j),vs)) os = map (Some \<circ> the) os'"
    unfolding D(6)[symmetric] by (simp add: map_map comp_def tag)
  then show ?thesis unfolding N using K(2) K' D(2-5) by simp
qed

abbreviation "kid_sets ks \<equiv> map (\<lambda>(vs,e). (set vs,e)) ks"
abbreviation "outer_sets os \<equiv> map (\<lambda>(q,vs). (q,set vs)) os"

lemma table_cases:
  assumes L: "sized_node Ps tree x"
  obtains ks t bi os v bo where
    "x = (length ks,length os,map Some ks,t,bi,wb_outer_raw os,v,bo)"
    "nsorted (RNode Ps ks t bi os v bo)"
    "tree = nabs (RNode Ps ks t bi os v bo)"
proof -
  obtain cs t bi ds v bo where x: "x = (length cs,length ds,cs,t,bi,ds,v,bo)"
    and F: "wnode_full (cs,t,bi,ds,v,bo)" and S: "nsorted (wnab Ps (cs,t,bi,ds,v,bo))"
    and T: "nabs (wnab Ps (cs,t,bi,ds,v,bo)) = tree" by (rule layout_cases[OF L])
  obtain ks os where D: "wnab Ps (cs,t,bi,ds,v,bo) = RNode Ps ks t bi os v bo"
    by (simp add: wnab_def)
  have eq: "(cs,t,bi,ds,v,bo) = (map Some ks,t,bi,wb_outer_raw os,v,bo)"
    using wnab_full_recover[OF F D] by (simp add: wbout_tag_def case_prod_unfold)
  show thesis by (rule that[where ks=ks and t=t and bi=bi and os=os and v=v and bo=bo]) (use S T D eq x in simp_all)
qed

abbreviation "node_code ks t bi os w bo \<equiv>
  (length ks,length os,map Some (ordered_kids ks),t,bi,wb_outer_raw (sorted_rows os),w,bo)"

lemma code_of_node:
  assumes L: "sized_node Ps (Band_Node P ks t bi os w bo) x"
  shows "x = node_code ks t bi os w bo"
proof -
  obtain cs y a rows v b where C: "x = (length cs,length rows,map Some cs,y,a,wb_outer_raw rows,v,b)"
    and S: "nsorted (RNode Ps cs y a rows v b)"
    and T: "Band_Node P ks t bi os w bo = nabs (RNode Ps cs y a rows v b)"
    by (rule table_cases[OF L])
  have fields: "ks=kid_sets cs" "os=outer_sets rows" "t=y" "bi=a" "w=v" "bo=b"
    using T by (simp_all add: nabs_def)
  have kids: "ordered_kids (kid_sets cs) = cs" and out: "sorted_rows (outer_sets rows) = rows"
    unfolding map_map by (rule map_idI, use S in \<open>auto simp: comp_def nsorted_def case_prod_unfold sorted_set_list\<close>)+
  show ?thesis unfolding fields C kids out by simp
qed

lemma supplied_node:
  assumes "sized_node Ps nd x"
  shows "x = node_code (node_kids nd) (pad_width nd) (inner_limit nd)
      (node_outer nd) (band_width nd) (outer_limit nd)"
  using assms by (cases nd) (auto simp only: band_node.sel intro: code_of_node)

lemmas kid_table_llvm =
  llvm_costed_refinement[OF wbsolve_kids_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF _ kid_table]

lemmas wflat_children_llvm =
  llvm_costed_refinement[OF wflat_children_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wflat_children_spec]

lemmas wflat_outer_llvm =
  llvm_costed_refinement[OF wflat_outer_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wflat_outer_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms kid_table_llvm wflat_children_llvm wflat_outer_llvm})
  then () else error "Oracle in child table preparation or traversal"
\<close>
end
