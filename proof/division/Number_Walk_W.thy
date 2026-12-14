section \<open>Numbering all completed divisions, including discarded ones\<close>
theory Number_Walk_W
  imports Trim_W
begin

definition wnumber_walk :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wfrontier
    \<Rightarrow> (wsized_node,ecost) nrest" where
  "wnumber_walk TY D s g gridW x = (case x of (nk,no,ks,os) \<Rightarrow> doN {
     (nk,os) \<leftarrow> wnumber TY nk os;
     ASSERT (0 < s \<and> 512 < max_snat LENGTH('l));
     z \<leftarrow> SPECc2 ''udiv'' (div) D s;
     t \<leftarrow> wsuc TY z;
     ASSERT (128*s < max_snat LENGTH('l) \<and> 512*g < max_snat LENGTH('l));
     bi \<leftarrow> SPECc2 ''mul'' (*) 128 s;
     bo \<leftarrow> SPECc2 ''mul'' (*) 512 g;
     RETURN (nk,no,ks,t,bi,os,gridW,bo) })"

sepref_register "wnumber_walk TYPE('l::len2)"
sepref_def wnumber_walk_impl is "uncurry4 (PR_CONST (wnumber_walk TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wfrontier_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsized_node_assn TYPE('l)"
  unfolding PR_CONST_def wnumber_walk_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Knumber_walk :: "(char list,nat) acost" where
  "Knumber_walk = Knumber + cost ''udiv'' 1 + cost ''add'' 1 + cost ''mul'' 1"

lemma number_walk_ops: "Knumber \<le> Knumber_walk" "cost ''udiv'' 1 \<le> Knumber_walk"
    "cost ''add'' 1 \<le> Knumber_walk" "cost ''mul'' 1 \<le> Knumber_walk"
  unfolding Knumber_walk_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Knumber_walk: "wfR2 Knumber_walk" by (simp add: Knumber_walk_def wfR2_Knumber)

lemma number_cores_length[simp]: "length (number_cores i xs) = length xs"
  by (induction i xs rule: number_cores.induct) simp_all

lemma numbered_layout:
  assumes ps: "sorted_wrt (<) Ps" and len: "Suc (length os) = 2 * length ks"
    and kids: "\<And>z. z \<in> set ks \<Longrightarrow> finite (fst z)" and sets: "\<And>S. S \<in> set os \<Longrightarrow> finite S"
  shows "sized_layout Ps (Band_Node (set Ps) ks t bi (number_cores 0 os) w bo)
    (length ks,length os,map Some (ordered_kids ks),t,bi,
       map Some (core_prefix 0 (length ks) (map sorted_list_of_set os)),w,bo)"
proof -
  let ?xs = "map sorted_list_of_set os"
  let ?rows = "core_prefix 0 (length ks) ?xs"
  let ?nd = "(map Some (ordered_kids ks),t,bi,map Some ?rows,w,bo)"
  have dec: "map (\<lambda>(vs,e). (set vs,e)) (ordered_kids ks) = ks"
    unfolding map_map by (rule map_idI) (simp add: case_prod_unfold kids)
  have seq: "map set ?xs = os" unfolding map_map by (rule map_idI) (simp add: sets)
  have l: "length ?xs \<le> 2 * length ks" using len by simp
  have out: "map outer_decode (map Some ?rows) = number_cores 0 os"
    by (simp only: wnumber_result[OF l] seq)
  have a: "\<forall>z\<in>set (ordered_kids ks). sorted_wrt (<) (fst z)"
    by (auto simp: strict_sorted_iff split: prod.splits)
  have b: "\<forall>vs\<in>set ?xs. sorted_wrt (<) vs" by (auto simp: strict_sorted_iff)
  have c: "\<forall>z\<in>set ?rows. sorted_wrt (<) (snd z)"
    using b arg_cong[OF core_values[of 0 "length ks" ?xs], of set] by force
  have sorted: "nsorted (wnab Ps ?nd)" using a c ps by (simp add: wnab_def nsorted_def)
  have abs: "nabs (wnab Ps ?nd) = Band_Node (set Ps) ks t bi (number_cores 0 os) w bo"
    unfolding wnab_def prod.case nabs_def rnode.case
    using dec out by (simp add: outer_decode_def comp_def)
  show ?thesis unfolding sized_node_def prod.case
    by (intro conjI sorted abs) (auto simp: wnode_full_def)
qed

lemma number_walk:
  assumes ps: "sorted_wrt (<) Ps" and len: "Suc (length os) = 2 * length ks"
    and kids: "\<And>z. z \<in> set ks \<Longrightarrow> finite (fst z)" and sets: "\<And>S. S \<in> set os \<Longrightarrow> finite S"
    and fit: "length os < max_snat LENGTH('l::len2)" "512 < max_snat LENGTH('l)"
      "128*s < max_snat LENGTH('l)" "512*g < max_snat LENGTH('l)" "D div s + 1 < max_snat LENGTH('l)"
    and pos: "0 < s"
  shows "wnumber_walk TYPE('l) D s g w (full_frontier ks os) \<le>
    SPECT (emb (sized_layout Ps (Band_Node (set Ps) ks (Suc (D div s)) (128*s) (number_cores 0 os) w (512*g)))
      (lift_acost ((length ks + 5) *m Knumber_walk)))"
proof -
  let ?xs = "map sorted_list_of_set os"
  have l: "2 * length ks \<le> Suc (length ?xs)" "2 < max_snat LENGTH('l)" "length ?xs < max_snat LENGTH('l)"
    using fit(1,2) len by (simp only: length_map; arith)+
  have eq: "ordered_outer os = map (Pair 0) ?xs" by (simp only: map_map comp_def)
  note num = spec_weaken[OF wnumber_prefix[OF l] costmult_mono_right[OF number_walk_ops(1)]]
  note add = wsuc_simr[OF fit(5) number_walk_ops(3), unfolded simr_def tick_simps]
  show ?thesis unfolding wnumber_walk_def full_frontier_def prod.case eq
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF num], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_assertK[OF conjI[OF pos fit(2)]])
     apply (rule spec_bindK[OF specc2_K[OF number_walk_ops(2)]], hypsubst)
     apply (rule spec_bindK[OF add], hypsubst)
     apply (rule spec_assertK[OF conjI[OF fit(3,4)]])
     apply (rule spec_bindK[OF specc2_K[OF number_walk_ops(4)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF number_walk_ops(4)]], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (rule numbered_layout[OF ps len kids sets]; assumption)
    by simp
qed

end
