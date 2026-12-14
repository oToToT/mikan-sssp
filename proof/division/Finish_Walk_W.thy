section \<open>The node consumed by the batched stopping test\<close>
theory Finish_Walk_W
  imports Cap_Slots
begin

definition wfinish_walk :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wfrontier
    \<Rightarrow> (wsized_node,ecost) nrest" where
  "wfinish_walk TY D s g gridW x = doN {
     y \<leftarrow> wtrim TY x;
     wnumber_walk TY D s g gridW y }"

sepref_register "wfinish_walk TYPE('l::len2)"
sepref_def wfinish_walk_impl is "uncurry4 (PR_CONST (wfinish_walk TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wfrontier_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsized_node_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_walk_def by sepref_solver

definition Kfinish_walk :: "(char list,nat) acost" where
  "Kfinish_walk = Ktrim + Knumber_walk"

lemma finish_walk_ops: "Ktrim \<le> Kfinish_walk" "Knumber_walk \<le> Kfinish_walk"
  unfolding Kfinish_walk_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kfinish_walk: "wfR2 Kfinish_walk" by (simp add: Kfinish_walk_def wfR2_Ktrim wfR2_Knumber_walk)

context grid_word_ram
begin

abbreviation "traversal_kids X depth_bits A \<equiv> walk_keys X depth_bits (8*depth_bits) (A,d)"
abbreviation "traversal_sets X depth_bits A \<equiv> walk_sets X depth_bits (8*depth_bits) (A,d) A"
abbreviation "traversal_size A \<equiv> 8 * G.vol A + 1"

lemma traversal_tables:
  assumes A: "A \<subseteq> V"
  shows "traversal_kids X depth_bits A = deep_children A (grid_plan X depth_bits A)"
    "traversal_sets X depth_bits A = pieces (cap_peel) (deep_exact A (grid_plan X depth_bits A))"
    "Suc (length (traversal_sets X depth_bits A)) = 2 * length (traversal_kids X depth_bits A)"
proof -
  let ?plan = "grid_plan X depth_bits A"
  show inner: "traversal_kids X depth_bits A = deep_children A ?plan" by (simp add: walk_keys_def)
  show outer: "traversal_sets X depth_bits A = pieces (cap_peel) (deep_exact A ?plan)"
    by (simp add: walk_sets_def)
  show "Suc (length (traversal_sets X depth_bits A)) = 2 * length (traversal_kids X depth_bits A)"
    unfolding inner outer piece_slots
    using list_all2_lengthD[OF deep_exact_in_children[where plan="?plan" and Q=A, OF subset_refl]] by simp
qed

lemma traversal_space:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
  shows "length (traversal_kids X depth_bits A) \<le> 4 * G.vol A + 1"
    "length (traversal_sets X depth_bits A) \<le> traversal_size A"
proof -
  note data = traversal_tables[where X=X and depth_bits=depth_bits, OF subset_trans[OF A X]]
  show k: "length (traversal_kids X depth_bits A) \<le> 4 * G.vol A + 1"
    using cap_child_count[where depth_bits=depth_bits, OF X inv A]
    unfolding data(1) vacant_def
    by (split if_splits; arith)
  show "length (traversal_sets X depth_bits A) \<le> traversal_size A" using data(3) k by arith
qed

lemma traversal_node:
  assumes A: "A \<subseteq> V"
  shows "cap_node X depth_bits A =
    Band_Node A (traversal_kids X depth_bits A) cap_skin (128*cap_shells)
      (number_cores 0 (traversal_sets X depth_bits A)) cap_peel (512*Gr.N0)"
  unfolding traversal_tables(1,2)[OF A] cap_node_def deep_band_node_def number_cores_exact by (rule refl)

theorem finish_walk:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and space: "traversal_size A < max_snat LENGTH('l)"
  shows "wfinish_walk TYPE('l) D cap_shells Gr.N0 cap_peel
      (output_rows n (traversal_kids X depth_bits A) (traversal_sets X depth_bits A)) \<le>
    SPECT (emb (sized_layout (sorted_list_of_set A) (cap_node X depth_bits A))
      (lift_acost ((52 * G.vol A + 18) *m Kfinish_walk)))"
proof -
  let ?ks = "traversal_kids X depth_bits A"
  let ?os = "traversal_sets X depth_bits A"
  let ?Ps = "sorted_list_of_set A"
  note dom = subset_trans[OF A X]
  note rows = traversal_tables[where X=X and depth_bits=depth_bits, OF dom]
  note bound = traversal_space[where depth_bits=depth_bits, OF X inv A]
  have ps: "sorted_wrt (<) ?Ps" "set ?Ps = A" by (simp_all add: strict_sorted_iff G.finite_sub[OF dom])
  have kids: "finite (fst z)" if "z \<in> set ?ks" for z
    by (rule finite_subset[OF deep_child_within[OF that[unfolded rows(1)]] G.finite_sub[OF dom]])
  have sets: "finite S" if s: "S \<in> set ?os" for S
  proof -
    obtain i where i: "i < length ?os" "S = ?os!i" using s unfolding in_set_conv_nth by blast
    have "S \<subseteq> A" using pieces_sub[OF i(1)[unfolded rows(2)]] unfolding i(2) rows(2) by simp
    then show ?thesis by (rule finite_subset[OF _ G.finite_sub[OF dom]])
  qed
  have lens: "length ?ks < max_snat LENGTH('l)" "length ?os < max_snat LENGTH('l)" using bound space by arith+
  note room = piece_fit[OF dom ps]
  have pos: "0 < cap_shells" using grid_counts_pos by simp
  note copy = spec_weaken[OF trim[OF lens] costmult_mono_right[OF finish_walk_ops(1)]]
  note num = spec_weaken[OF number_walk[OF ps(1) rows(3) kids sets lens(2) room(7,8,9,10) pos, unfolded ps(2)]
      costmult_mono_right[OF finish_walk_ops(2)]]
  show ?thesis unfolding wfinish_walk_def traversal_node[OF dom]
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF copy], hypsubst)
     apply (rule num; assumption)
    using bound by arith
qed

lemmas finish_walk_llvm = llvm_costed_refinement[OF
  wfinish_walk_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] finish_walk]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms finish_walk_llvm wtrim_llvm})
  then () else error "Oracle in residual node assembly"
\<close>

end
end
