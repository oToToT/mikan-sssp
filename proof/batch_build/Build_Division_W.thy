section \<open>A complete residual division on machine words\<close>
theory Build_Division_W
  imports Start_Walk_W
begin

definition wprepare_division :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> wflat_vertices \<Rightarrow> wrws
    \<Rightarrow> (nat list \<times> nat \<times> nat list \<times> wfrontier \<times> wrws,ecost) nrest" where
  "wprepare_division TY cfg xs W = (case cfg of ((_,_,(_,ms,_),_,_),_,_,_,d,_) \<Rightarrow> doN {
     (p,a,buff,W) \<leftarrow> wstart_walk TY ms xs W;
     RETURN (p,d,a,buff,W) })"

definition wfinish_division :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> wfrontier \<Rightarrow> (wsized_node,ecost) nrest" where
  "wfinish_division TY cfg buff = (case cfg of ((_,_,_,_,(_,_,_,s,g)),_,_,D,_,gridW) \<Rightarrow>
      wfinish_walk TY D s g gridW buff)"

definition wbuild_division :: "'l::len2 itself \<Rightarrow> wdivide" where
  "wbuild_division TY levels xs env = (case env of (cfg,W) \<Rightarrow> doN {
     (p,d,a,buff,W) \<leftarrow> wprepare_division TY cfg xs W;
     (buff,cfg,W) \<leftarrow> wwalk TY (p,d,a,levels,buff,cfg,W);
     nd \<leftarrow> wfinish_division TY cfg buff;
     RETURN (nd,cfg,W) })"

sepref_register "wprepare_division TYPE('l::len2)" "wfinish_division TYPE('l::len2)"
  "wbuild_division TYPE('l::len2)" "wwalk TYPE('l::len2)"
lemmas [sepref_fr_rules] = wwalk_refine

sepref_def wprepare_division_impl is "uncurry2 (PR_CONST (wprepare_division TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (wflat_vertices_assn TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a vs_assn TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a vs_assn TYPE('l) \<times>\<^sub>a wfrontier_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wprepare_division_def by sepref_solver

sepref_def wfinish_division_impl is "uncurry (PR_CONST (wfinish_division TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (wfrontier_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsized_node_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_division_def by sepref_solver

sepref_def wbuild_division_impl is "uncurry2 (PR_CONST (wbuild_division TYPE('l::len2)))"
  :: "(wdiv_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wflat_vertices_assn TYPE('l))\<^sup>k *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a seek_ws_assn TYPE('l)"
  unfolding PR_CONST_def wbuild_division_def by sepref_solver

definition Kbuild_division :: "(char list,nat) acost" where
  "Kbuild_division = Kshape0 + Kwalk + Kfinish_walk"

lemma wfR2_Kbuild_division: "wfR2 Kbuild_division"
  by (simp add: Kbuild_division_def wfR2_Kshape0 wfR2_Kwalk wfR2_Kfinish_walk)

lemma build_parts: "Kshape0 \<le> Kbuild_division" "Kwalk \<le> Kbuild_division" "Kfinish_walk \<le> Kbuild_division"
  unfolding Kbuild_division_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+


context band_ram
begin

abbreviation "build_memory X B \<equiv> walk_memory (G.vol X) (2^e_pass) B"
abbreviation "build_rate \<equiv> 2 * traversal_rate (8 * 2^e_pass) + 78"
abbreviation "build_price A \<equiv> build_rate * G.vol A + 47"
abbreviation "run_depth \<equiv> 8 * 2^e_pass"

theorem run_walk:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab" and C: "bconst B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and mem: "build_memory X B p env" and budget: "p + build_price A \<le> B"
  shows "wwalk TYPE('l) (sorted_list_of_set A,d,sorted_list_of_set A,run_depth,
        output_rows (traversal_size A) [] [],env) \<le>
    SPECT (emb (walk_result (traversal_size A) (traversal_kids X (2^e_pass) A) (traversal_sets X (2^e_pass) A)
        (build_memory X B) (p + build_price A)) (lift_acost (walk_limit (2^e_pass) A *m Kwalk)))"
proof -
  let ?t = "2^e_pass" and ?n = "traversal_size A"
  let ?price = "walk_price X ?t run_depth (A,d)"
  note P = subset_trans[OF A X]
  have call: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  have work: "split_memory B p (snd env)" using mem by (simp only: walk_memory_def; blast)
  have width: "?n < max_snat LENGTH('l)" by (rule buffer_fits[OF P C fit(1)])
  have space: "length [] + length (traversal_kids X ?t A) \<le> ?n"
      "length [] + length (traversal_sets X ?t A) \<le> ?n"
    using traversal_space[where depth_bits="?t", OF X inv A b] by (simp only: list.size; arith)+
  have price: "?price \<le> walk_limit ?t A" by (rule walk_limit[OF P call work])
  have wall: "walk_limit ?t A \<le> build_price A" by (simp only: distrib_right; linarith)
  have room: "p + ?price \<le> B" "p + ?price \<le> p + build_price A" using price wall budget by linarith+
  note run = walk_run[OF P subset_refl order_refl call C fit data(2,1) b width space room(1) mem, unfolded append_Nil]
  show ?thesis
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_postK[OF run])
    unfolding walk_result_def
    by (elim conjE, rule conjI, assumption, rule walk_memory_mono[OF _ room(2)], assumption)
qed

theorem build_division:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab" and C: "bconst B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and mem: "build_memory X B p env" and budget: "p + build_price A \<le> B"
  shows "wbuild_division TYPE('l) run_depth (remaining_array A) env \<le>
    SPECT (emb (\<lambda>z. canonical_node X A (fst z) \<and> build_memory X B (p+build_price A) (snd z))
      (lift_acost (build_price A *m Kbuild_division)))"
proof -
  let ?t = "2^e_pass"
  let ?cfg = "seek_cfg (G.vol X) (2^?t)"
  let ?out = "output_rows (traversal_size A) (traversal_kids X ?t A) (traversal_sets X ?t A)"
  obtain W where env: "env = (?cfg,W)" "split_memory B p W"
    using mem unfolding walk_memory_def by (metis prod.collapse)
  note P = subset_trans[OF A X]
  note start = spec_weaken[OF start_walk[OF P env(2) data(1) C fit(1)] costmult_mono_right[OF build_parts(1)]]
  note run = spec_weaken[OF run_walk[OF X inv A b data C fit mem budget, unfolded env(1)]
       costmult_mono_right[OF build_parts(2)]]
  note finish = spec_weaken[OF finish_walk[OF X inv A b C fit(1) buffer_fits[OF P C fit(1)]]
       costmult_mono_right[OF build_parts(3)]]
  have cost: "26 * G.vol A + 13 + (walk_limit ?t A + (52 * G.vol A + 18 + 0)) \<le> build_price A"
    by (simp only: distrib_right; linarith)
  show ?thesis unfolding wbuild_division_def env(1) prod.case wprepare_division_def
    apply (simp only: prod.case nres_acost_bind_assoc nres_bind_left_identity)
    apply (rule spec_moreK[OF _ cost])
    apply (rule spec_bindK[OF start], hypsubst)
    apply (simp only: prod.case nres_bind_left_identity)
    apply (rule spec_bindK[OF run])
    subgoal for unused x
    proof -
      assume x: "walk_result (traversal_size A) (traversal_kids X ?t A) (traversal_sets X ?t A)
        (build_memory X B) (p+build_price A) x"
      obtain W' where eq: "x = (?out,?cfg,W')" and ready: "build_memory X B (p+build_price A) (?cfg,W')"
        using x unfolding walk_result_def walk_memory_def by (metis fst_conv snd_conv prod.collapse)
      show ?thesis unfolding eq prod.case wfinish_division_def
        apply (rule spec_bindK[OF finish])
        apply (rule spec_retK)
        by (simp only: fst_conv snd_conv ready simp_thms)
    qed
    done
qed

lemmas build_division_llvm = llvm_costed_refinement[OF
   wbuild_division_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] build_division]

end

end
