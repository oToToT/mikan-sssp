section \<open>The three exits from one division\<close>
theory Batch_Resolve_W
  imports Batch_Outcome_W
begin

type_synonym wresolved = "wflat_vertices \<times> woutcome"
abbreviation "wresolved_assn TY \<equiv> wflat_vertices_assn TY \<times>\<^sub>a woutcome_assn TY"

definition wresolve :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
  wflat_vertices \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> wsized_node \<Rightarrow> wstop \<Rightarrow>
  nat list \<Rightarrow> nat list \<Rightarrow> (wresolved,ecost) nrest" where
  "wresolve TY mass D d g h hs vs ua T ok x s pa qa = (case vs of (np,Ps) \<Rightarrow>
    case s of (heavy,pts,qts) \<Rightarrow> MIf ok (doN {
      wforget pts;
      wforget qts;
      RETURN ((np,Ps),False,x,pa,qa) })
    (doN {
      wdispose_sized TY x;
      (nu,Us) \<leftarrow> wsurvivors TY Ps np ua;
      mop_free Ps;
      z \<leftarrow> woutcome TY mass D d g h hs Us nu T (heavy,pts,qts) pa qa;
      RETURN ((nu,Us),z) }))"

sepref_register "wresolve TYPE('l::len2)"

sepref_def wresolve_impl is "uncurry13 (PR_CONST (wresolve TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wflat_vertices_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d *\<^sub>a (wstop_assn TYPE('l))\<^sup>d
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>d *\<^sub>a (cpnat_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wresolved_assn TYPE('l)"
  unfolding PR_CONST_def wresolve_def by sepref_solver


definition Kresolve :: "(char list,nat) acost" where "Kresolve = Kouter_drop + Ksurvivors + Koutcome"

lemma wfR2_Kresolve: "wfR2 Kresolve"
  unfolding Kresolve_def by (intro wfR2_add wfR2_Kouter_drop wfR2_Ksurvivors wfR2_Koutcome)

lemma resolve_parts: "Kouter_drop \<le> Kresolve" "Ksurvivors \<le> Kresolve" "Koutcome \<le> Kresolve"
  unfolding Kresolve_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

context band_ram
begin

abbreviation "continuation X A \<equiv> next_division X (2^e_pass) (batch_search X e_pass) A"
abbreviation "remaining_array U \<equiv> (card U,sorted_list_of_set U)"
abbreviation "resolve_limit A \<equiv> 330 * G.vol A + 289"

definition pass_node where
  "pass_node X A = (case pass_end X e_pass A of
      None \<Rightarrow> residual_band_node X (2^e_pass) (after_pass X A)
    | Some S \<Rightarrow> seed_node (after_pass X A) S)"

definition resolved_ok where
  "resolved_ok X A y \<longleftrightarrow> (case y of (vs,retry,x,pa,qa) \<Rightarrow>
    vs = remaining_array (after_pass X A) \<and> zeroed pa \<and> zeroed qa \<and>
    (if retry then continuation X A = Some (after_pass X A) \<and> x = (0,0,vacant_node)
     else continuation X A = None \<and> sized_layout (snd vs) (pass_node X A) x))"

lemma continuation_eq:
  "continuation X A = (if accepts X e_pass A \<or> pass_end X e_pass A \<noteq> None then None
    else Some (after_pass X A))"
  by (auto simp: next_division_def batch_round_def Let_def split: prod.splits)

lemma acceptance:
  assumes ok: "accepts X e_pass A" and nd: "at_division Ps X A x"
    and ps: "sorted_wrt (<) Ps" "set Ps = A" and scratch: "zeroed pa" "zeroed qa"
  shows "resolved_ok X A ((length Ps,Ps),False,x,pa,qa)"
proof -
  have eq: "sorted_list_of_set A = Ps" "length Ps = card A"
    using sorted_set_list[OF ps(1)] ps(2) by auto
  show ?thesis using scratch nd
    by (simp add: resolved_ok_def continuation_eq pass_node_def batch_round_def ok eq)
qed

lemma rejection:
  assumes ok: "\<not> accepts X e_pass A"
    and out: "outcome_ok (sorted_list_of_set (after_pass X A)) (after_pass X A) (pass_end X e_pass A) z"
  shows "resolved_ok X A (remaining_array (after_pass X A),z)"
  using out unfolding outcome_ok_def resolved_ok_def case_prod_unfold
  by (cases "pass_end X e_pass A") (auto simp: continuation_eq ok pass_node_def split: if_splits)

abbreviation "resolve_at TY Ps ua X A \<equiv> wresolve TY mass D d B.bG B.bH B.hS (length Ps,Ps) ua
    (G.vol (after_pass X A)) (accepts X e_pass A)"

theorem resolve_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e_pass"
    and ps: "sorted_wrt (<) Ps" "set Ps = A" and nd: "at_division Ps X A x"
    and U: "after_pass X A \<subseteq> A" and mask: "wide_mask (after_pass X A) ua"
    and stop: "stop_ok (after_pass X A) (pass_end X e_pass A) s"
    and m: "length mass = N" and scratch: "zeroed pa" "zeroed qa"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
      "8*G.vol A+2 < max_snat LENGTH('l)"
  shows "resolve_at TYPE('l) Ps ua X A x s pa qa \<le>
    SPECT (emb (resolved_ok X A) (lift_acost (resolve_limit A *m Kresolve)))"
proof -
  let ?U = "after_pass X A"
  let ?Us = "sorted_list_of_set ?U"
  note AV = subset_trans[OF A X]
  have fin: "finite ?U" by (rule G.finite_sub[OF subset_trans[OF U AV]])
  have us: "sorted_wrt (<) ?Us" "set ?Us = ?U" using fin by (simp_all add: strict_sorted_iff)
  have small: "2*G.vol A+1 < max_snat LENGTH('l)" using fit(2) by arith
  note clean = spec_weaken[OF discard_division[OF X inv A nd fit(2)] costmult_mono_right[OF resolve_parts(1)]]
  note live = spec_weaken[OF survivors_bound[OF AV U ps mask small] costmult_mono_right[OF resolve_parts(2)]]
  note big = batch_round_post(2)[OF X inv A M e]
  note end0 = outcome_bound[OF X subset_trans[OF U A] big us stop m scratch C fit(1)]
  note last = spec_weaken[OF end0[unfolded length_sorted_list_of_set] costmult_mono_right[OF resolve_parts(3)]]
  have cmp: "cost ''if'' 1 \<le> Kresolve"
    by (rule acost_le_trans_nat[OF acost_le_add_left_trans[OF Kshape0_parts(13)] resolve_parts(3)])
  have le: "(12*G.vol A+4 + (2*G.vol A+3 + ((316 * G.vol ?U+280+1)+0)))+1 \<le> resolve_limit A"
    using G.vol_mono[OF U AV] by arith
  obtain heavy pts qts where s: "s = (heavy,pts,qts)" by (cases s) auto
  show ?thesis unfolding wresolve_def s prod.case
    apply (rule spec_moreK[OF _ le])
    apply (rule mif_K[OF _ _ cmp])
    subgoal premises ok
    proof -
      show ?thesis unfolding prod.case wforget_ret nres_bind_left_identity
        by (rule spec_retK, rule acceptance[OF ok nd ps scratch])
    qed
    subgoal premises no
      apply (rule spec_bindK[OF clean])
      apply (rule spec_bindK[OF live], hypsubst)
      unfolding prod.case mop_free_def nres_bind_left_identity
      apply (rule spec_bindK[OF last[unfolded s]], assumption)
      by (rule spec_retK, rule rejection[OF no], assumption)
    done
qed

lemmas wresolve_llvm =
  llvm_costed_refinement[OF wresolve_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] resolve_bound]

end

end
