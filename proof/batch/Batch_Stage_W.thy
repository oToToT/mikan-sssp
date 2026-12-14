section \<open>A complete pass on a bounded workspace\<close>
theory Batch_Stage_W
  imports Batch_Pass_W
begin

definition wapply_pass :: "'l::len2 itself \<Rightarrow> wseed_cfg \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool
    \<Rightarrow> nat \<Rightarrow> wexact_table \<Rightarrow> wcollected \<Rightarrow> wauxiliary \<Rightarrow> (wremoval,ecost) nrest" where
  "wapply_pass TY cfg N mass ok num table y aux = doN {
    ps \<leftarrow> mop_dempty (wpair_assn TY) TY;
    qs \<leftarrow> mop_dempty (wpair_assn TY) TY;
    (table,z) \<leftarrow> MIf ok (RETURN (table,(y,False,ps,qs),aux))
      (wremove TY cfg N mass num (table,(y,False,ps,qs),aux));
    wclear_targets TY num table;
    RETURN z }"

sepref_register "wapply_pass TYPE('l::len2)"
sepref_def wapply_pass_impl is "uncurry7 (PR_CONST (wapply_pass TYPE('l::len2)))"
  :: "(wseed_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
    *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wexact_table_assn TYPE('l))\<^sup>d
    *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (wauxiliary_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wremoval_assn TYPE('l)"
  unfolding PR_CONST_def wapply_pass_def by sepref_solver

definition Kstage :: "(char list,nat) acost" where
  "Kstage = Kadvance + Kexamine + Kouter_drop"

lemma wfR2_Kstage: "wfR2 Kstage"
  by (simp add: Kstage_def wfR2_Kadvance wfR2_Kexamine wfR2_Kouter_drop)

lemma stage_parts: "Kadvance \<le> Kstage" "Kexamine \<le> Kstage" "Kouter_drop \<le> Kstage"
  unfolding Kstage_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma stage_empty:
  "mop_dempty (wpair_assn TYPE('l::len2)) TYPE('l) \<le> SPECT
    (emb (\<lambda>r. r = []) (lift_acost (1 *m Kstage)))"
  by (rule spec_weaken[OF view_empty costmult_mono_right[OF acost_le_trans_nat[OF visit_parts(2)
      acost_le_trans_nat[OF advance_parts(1) stage_parts(1)]]]])

context nested_word_ram
begin

abbreviation "pass_rest X A \<equiv> grid_pass_rest X Gr.en A"
abbreviation "pass_cuts X A \<equiv> grid_pass_cuts X Gr.en A"
abbreviation "pass_end X A \<equiv> grid_pass_end X Gr.en A"
abbreviation "accepted X A \<equiv> grid_accepts X Gr.en A"
abbreviation "targets_num X A \<equiv> length (exact_targets X A)"
abbreviation "pass_limit A \<equiv> (2*seed_rate+77)*G.vol A+5"

definition pass_result where
  "pass_result n X A old t z \<longleftrightarrow>
    stop_ok (pass_rest X A) (pass_end X A) (snd (fst z)) \<and>
    (\<exists>ts. stored_history A (pass_cuts X A) ts (pass_rest X A) \<and>
      length ts \<le> targets_num X A \<and> collected n (pass_rest X A) (old@ts) (fst (fst z))) \<and>
    auxiliary_ok (t+18*G.vol A) (snd z)"

lemma aux_weaken:
  assumes "auxiliary_ok t aux" "t \<le> t'"
  shows "auxiliary_ok t' aux"
  using assms unfolding auxiliary_ok_def case_prod_unfold by (meson order_trans)

lemma pass_out:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and result: "step_ok tab n A old t i (grid_round X Gr.en A) x" and len: "i \<le> targets_num X A"
  shows "fst x = tab \<and> pass_result n X A old t (snd x)"
proof -
  note res = result[unfolded step_ok_def removal_ok_def]
  have time: "visit_clock A t i (grid_round X Gr.en A) \<le> t+18*G.vol A"
    using len target_list_size(2)[OF X inv A] spent_cap[of A "grid_round X Gr.en A"] by arith
  have ok: "auxiliary_ok (t+18*G.vol A) (snd (snd x))"
    by (rule aux_weaken[OF conjunct2[OF conjunct2[OF res]] time])
  show ?thesis using len res ok unfolding pass_result_def progress_ok_def case_prod_unfold
    by (meson order_trans)
qed

theorem apply_pass:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "enabled X" and tab: "filled_targets (exact_targets X A) table"
    and space: "length old + targets_num X A \<le> n"
    and st: "collected n A old y" and aux: "auxiliary_ok t aux"
    and clk: "t + 18*G.vol A < max_snat LENGTH('l)" and fit: "n < max_snat LENGTH('l)"
  shows "wapply_pass TYPE('l) (seed_cfg (G.vol X)) N mass (accepted X A) (targets_num X A) table y aux \<le>
    SPECT (emb (pass_result n X A old t) (lift_acost (pass_limit A *m Kstage)))"
proof -
  let ?zs = "exact_targets X A"
  let ?p = "(2*seed_rate+76)*G.vol A+1"
  let ?r = "(table,(y,False,[],[]),aux)"
  have tbl: "exact_table ?zs table" using tab unfolding filled_targets_def by blast
  have length: "length ?zs < max_snat LENGTH('l)" using space fit by arith
  note run = remove_bound[OF X inv A M tbl space st aux clk fit]
  have branch: "MIf (accepted X A) (RETURNT ?r) (removal_at TYPE('l) X (length ?zs) ?r) \<le>
    SPECT (emb (\<lambda>x. fst x = table \<and> pass_result n X A old t (snd x)) (lift_acost ((?p+1) *m Kadvance)))"
  proof (rule mif_K[OF _ _ advance_if])
    assume yes: "accepted X A"
    have res: "step_ok table n A old t 0 (grid_round X Gr.en A) ?r"
      using initial_step[where table=table and X=X, OF st aux] unfolding grid_round_def if_P[OF yes] by simp
    show "RETURNT ?r \<le> SPECT (emb (\<lambda>x. fst x = table \<and> pass_result n X A old t (snd x)) (lift_acost (?p *m Kadvance)))"
      by (rule spec_retK, rule pass_out[OF X inv A res zero_le])
  next
    assume no: "\<not> accepted X A"
    have eq: "run_targets X ?zs A = grid_round X Gr.en A" by (simp only: grid_round_def if_not_P[OF no])
    show "removal_at TYPE('l) X (length ?zs) ?r \<le>
       SPECT (emb (\<lambda>x. fst x = table \<and> pass_result n X A old t (snd x)) (lift_acost (?p *m Kadvance)))"
      by (rule spec_postK[OF run[unfolded eq]], rule pass_out[OF X inv A _ order_refl], assumption)
  qed
  note clear = spec_weaken[OF release_targets[OF tab length] costmult_mono_right[OF stage_parts(3)]]
  have lim: "1+(1+((?p+1)+(length ?zs + 1+0))) \<le> pass_limit A"
    using target_list_size(2)[OF X inv A] by (simp only: distrib_right; linarith)
  show ?thesis unfolding wapply_pass_def
    apply (rule spec_moreK[OF _ lim])
    apply (rule spec_bindK[OF stage_empty], hypsubst)+
    apply (rule spec_bindK[OF spec_weaken[OF branch costmult_mono_right[OF stage_parts(1)]]])
    subgoal premises p for _ _ x
      unfolding case_prod_unfold conjunct1[OF p(1)]
      by (rule spec_bindK[OF clear], rule spec_retK, rule conjunct2[OF p(1)])
    done
qed

lemmas apply_pass_llvm = llvm_costed_refinement[OF
  wapply_pass_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] apply_pass]

end
end
