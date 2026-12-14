section \<open>A minimum-mean negative cycle on packed rows\<close>
theory Cycle_Rows_W
  imports "Mikan_Cycle_Find.Cycle_Find_W" "Mikan_Cycle_Loop.Cycle_Loop_W" "Mikan_Public_Words.Public_Words"
begin
hide_const (open) Correctness.cost

definition wseek_consume :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> scan_rows \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wseek_consume TY n m st rows = doN {
      ids \<leftarrow> wseek_find TY n m st rows;
      mop_free st;
      (case rows of (dst,eid,cs) \<Rightarrow> doN {
        mop_free dst; mop_free eid; mop_free cs;
        RETURN ids }) }"

sepref_register "wseek_consume TYPE('l::len2)"

sepref_def wseek_consume_impl is "uncurry3 (PR_CONST (wseek_consume TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a
      (scan_rows_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wseek_consume_def by sepref_solver

definition wcycle_scan :: "'l::len2 itself \<Rightarrow> scale_source \<Rightarrow> int list \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wcycle_scan TY src cs = (case src of (n,m,v,(mass,(st,to,eid),sb,db,bi),w,ef,et) \<Rightarrow>
      doN {
       mop_free mass; mop_free sb; mop_free db; mop_free bi;
       mop_free w; mop_free ef; mop_free et;
       wseek_consume TY n m st (to,eid,cs) })"

definition wcycle_ids :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wcycle_ids TY n W src = doN {
     cs \<leftarrow> wthreshold_rows TY n W src;
     wcycle_scan TY src cs }"

sepref_register "wcycle_scan TYPE('l::len2)" "wcycle_ids TYPE('l::len2)"

sepref_def wcycle_scan_impl is "uncurry (PR_CONST (wcycle_scan TYPE('l::len2)))"
  :: "(scale_source_assn TYPE('l))\<^sup>d *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wcycle_scan_def
  by sepref_solver

sepref_def wcycle_ids_impl is "uncurry2 (PR_CONST (wcycle_ids TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_source_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wcycle_ids_def
  by sepref_solver

definition Kcycle_ids :: "(char list,nat) acost" where "Kcycle_ids = Kthreshold + Kfind"
lemma cycle_ids_parts: "Kthreshold \<le> Kcycle_ids" "Kfind \<le> Kcycle_ids"
  unfolding Kcycle_ids_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kcycle_ids: "wfR2 Kcycle_ids" by (simp add: Kcycle_ids_def wfR2_Kthreshold wfR2_Kfind)

definition cycle_ids_cost where
  "cycle_ids_cost n m v W = threshold_cost n m v W + 100*(n+m+1)"

context scale_rows
begin

definition negative_ids where
  "negative_ids ids \<longleftrightarrow> (\<exists>xs. simple_loop edges xs \<and> vweight w xs < 0 \<and>
      (\<forall>ys. simple_loop edges ys \<longrightarrow> vweight w xs * hops ys \<le> vweight w ys * hops xs) \<and>
      (\<forall>e\<in>set ids. e<arc_count) \<and> map (\<lambda>e. (ef!e,et!e)) ids = edges_of xs)"

lemma failed_scaling:
  assumes neg: "grid_answer=Some Negative_Cycle"
  shows "\<not> S.good_cycles"
proof -
  have none: "result_price=None"
    using neg unfolding grid_answer_def solve_with_correction_def
    by (cases result_price) (auto split: option.splits)
  have bad: "scaled_run=None" using none unfolding result_by_test by (auto split: if_splits)
  show ?thesis using S.run_spec[OF S.first_scale[unfolded card_lessThan]] by (simp only: bad option.case; blast)
qed

end

context cycle_machine
begin

lemma cycle_scan_bound:
  assumes neg: "\<not>S.good_cycles" and src: "threshold_result cs"
  shows "wcycle_scan TYPE('l) scale_data cs \<le>
    SPECT (emb (\<lambda>(d,ids). negative_ids ids \<and> length ids=d) (lift_acost ((100*(N+arc_count+1)) *m Kfind)))"
proof -
  obtain h p where state: "S.threshold_state 0 h p" and cs: "cs=costs (S.probe_cost 0 h p)"
    using src unfolding threshold_result_def by blast
  have ok: "S.admissible_price 0 h p" using state unfolding S.threshold_state_def by blast
  let ?R = "S.critical h p"
  interpret F: seek_machine N st to eid ef et cs "3*int N-2" ?R "TYPE('l)"
  proof (rule seek_machine.intro, rule cycle_search.intro[OF packed_rows_axioms],
         rule cycle_search_axioms.intro)
    show "length cs=arc_count" by (simp add: cs costs_def)
    show "?R \<subseteq> edges" by (rule S.critical_sub)
    show "((u,to True!e)\<in>?R \<longleftrightarrow> cs!(eid True!e)<3*int N-2)"
      if u: "u<N" and e: "e\<in>set (out_edges (st True) u)" for u e
    proof -
      have b: "(u,to True!e)\<in>edges" using entry(2)[OF u e] by simp
      show ?thesis using S.critical_test[OF b, of h p] entry(3)[OF u e, of "S.probe_cost 0 h p"]
        by (simp add: cs)
    qed
    show "\<exists>xs. simple_loop ?R xs" by (rule S.critical_cycle[OF state neg]) blast
    show "seek_machine_axioms TYPE('l) N ef"
      by (standard, insert fits(1,2), unfold distrib_left distrib_right, linarith)
  qed
  show ?thesis unfolding wcycle_scan_def wseek_consume_def prod.case mop_free_def
    nres_bind_left_identity nres_bind_right_identity f_nres_bind_right_identity
  proof (rule spec_postK[OF F.find_bound[OF refl]])
    fix x assume get: "(\<lambda>(d,ids). F.id_cycle ids \<and> length ids=d) x"
    obtain d ids where out: "x=(d,ids)" by (cases x)
    have got: "F.id_cycle ids" "length ids=d" using get by (simp_all add: out)
    obtain xs where c: "simple_loop ?R xs" "\<forall>e\<in>set ids. e<arc_count"
      "map (\<lambda>e. (ef!e,et!e)) ids=edges_of xs" using got(1) unfolding F.id_cycle_def by blast
    have answer: "negative_ids ids" unfolding negative_ids_def
      by (intro exI[of _ xs] conjI S.critical_original[OF c(1)] S.critical_negative[OF ok neg c(1)]
           c(2,3) allI impI S.critical_minimum_mean[OF ok c(1)]) assumption
    show "(\<lambda>(d,ids). negative_ids ids \<and> length ids=d) x" using answer got(2) by (simp add: out)
  qed
qed

theorem cycle_ids_bound:
  assumes neg: "grid_answer=Some Negative_Cycle"
  shows "wcycle_ids TYPE('l) N W scale_data \<le>
    SPECT (emb (\<lambda>(d,ids). negative_ids ids \<and> length ids=d) (lift_acost (cycle_ids_cost N arc_count volume W *m Kcycle_ids)))"
proof -
  note a = spec_weaken[OF threshold_bound costmult_mono_right[OF cycle_ids_parts(1)]]
  note b = spec_weaken[OF cycle_scan_bound[OF failed_scaling[OF neg]] costmult_mono_right[OF cycle_ids_parts(2)]]
  show ?thesis unfolding wcycle_ids_def cycle_ids_cost_def mop_free_def nres_bind_left_identity
    nres_bind_right_identity f_nres_bind_right_identity by (rule spec_bindK[OF a], rule b, assumption)
qed

lemmas cycle_ids_llvm = llvm_costed_refinement[OF
  wcycle_ids_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] cycle_ids_bound]

end

end
