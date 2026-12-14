section \<open>Returning a sized array of original arcs\<close>
theory Cycle_Output_W
  imports Cycle_Mean
begin
hide_const (open) Correctness.cost

type_synonym wcycle = "nat \<times> arc list"
abbreviation "wcycle_assn TY \<equiv> wbcw TY \<times>\<^sub>a wpub_arcs_assn TY"

definition wcycle_map :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (arc list,ecost) nrest" where
  "wcycle_map TY ns C k ids = nmap TY (wpub_arc_assn TY) (0,0,0) k (\<lambda>j. doN {
      i \<leftarrow> mop_array_nth ids j;
      (u,v,z) \<leftarrow> mop_dnth C i;
      x \<leftarrow> mop_dnth ns u;
      y \<leftarrow> mop_dnth ns v;
      RETURN (x,y,z) })"

definition wcycle_values :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> nat list \<Rightarrow> arc list
    \<Rightarrow> (wcycle,ecost) nrest" where
  "wcycle_values TY n W src ns C = doN {
     (k,ids) \<leftarrow> wcycle_ids TY n W src;
     arcs \<leftarrow> wcycle_map TY ns C k ids;
     mop_free ids;
     RETURN (k,arcs) }"

sepref_register "wcycle_map TYPE('l::len2)" "wcycle_values TYPE('l::len2)"

sepref_def wcycle_map_impl is "uncurry3 (PR_CONST (wcycle_map TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wbcv TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_arcs_assn TYPE('l)"
  unfolding PR_CONST_def wcycle_map_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

sepref_def wcycle_values_impl is "uncurry4 (PR_CONST (wcycle_values TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_source_assn TYPE('l))\<^sup>d *\<^sub>a
      (vs_assn TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcycle_assn TYPE('l)"
  unfolding PR_CONST_def wcycle_values_def
  by sepref_solver

definition Kcycle_values :: "(char list,nat) acost" where
  "Kcycle_values = Kcycle_ids + Kfind"
lemma cycle_values_parts: "Kcycle_ids \<le> Kcycle_values" "Kfind \<le> Kcycle_values"
  unfolding Kcycle_values_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kcycle_values: "wfR2 Kcycle_values"
  by (simp add: Kcycle_values_def wfR2_Kcycle_ids wfR2_Kfind)

definition reported_cycle where
  "reported_cycle A s out \<longleftrightarrow> (case out of (k,zs) \<Rightarrow> length zs=k \<and> cycle_witness A s zs \<and> minimum_cycle_mean A s zs)"

locale cycle_graph = public_graph n A s ns TY for n A s ns and TY :: "'l::len2 itself" +
  assumes cycle_fit: "8*(cycle_limit rN (Suc (mag A))+4) < max_snat LENGTH('l)"
begin

sublocale CM: cycle_machine rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
    "Suc (mag A)" TY by (rule cycle_machine.intro[OF M.scale_machine_axioms], standard, rule cycle_fit)

lemma cycle_map_bound:
  assumes neg: "P.negative_ids ids"
  shows "wcycle_map TYPE('l) ns C (length ids) ids \<le>
    SPECT (emb (\<lambda>zs. zs=cycle_values ids) (lift_acost ((2*rN+1) *m Kcycle_values)))"
proof -
  note f = restore_ids[OF neg]
  let ?val = "\<lambda>i. restore_arc ns (C!i)"
  have m: "length ids < max_snat LENGTH('l)" using f(2) M.fits(4) by arith
  have raw: "wcycle_map TYPE('l) ns C (length ids) ids \<le>
     SPECT (emb (\<lambda>r. r=map (\<lambda>j. ?val (ids!j)) [0..<length ids])
       (lift_acost ((2*length ids+1) *m map_charge (4 *m Kseek))))"
  proof (unfold wcycle_map_def, rule map_charge_rule[OF m wfR2_costmult[OF wfR2_Kseek]])
    fix j assume j: "j<length ids"
    have i: "ids!j<length C" using f(3) nth_mem[OF j] by blast
    obtain u v z where e: "C!(ids!j)=(u,v,z)" by (cases "C!(ids!j)")
    have ends: "u<length ns" "v<length ns" using compact_ends[OF i] by (simp_all add: e)
    show "doN {i \<leftarrow> mop_array_nth ids j;
         (u,v,z) \<leftarrow> mop_dnth C i;
         x \<leftarrow> mop_dnth ns u;
         y \<leftarrow> mop_dnth ns v;
         RETURN (x,y,z) }
        \<le> seek_cost (\<lambda>r. r=?val (ids!j)) 4"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF seek_nth[OF j]], hypsubst)
       apply (rule spec_bindK[OF seek_dnth[OF i]], hypsubst, simp only: e prod.case)
       apply (rule spec_bindK[OF seek_dnth[OF ends(1)]], hypsubst)
       apply (rule spec_bindK[OF seek_dnth[OF ends(2)]], hypsubst)
       apply (rule spec_retK[where n=0], simp add: restore_arc_def)
      by simp
  qed
  note K = acost_le_trans_nat[OF find_parts(2) cycle_values_parts(2)]
  show ?thesis
    apply (rule spec_moreK, rule spec_postK[OF spec_weaken[OF raw costmult_mono_right[OF K]]])
     apply (hypsubst, rule map_nth_comp)
    using f(2) by arith
qed

theorem cycle_values_bound:
  assumes neg: "P.grid_answer=Some Negative_Cycle"
  shows "wcycle_values TYPE('l) rN rW P.scale_data ns C \<le>
    SPECT (emb (reported_cycle A s)
     (lift_acost ((cycle_ids_cost rN rM P.volume rW + (2*rN+1)) *m Kcycle_values)))"
proof -
  note ids = spec_weaken[OF CM.cycle_ids_bound[OF neg, unfolded length_map]
    costmult_mono_right[OF cycle_values_parts(1)]]
  show ?thesis unfolding wcycle_values_def mop_free_def nres_bind_left_identity length_map
    apply (rule spec_bindK[OF ids])
    apply (simp only: split_paired_all prod.case)
    subgoal for k xs
      apply (elim conjE, hypsubst)
      apply (rule spec_bindK[OF cycle_map_bound, where b=0, unfolded add_0_right], assumption)
      apply (hypsubst, rule spec_retK)
      by (simp add: reported_cycle_def restore_ids(1) minimum_original_mean)
    done
qed

end

definition wcycle_core :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> arc list \<Rightarrow> (wcycle,ecost) nrest" where
  "wcycle_core TY n m ns C = doN {
     (ef,et,wl,(sf,df,fi),(sb,db,bi),raw) \<leftarrow> wpub_rows_ready TY n m C;
     mop_free raw;
     W \<leftarrow> wpub_weight TY m wl;
     (ms,v) \<leftarrow> wpub_vol TY n sf sb;
     wcycle_values TY n W (n,m,v,(ms,(sf,df,fi),sb,db,bi),wl,ef,et) ns C }"

sepref_register "wcycle_core TYPE('l::len2)"

sepref_def wcycle_core_impl is "uncurry3 (PR_CONST (wcycle_core TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a
      (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcycle_assn TYPE('l)"
  unfolding PR_CONST_def wcycle_core_def by sepref_solver

definition Kcycle_code :: "(char list,nat) acost" where
  "Kcycle_code = Kentry + Kcycle_values"

lemma cycle_code_parts: "Kentry \<le> Kcycle_code" "Kcycle_values \<le> Kcycle_code"
  unfolding Kcycle_code_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemmas cycle_code_core = acost_le_trans_nat[OF entry_parts(1) cycle_code_parts(1)]
lemma wfR2_Kcycle_code: "wfR2 Kcycle_code"
  by (simp add: Kcycle_code_def wfR2_Kentry wfR2_Kcycle_values)

context unbounded_compaction
begin

definition cycle_inside_cost where
  "cycle_inside_cost = cycle_ids_cost rN (length C) P.volume rW + 25*rN + 52*length C + 36"

end

context cycle_graph
begin

theorem cycle_core_bound:
  assumes neg: "P.grid_answer=Some Negative_Cycle"
  shows "wcycle_core TYPE('l) rN rM ns C \<le>
    SPECT (emb (reported_cycle A s) (lift_acost (cycle_inside_cost *m Kcycle_code)))"
proof -
  have rows: "simr (=) (3 *m Kcr) (tpub_rows_full C rN) (wpub_rows_ready TYPE('l) rN rM C)"
    by (rule wpub_rows_ready_simr[OF dimensions(1) refl dimensions(2)]) (use compact_ends in auto)
  have w: "simr (=) (3 *m Kpub_weight) (tweight C) (wpub_weight TYPE('l) rM (weights C))"
  proof (rule wpub_weight_simr[OF refl dimensions(3)])
    fix z assume "z\<in>set (weights C)"
    then have "mag (-z) \<le> mag A" using compact_mag(1)[unfolded mag_list_le] by auto
    then show "-z \<in> sints LENGTH('l)" by (rule scale_mag_fits[OF _ dimensions(5)])
  qed
  let ?V = "tvol rN (rst True) (rst False)"
  have a: "map (wpub_mass (rst True) (rst False)) [0..<rN] = P.masses"
    unfolding P.masses_def by (rule map_cong[OF refl]) (simp add: wpub_mass_def deg_def out_edges_def)
  have e: "tval ?V = (P.masses,P.volume)"
    by (simp only: tpub_vol_array a P.mass_sum)
  note V = wpub_vol_simr[where sf="rst True" and sb="rst False",
    OF M.fits(4) P.csr(2) P.csr(2) P.csr(1) P.csr(1), unfolded e snd_conv, OF dimensions(4)]
  note R = simr_mono[OF rows acost_le_trans_nat[OF core_parts(2) cycle_code_core], unfolded simr_def rows_exact(1)]
  note W = simr_mono[OF w acost_le_trans_nat[OF core_parts(3) cycle_code_core], unfolded simr_def tweight_eq tick_simps]
  note U = simr_mono[OF V acost_le_trans_nat[OF core_parts(4) cycle_code_core], unfolded simr_def tpub_vol_time e]
  note F = spec_weaken[OF cycle_values_bound[OF neg, unfolded original_weights length_map]
    costmult_mono_right[OF cycle_code_parts(2)]]
  show ?thesis unfolding wcycle_core_def cycle_inside_cost_def mop_free_def nres_bind_left_identity
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF R], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF W], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst, simp only: prod.case)
     apply (rule F)
    using rows_exact(2) by arith
qed

lemmas cycle_core_llvm = llvm_costed_refinement[OF
  wcycle_core_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] cycle_core_bound]

end

ML_val \<open>if null (Thm_Deps.all_oracles @{thms cycle_graph.cycle_core_llvm wfR2_Kcycle_code})
  then () else error "Oracle in the reconstruction or time proof"\<close>

end
