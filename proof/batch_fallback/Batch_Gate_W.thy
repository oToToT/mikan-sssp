section \<open>Testing the cutoff and retaining the mass\<close>
theory Batch_Gate_W
  imports Batch_Leaf
begin

text \<open>A zero cutoff disables batching. For a large region the
  construction needs its mass, so the scan returns the sum as well
  as the decision. Each parameter is obtained from the input rows
  or the once-per-graph setup.\<close>

definition wbatch_gate :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (bool \<times> nat,ecost) nrest" where
  "wbatch_gate TY mass vs n cutoff = doN {
    total \<leftarrow> wsum TY mass vs n;
    used \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 cutoff;
    big \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) cutoff total;
    go \<leftarrow> SPECc2 ''and'' (\<and>) used big;
    RETURN (go,total) }"

sepref_register "wbatch_gate TYPE('l::len2)"

sepref_def wbatch_gate_impl is "uncurry3 (PR_CONST (wbatch_gate TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a wbcw TYPE('l)"
  unfolding PR_CONST_def wbatch_gate_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kgate :: "(char list,nat) acost" where
  "Kgate = Kdeep_region + cost ''icmp_slt'' 1 + cost ''and'' 1"

lemma wfR2_Kgate: "wfR2 Kgate"
  unfolding Kgate_def by (simp add: wfR2_Kdeep_region)

lemma gate_parts:
  "blk_sb + for_it_cost \<le> Kgate" "for_exit_cost \<le> Kgate" "cost ''icmp_slt'' 1 \<le> Kgate"
  "cost ''icmp_sle'' 1 \<le> Kgate" "cost ''and'' 1 \<le> Kgate"
  unfolding Kgate_def Kdeep_region_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

context word_rows
begin

abbreviation "batch_cutoff \<equiv> fst (batch_config_of bandb)"

theorem batch_gate:
  assumes vs: "distinct vs" "set vs \<subseteq> V"
    and fit: "N < max_snat LENGTH('l::len2)" "volume < max_snat LENGTH('l)"
  shows "wbatch_gate TYPE('l) masses vs (length vs) batch_cutoff \<le>
    SPECT (emb (\<lambda>r. r = (batch_enabled (set vs),region_mass (set vs)))
       (lift_acost ((2 * length vs + 4) *m Kgate)))"
proof -
  note small = deep_region_mass[OF vs]
  have v: "\<forall>i\<in>set vs. i < length masses" using vs(2) by (auto simp: masses_def)
  have pay: "blk_sb + for_it_cost \<le> 2 *m Kgate" "for_exit_cost \<le> 1 *m Kgate"
    by (rule le_nK[OF gate_parts(1)], simp, rule le_nK[OF gate_parts(2)], simp)
  note sum = wsum_simr[OF refl le_less_trans[OF small(2) fit(1)] v le_less_trans[OF small(1) fit(2)] pay,
      unfolded simr_def tick_simps]
  have answer: "(0 < batch_cutoff \<and> batch_cutoff \<le> region_mass (set vs)) = batch_enabled (set vs)"
    by (cases "6 \<le> bandb") (simp_all add: batch_config_of_def batch_enabled_def)
  show ?thesis unfolding wbatch_gate_def
    apply (rule spec_moreK)
    apply (rule spec_bindK[OF sum], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF gate_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF gate_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF gate_parts(5)]], hypsubst)
    apply (rule spec_retK[where n=0])
    apply (simp only: sum_list_distinct_conv_sum_set[OF vs(1)] answer)
    by simp
qed

lemmas batch_gate_llvm = llvm_costed_refinement[OF
    wbatch_gate_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] batch_gate]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms word_rows.batch_gate_llvm
     band_word_ram.batch_fallback_llvm band_word_ram.batches_answer})
  then () else error "Oracle in batch cutoff and band fallback"
\<close>
end
