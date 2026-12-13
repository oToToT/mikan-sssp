section \<open>Machine words for the restart limit and the region test\<close>
theory Deep_Setup_W
  imports Deep_Choice_W "Mikan_Word_Ops.Heavy_W" "Mikan_Deep_RAM.Deep_Setup"
begin

abbreviation "deep_config_assn TY \<equiv>
  snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

definition wdeep_setup :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (deep_config,ecost) nrest" where
  "wdeep_setup TY bt b = doN {
    ASSERT (6 < max_snat LENGTH('l));
    enabled \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) 6 b;
    MIf enabled (doN {
      e \<leftarrow> wdeep_choice TY bt b;
      tau \<leftarrow> wpub_pow2 TY e;
      fuel \<leftarrow> wpub_pow2 TY tau;
      ASSERT (b+b < max_snat LENGTH('l));
      twice \<leftarrow> SPECc2 ''add'' (+) b b;
      ASSERT (twice+twice < max_snat LENGTH('l));
      four \<leftarrow> SPECc2 ''add'' (+) twice twice;
      cutoff \<leftarrow> wpub_pow2 TY four;
      RETURN (cutoff,e,tau,fuel) })
    (RETURN (0,0,0,0)) }"

sepref_register "wdeep_setup TYPE('l::len2)"

sepref_def wdeep_setup_impl is "uncurry (PR_CONST (wdeep_setup TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a deep_config_assn TYPE('l)"
  unfolding PR_CONST_def wdeep_setup_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wdeep_setup_simr:
  assumes table: "bt = btab_dp (Suc v)"
    and fit: "band_levels v < max_snat LENGTH('l::len2)"
  shows "simr (=) Kdeep_choice (tdeep_setup bt (band_bits v)) (wdeep_setup TYPE('l) bt (band_bits v))"
proof -
  let ?b = "band_bits v" and ?M = "max_snat LENGTH('l)"
  have size: "8*?b < ?M" by (rule less_trans[OF less_exp]) (use fit in \<open>simp only: band_levels_pow\<close>)
  have one: "1 \<le> ?b" by (simp add: band_bits_def)
  have ok: "6 < ?M" "?b+?b < ?M" "?b+?b+(?b+?b) < ?M" using size one by linarith+
  show ?thesis
  proof (cases "6 \<le> ?b")
    case True
    let ?e = "deep_exponent ?b"
    note idx = deep_config_index[OF True]
    have mag: "5*?b < ?M" using size by linarith
    note choice = wdeep_choice_simr[OF table True idx mag, unfolded simr_def tdeep_choice_time
      tdeep_choice_value[OF table True idx]]
    note powers = deep_config_powers[OF True]
    have tau: "2^?e < ?M" using powers(2) size by linarith
    have fuel: "2^(2^?e) < ?M" and threshold: "2^(?b+?b+(?b+?b)) < ?M"
      by (rule le_less_trans[OF powers(3) fit[unfolded band_levels_pow]],
          rule le_less_trans[OF powers(4) fit[unfolded band_levels_pow]])
    have units: "(25::nat) = 1 + ((18+(1+(1+(1+(1+(1+0)))))) + 1)" by simp
    show ?thesis
      unfolding simr_def wdeep_setup_def tdeep_setup_time if_P[OF True] units
      apply (rule spec_assertK[OF ok(1)])
      apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(3)]], hypsubst)
      apply (rule mif_K[OF _ _ Kdeep_parts(6)])
      apply (rule spec_bindK[OF choice], hypsubst)
      apply (rule spec_bindK[OF wdeep_power[OF tau]], hypsubst)
      apply (rule spec_bindK[OF wdeep_power[OF fuel]], hypsubst)
      apply (rule spec_assertK[OF ok(2)])
      apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(2)]], hypsubst)
      apply (rule spec_assertK[OF ok(3)])
      apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(2)]], hypsubst)
      apply (rule spec_bindK[OF wdeep_power[OF threshold]], hypsubst)
      apply (rule spec_retK)
      apply (simp only: tdeep_setup_def tick_simps True if_True tdeep_choice_value[OF table True idx])
      using True by contradiction
  next
    case False
    have units: "(2::nat) = 1 + (0+1)" by simp
    show ?thesis
      unfolding simr_def wdeep_setup_def tdeep_setup_time if_not_P[OF False] units
      apply (rule spec_assertK[OF ok(1)])
      apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(3)]], hypsubst)
      apply (rule mif_K[OF _ _ Kdeep_parts(6)])
      apply (rule notE[OF False], assumption)
      apply (rule spec_retK)
      by (simp only: tdeep_setup_def tick_simps if_False)
  qed
qed

lemmas wdeep_setup_llvm =
  llvm_costed_refinement[OF wdeep_setup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_setup_simr[unfolded simr_def]]

lemma wdeep_setup_credits:
  "Sum_any (the_acost (ttime (tdeep_setup bt b) *m Kdeep_choice)) = (if 6 \<le> b then 175 else 14)"
  unfolding tdeep_setup_time Kdeep_choice_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

subsection \<open>The volume test on a region of distinct vertices\<close>

definition wdeep_region :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "wdeep_region TY mass vs n cutoff = doN {
    total \<leftarrow> wsum TY mass vs n;
    SPECc2 ''icmp_sle'' (\<le>) cutoff total }"

sepref_register "wdeep_region TYPE('l::len2)"

sepref_def wdeep_region_impl is "uncurry3 (PR_CONST (wdeep_region TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wdeep_region_def
  by sepref

definition Kdeep_region :: "(char list,nat) acost" where
  "Kdeep_region = (blk_sb + for_it_cost) + (for_exit_cost + cost ''icmp_sle'' 1)"

lemma wfR2_Kdeep_region: "wfR2 Kdeep_region"
  unfolding Kdeep_region_def blk_sb_def for_it_cost_def for_exit_cost_def by simp

lemma wdeep_region_simr:
  assumes n: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and v: "\<forall>i\<in>set vs. i < length mass"
    and sm: "sum_list (map ((!) mass) vs) < max_snat LENGTH('l)"
  shows "simr (=) Kdeep_region (tdeep_region mass vs cutoff) (wdeep_region TYPE('l) mass vs n cutoff)"
proof -
  have K: "blk_sb + for_it_cost \<le> Kdeep_region" "for_exit_cost \<le> Kdeep_region"
      "cost ''icmp_sle'' 1 \<le> Kdeep_region"
    unfolding Kdeep_region_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have pay: "blk_sb + for_it_cost \<le> 2 *m Kdeep_region" "for_exit_cost \<le> 1 *m Kdeep_region"
    by (rule le_nK[OF K(1)], simp, rule le_nK[OF K(2)], simp)
  note sum = wsum_simr[OF n v sm pay, unfolded simr_def tick_simps]
  show ?thesis
    unfolding simr_def wdeep_region_def tdeep_region_def tsum_eq tick_simps add_0
    apply (rule spec_bindK[OF sum], hypsubst)
    by (rule specc2_K[OF K(3)])
qed

lemmas wdeep_region_llvm =
  llvm_costed_refinement[OF wdeep_region_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_region_simr[unfolded simr_def]]

context word_rows
begin

lemma wdeep_region_rows:
  assumes vs: "distinct vs" "set vs \<subseteq> V"
    and fit: "N < max_snat LENGTH('l::len2)" "volume < max_snat LENGTH('l)"
  shows "simr (=) Kdeep_region (tdeep_region masses vs cutoff) (wdeep_region TYPE('l) masses vs (length vs) cutoff)"
proof -
  note small = deep_region_mass[OF vs]
  have v: "\<forall>i\<in>set vs. i < length masses" using vs(2) by (auto simp: masses_def)
  show ?thesis by (rule wdeep_region_simr[OF refl le_less_trans[OF small(2) fit(1)] v le_less_trans[OF small(1) fit(2)]])
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdeep_setup_llvm wdeep_setup_credits wdeep_region_llvm
      wfR2_Kdeep_region word_rows.wdeep_region_rows})
  then () else error "Unexpected oracle in the deep setup or region test"
\<close>

end
