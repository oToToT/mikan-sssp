section \<open>Batched setup on machine words\<close>
theory Batch_Setup_W
  imports "Mikan_Deep_LLVM.Deep_Setup_W" "Mikan_Batch_RAM.Batch_Setup"
begin

definition wbatch_setup :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (deep_config,ecost) nrest" where
  "wbatch_setup TY bt b = doN {
    ASSERT (6 < max_snat LENGTH('l));
    enabled \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) 6 b;
    MIf enabled (doN {
      ASSERT (1 \<le> b);
      i \<leftarrow> SPECc2 ''sub'' (-) b 1;
      h \<leftarrow> mop_array_nth bt i;
      ASSERT (b+b < max_snat LENGTH('l));
      a \<leftarrow> SPECc2 ''add'' (+) b b;
      ASSERT (h \<le> a);
      k \<leftarrow> SPECc2 ''sub'' (-) a h;
      e \<leftarrow> SPECc2 ''udiv'' (div) k 2;
      tau \<leftarrow> wpub_pow2 TY e;
      ASSERT (tau+tau < max_snat LENGTH('l));
      twice \<leftarrow> SPECc2 ''add'' (+) tau tau;
      cutoff \<leftarrow> wpub_pow2 TY twice;
      ASSERT (3*e < max_snat LENGTH('l));
      j \<leftarrow> SPECc2 ''mul'' (*) 3 e;
      ASSERT (j+1 < max_snat LENGTH('l));
      count \<leftarrow> SPECc2 ''add'' (+) j 1;
      RETURN (cutoff,e,tau,count) })
    (RETURN (0,0,0,0)) }"

sepref_register "wbatch_setup TYPE('l::len2)"

sepref_def wbatch_setup_impl is "uncurry (PR_CONST (wbatch_setup TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a deep_config_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_setup_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbatch_setup :: "(char list,nat) acost" where
  "Kbatch_setup = Kdeep_choice + cost ''udiv'' 1 + cost ''mul'' 1"

lemma wfR2_Kbatch_setup: "wfR2 Kbatch_setup"
  unfolding Kbatch_setup_def Kdeep_choice_def by simp

lemma setup_parts:
  "cost ''shl'' 1 \<le> Kbatch_setup" "cost ''add'' 1 \<le> Kbatch_setup"
  "cost ''icmp_sle'' 1 \<le> Kbatch_setup" "cost ''sub'' 1 \<le> Kbatch_setup"
  "mop_array_nth_cost \<le> Kbatch_setup" "cost ''if'' 1 \<le> Kbatch_setup"
  "cost ''udiv'' 1 \<le> Kbatch_setup" "cost ''mul'' 1 \<le> Kbatch_setup"
  unfolding Kbatch_setup_def
  by (fast intro: Kdeep_parts acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wbatch_power:
  assumes pow: "2^j < max_snat LENGTH('l::len2)"
  shows "wpub_pow2 TYPE('l) j \<le> SPECT (emb (\<lambda>r. r = 2^j) (lift_acost (1 *m Kbatch_setup)))"
proof -
  have "j < LENGTH('l) - 1" using pow unfolding max_snat_def by simp
  then have shift: "j < LENGTH('l)" by simp
  show ?thesis unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF shift pow])
    using specc2_K[OF setup_parts(1), of "(<<)" "1::nat" j]
    by (simp only: wpub_shift_one)
qed

lemma wbatch_setup_simr:
  assumes table: "bt = btab_dp (Suc v)"
    and fit: "band_levels v < max_snat LENGTH('l::len2)" "v < max_snat LENGTH('l)"
  shows "simr (=) Kbatch_setup (tbatch_setup bt (band_bits v)) (wbatch_setup TYPE('l) bt (band_bits v))"
proof -
  let ?b = "band_bits v" and ?M = "max_snat LENGTH('l)"
  have size: "8*?b < ?M" by (rule less_trans[OF less_exp]) (use fit in \<open>simp only: band_levels_pow\<close>)
  have one: "1 \<le> ?b" by (simp add: band_bits_def)
  have six: "6 < ?M" using size one by arith
  show ?thesis
  proof (cases "6 \<le> ?b")
    case True
    let ?e = "batch_exponent ?b" and ?t = "(2::nat)^batch_exponent ?b"
    note bounds = batch_setup_bounds[OF True refl]
    have idx: "?b-1 < length bt" using deep_config_index[OF True] wpub_band_table(1)[OF table] by arith
    have cap: "?b+?b < ?M" and sub: "bt ! (?b-1) \<le> ?b+?b"
      using bounds(1,2) batch_table(1)[OF table True] fit by arith+
    have tau: "?t < ?M" and twice: "?t+?t < ?M" and cutoff: "2^(?t+?t) < ?M"
      using bounds(3-5) fit by arith+
    have j: "3*?e < ?M" "3*?e+1 < ?M" using bounds(6) fit by arith+
    have units: "(12::nat) = 1 + ((1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) + 1)" by simp
    show ?thesis
      unfolding simr_def wbatch_setup_def tbatch_setup_time if_P[OF True] units
      apply (rule spec_assertK[OF six])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(3)]], hypsubst)
      apply (rule mif_K[OF _ _ setup_parts(6)])
      apply (rule spec_assertK[OF one])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(4)]], hypsubst)
      apply (rule spec_bindK[OF nth_K[OF idx setup_parts(5)]], hypsubst)
      apply (rule spec_assertK[OF cap])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(2)]], hypsubst)
      apply (rule spec_assertK[OF sub])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(4)]], hypsubst)
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(7)]], hypsubst)
      apply (simp only: batch_table(2)[OF table True])
      apply (rule spec_bindK[OF wbatch_power[OF tau]], hypsubst)
      apply (rule spec_assertK[OF twice])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(2)]], hypsubst)
      apply (rule spec_bindK[OF wbatch_power[OF cutoff]], hypsubst)
      apply (rule spec_assertK[OF j(1)])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(8)]], hypsubst)
      apply (rule spec_assertK[OF j(2)])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(2)]], hypsubst)
      apply (rule spec_retK)
      apply (simp only: tbatch_setup_def tick_simps True if_True batch_table(2)[OF table True])
      using True by contradiction
  next
    case False
    have units: "(2::nat) = 1 + (0+1)" by simp
    show ?thesis
      unfolding simr_def wbatch_setup_def tbatch_setup_time if_not_P[OF False] units
      apply (rule spec_assertK[OF six])
      apply (rule spec_bindK[OF specc2_K[OF setup_parts(3)]], hypsubst)
      apply (rule mif_K[OF _ _ setup_parts(6)])
      apply (rule notE[OF False], assumption)
      apply (rule spec_retK)
      by (simp only: tbatch_setup_def tick_simps if_False)
  qed
qed

lemmas wbatch_setup_llvm =
  llvm_costed_refinement[OF wbatch_setup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wbatch_setup_simr[unfolded simr_def]]

lemma wbatch_setup_credits:
  "Sum_any (the_acost (ttime (tbatch_setup bt b) *m Kbatch_setup)) = (if 6 \<le> b then 108 else 18)"
  unfolding tbatch_setup_time Kbatch_setup_def Kdeep_choice_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wbatch_setup_llvm wbatch_setup_credits wfR2_Kbatch_setup})
  then () else error "Unexpected oracle in timed batched setup";
\<close>

end
