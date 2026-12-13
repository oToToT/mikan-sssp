section \<open>Choosing the restart exponent on machine words\<close>
theory Deep_Choice_W
  imports "Mikan_Word_Ops.Exec_W" "Mikan_RAM.Public_RAM" "Mikan_Deep_RAM.Deep_Choice"
begin

definition wpub_pow2 :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_pow2 TY k = doN {
    ASSERT (k < LENGTH('l) \<and> (1::nat) << k < max_snat LENGTH('l));
    SPECc2 ''shl'' (<<) 1 k }"

sepref_register "wpub_pow2 TYPE('l::len2)"

sepref_def wpub_pow2_impl is "PR_CONST (wpub_pow2 TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_pow2_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wpub_shift_one: "(1::nat) << k = 2 ^ k"
  by (simp add: shiftl_def push_bit_eq_mult)

lemma wpub_band_table:
  assumes bt: "bt = btab_dp (Suc v)"
  shows "length bt = Suc v" "\<And>x. x \<le> v \<Longrightarrow> bt ! x = bits x"
proof -
  show "length bt = Suc v" unfolding bt using btab_dp[of "Suc v"] by blast
  fix x assume x: "x \<le> v"
  have l: "x < Suc v" using x by simp
  show "bt ! x = bits x" unfolding bt using btab_dp[of "Suc v"] l by blast
qed

definition wdeep_test :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "wdeep_test TY cap h j = doN {
    p \<leftarrow> wpub_pow2 TY j;
    ASSERT (p+j < max_snat LENGTH('l));
    x \<leftarrow> SPECc2 ''add'' (+) p j;
    ASSERT (x+j < max_snat LENGTH('l));
    y \<leftarrow> SPECc2 ''add'' (+) x j;
    ASSERT (y+h < max_snat LENGTH('l));
    z \<leftarrow> SPECc2 ''add'' (+) y h;
    SPECc2 ''icmp_sle'' (\<le>) z cap }"

sepref_register "wdeep_test TYPE('l::len2)"

sepref_def wdeep_test_impl is "uncurry2 (PR_CONST (wdeep_test TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wdeep_test_def
  by sepref

definition wdeep_choice :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wdeep_choice TY bt b = doN {
    ASSERT (1 \<le> b);
    i \<leftarrow> SPECc2 ''sub'' (-) b 1;
    k \<leftarrow> mop_array_nth bt b;
    h \<leftarrow> mop_array_nth bt i;
    ASSERT (b+b < max_snat LENGTH('l));
    cap \<leftarrow> SPECc2 ''add'' (+) b b;
    ASSERT (1 \<le> k);
    j \<leftarrow> SPECc2 ''sub'' (-) k 1;
    ASSERT (1 \<le> j);
    l \<leftarrow> SPECc2 ''sub'' (-) j 1;
    high \<leftarrow> wdeep_test TY cap h k;
    mid \<leftarrow> wdeep_test TY cap h j;
    best \<leftarrow> MIf mid (RETURN j) (RETURN l);
    MIf high (RETURN k) (RETURN best) }"

sepref_register "wdeep_choice TYPE('l::len2)"

sepref_def wdeep_choice_impl is "uncurry (PR_CONST (wdeep_choice TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wdeep_choice_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kdeep_choice :: "(char list,nat) acost" where
  "Kdeep_choice = cost ''shl'' 1 + (cost ''add'' 1 + (cost ''icmp_sle'' 1 +
    (cost ''sub'' 1 + (mop_array_nth_cost + cost ''if'' 1))))"

lemma Kdeep_parts:
  "cost ''shl'' 1 \<le> Kdeep_choice" "cost ''add'' 1 \<le> Kdeep_choice"
  "cost ''icmp_sle'' 1 \<le> Kdeep_choice" "cost ''sub'' 1 \<le> Kdeep_choice"
  "mop_array_nth_cost \<le> Kdeep_choice" "cost ''if'' 1 \<le> Kdeep_choice"
  unfolding Kdeep_choice_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kdeep_choice: "wfR2 Kdeep_choice"
  unfolding Kdeep_choice_def by simp

lemma wdeep_power:
  assumes pow: "2^j < max_snat LENGTH('l::len2)"
  shows "wpub_pow2 TYPE('l) j \<le> SPECT (emb (\<lambda>r. r = 2^j) (lift_acost (1 *m Kdeep_choice)))"
proof -
  have "j < LENGTH('l) - 1" using pow unfolding max_snat_def by simp
  then have shift: "j < LENGTH('l)" by simp
  show ?thesis unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF shift pow])
    using specc2_K[OF Kdeep_parts(1), of "(<<)" "1::nat" j]
    by (simp only: wpub_shift_one)
qed

lemma wdeep_test_spec:
  assumes fit: "2^j + j + j + h < max_snat LENGTH('l::len2)"
  shows "wdeep_test TYPE('l) cap h j \<le> SPECT
    (emb (\<lambda>r. r = (2^j + j + j + h \<le> cap)) (lift_acost (5 *m Kdeep_choice)))"
proof -
  have pow: "2^j < max_snat LENGTH('l)" using fit by arith
  note P = wdeep_power[OF pow]
  have units: "(5::nat) = 1+(1+(1+(1+1)))" by simp
  show ?thesis unfolding wdeep_test_def units
    apply (rule spec_bindK[OF P], hypsubst)
    apply (rule spec_assertK, use fit in arith)
    apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(2)]], hypsubst)
    apply (rule spec_assertK, use fit in arith)
    apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(2)]], hypsubst)
    apply (rule spec_assertK[OF fit])
    apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(2)]], hypsubst)
    by (rule specc2_K[OF Kdeep_parts(3)])
qed

lemma wdeep_pick:
  "MIf p (RETURN a) (RETURN b) \<le> SPECT
    (emb (\<lambda>r. r = (if p then a else b)) (lift_acost (1 *m Kdeep_choice)))"
  apply (rule mif_K[OF _ _ Kdeep_parts(6), where n=0, simplified add_0])
  by (rule spec_retK, simp)+

lemma wdeep_choice_simr:
  assumes table: "bt = btab_dp (Suc v)" and b: "6 \<le> b" "b \<le> v"
    and fit: "5*b < max_snat LENGTH('l::len2)"
  shows "simr (=) Kdeep_choice (tdeep_choice bt b) (wdeep_choice TYPE('l) bt b)"
proof -
  let ?k = "bits b" and ?h = "bits (b-1)"
  have idx: "b < length bt" "b-1 < length bt"
    using wpub_band_table(1)[OF table] b(2) by arith+
  have lookup: "bt ! b = ?k" "bt ! (b-1) = ?h"
    by (rule wpub_band_table(2)[OF table b(2)], rule wpub_band_table(2)[OF table], use b in arith)
  have nonzero: "1 \<le> b" "1 \<le> ?k" "1 \<le> ?k-1"
    using b(1) deep_exponent_range(3)[OF b(1)] by arith+
  have cap: "b+b < max_snat LENGTH('l)" using fit by arith
  have limits: "2^j+j+j+?h < max_snat LENGTH('l)" if "j \<le> ?k" for j
    by (rule le_less_trans[OF deep_test_fit[OF b(1) that] fit])
  have units: "(18::nat) = 1+(1+(1+(1+(1+(1+(5+(5+(1+1))))))))" by simp
  have diff: "?k - 1 - 1 = ?k - 2" by arith
  show ?thesis
    unfolding simr_def tdeep_choice_time tdeep_choice_value[OF table b]
      choose_exponent_correct[OF b(1), symmetric] choose_exponent_def wdeep_choice_def units
    apply (rule spec_assertK[OF nonzero(1)])
    apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF idx(1) Kdeep_parts(5)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF idx(2) Kdeep_parts(5)]], hypsubst)
    apply (simp only: lookup)
    apply (rule spec_assertK[OF cap])
    apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(2)]], hypsubst)
    apply (rule spec_assertK[OF nonzero(2)])
    apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF nonzero(3)])
    apply (rule spec_bindK[OF specc2_K[OF Kdeep_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF wdeep_test_spec[OF limits[OF order_refl]]], hypsubst)
    apply (rule spec_bindK[OF wdeep_test_spec[OF limits[OF diff_le_self]]], hypsubst)
    apply (rule spec_bindK[OF wdeep_pick], hypsubst)
    apply (simp only: diff)
    by (rule wdeep_pick)
qed

lemmas wdeep_choice_llvm =
  llvm_costed_refinement[OF wdeep_choice_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_choice_simr[unfolded simr_def]]

text \<open>The public word-size condition already covers both tests.
  The bit table is the one built for the outer split.\<close>

lemma deep_public_choice_fit:
  assumes b: "6 \<le> band_bits v"
    and fit: "band_levels v < max_snat LENGTH('l::len2)"
  shows "band_bits v \<le> v" "5*band_bits v < max_snat LENGTH('l)"
proof -
  show "band_bits v \<le> v" by (rule deep_config_index[OF b])
  have "8 * band_bits v < max_snat LENGTH('l)"
    by (rule less_trans[OF less_exp]) (use fit in \<open>simp only: band_levels_pow\<close>)
  then show "5 * band_bits v < max_snat LENGTH('l)" by arith
qed

lemmas wdeep_public_choice_llvm =
  wdeep_choice_llvm[OF _ _ deep_public_choice_fit(1) deep_public_choice_fit(2)]

lemma wdeep_choice_credits:
  "Sum_any (the_acost (ttime (tdeep_choice bt b) *m Kdeep_choice)) = 126"
  unfolding tdeep_choice_time Kdeep_choice_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdeep_choice_llvm wdeep_public_choice_llvm wfR2_Kdeep_choice wdeep_choice_credits})
  then writeln "Restart exponent refinement is oracle-free"
  else error "Unexpected oracle in the restart exponent refinement";
\<close>

end
