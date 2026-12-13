section \<open>Computing the batched depth and cutoff on a word RAM\<close>
theory Batch_Setup
  imports "Mikan_Batch.Batch_Public" "Mikan_Deep_RAM.Deep_Setup"
begin

text \<open>Writing h for the bit length of (b - 1), the test on
  powers of two reduces to 2 e + h at most 2 b. Thus a table lookup
  and a division suffice. Only the final cutoff needs a long shift.\<close>

lemma batch_choice_exact:
  assumes b: "6 \<le> b"
  shows "batch_exponent b = (b+b-bits (b-1)) div 2"
proof -
  let ?e = "batch_exponent b" and ?h = "bits (b-1)"
  note p = batch_exponent_choice[OF b]
  have bp: "0 < b" using b by arith
  have test: "(2^j)^2*b \<le> (2^b)^2 \<longleftrightarrow> j+j+?h \<le> b+b" for j
    using deep_shift_test[OF bp, of "j+j" "b+b"] by (simp only: power2_eq_square power_add)
  have lo: "?e+?e+?h \<le> b+b" using p(2) test by blast
  have upper: "(2^b)^2 < (2^Suc ?e)^2*b" using p(3) by (simp add: power_mult_distrib mult_ac)
  then have hi: "b+b < Suc ?e + Suc ?e + ?h" using test[of "Suc ?e"] by arith
  show ?thesis using lo hi by presburger
qed

lemma batch_cutoff_fit:
  assumes b: "6 \<le> band_bits v"
  shows "batch_exponent (band_bits v) \<le> band_bits v"
    "2 * (2::nat)^batch_exponent (band_bits v) \<le> bits v - 1"
    "(2::nat)^(2 * 2^batch_exponent (band_bits v)) \<le> v"
proof -
  let ?b = "band_bits v" and ?e = "batch_exponent (band_bits v)"
  show e: "?e \<le> ?b" unfolding batch_choice_exact[OF b] by presburger
  have k: "?b + 1 \<le> bits (bits v - 1) - 1"
  proof -
    have "(?b-1)*8 \<le> bits (bits v-1)-1" unfolding band_bits_def by simp
    then show ?thesis using b by arith
  qed
  have pos: "0 < bits v-1" using k bits_le[of "bits v-1"] by arith
  have "2 * 2^?e = (2::nat)^Suc ?e" by simp
  also have "\<dots> \<le> 2^(bits (bits v-1)-1)" by (rule power_increasing) (use e k in arith, simp)
  also have "\<dots> \<le> bits v - 1" by (rule two_power_bits_le[OF pos])
  finally show tau: "2 * (2::nat)^?e \<le> bits v - 1" .
  have vp: "0 < v" using pos bits_le[of v] by arith
  show "(2::nat)^(2 * 2^?e) \<le> v"
    by (rule order_trans[OF power_increasing[OF tau] two_power_bits_le[OF vp]]) simp
qed


definition batch_config_of :: "nat \<Rightarrow> deep_config" where
  "batch_config_of b = (if 6 \<le> b then
      (2^(2*2^batch_exponent b), batch_exponent b, 2^batch_exponent b, Suc (3*batch_exponent b))
    else (0,0,0,0))"

definition tbatch_setup :: "nat list \<Rightarrow> nat \<Rightarrow> deep_config tick" where
  "tbatch_setup bt b = do {
    enabled \<leftarrow> step 1 (6 \<le> b);
    _ \<leftarrow> step 1 ();
    if enabled then do {
      i \<leftarrow> step 1 (b-1);
      h \<leftarrow> step 1 (bt ! i);
      a \<leftarrow> step 1 (b+b);
      k \<leftarrow> step 1 (a-h);
      e \<leftarrow> step 1 (k div 2);
      tau \<leftarrow> step 1 (2^e);
      twice \<leftarrow> step 1 (tau+tau);
      cutoff \<leftarrow> step 1 (2^twice);
      j \<leftarrow> step 1 (3*e);
      count \<leftarrow> step 1 (j+1);
      tret (cutoff,e,tau,count) }
    else tret (0,0,0,0) }"

lemma tbatch_setup_time: "ttime (tbatch_setup bt b) = (if 6 \<le> b then 12 else 2)"
  by (simp add: tbatch_setup_def)

lemma batch_table:
  assumes table: "bt = btab_dp (Suc v)" and active: "6 \<le> band_bits v"
  shows "bt ! (band_bits v-1) = bits (band_bits v-1)"
    "(band_bits v+band_bits v-bt ! (band_bits v-1)) div 2 = batch_exponent (band_bits v)"
proof -
  show eq: "bt ! (band_bits v-1) = bits (band_bits v-1)"
    unfolding table by (rule btab_dp[of "Suc v", THEN conjunct2, THEN spec, THEN mp])
      (use deep_config_index[OF active] in arith)
  show "(band_bits v+band_bits v-bt ! (band_bits v-1)) div 2 = batch_exponent (band_bits v)"
    unfolding eq by (rule batch_choice_exact[OF active, symmetric])
qed

lemma tbatch_setup_value:
  assumes table: "bt = btab_dp (Suc v)"
  shows "tval (tbatch_setup bt (band_bits v)) = batch_config_of (band_bits v)"
proof (cases "6 \<le> band_bits v")
  case True
  show ?thesis
    by (simp only: tbatch_setup_def tick_simps True if_True batch_config_of_def
          batch_table(2)[OF table True]; simp)
qed (simp add: batch_config_of_def tbatch_setup_def)

lemma batch_setup_bounds:
  fixes b :: nat
  assumes b: "6 \<le> b" "b = band_bits v"
  shows "b+b \<le> band_levels v" "bits (b-1) \<le> b+b"
    "2^batch_exponent b \<le> v" "2^batch_exponent b + 2^batch_exponent b \<le> v"
    "2^(2^batch_exponent b + 2^batch_exponent b) \<le> v"
    "3*batch_exponent b + 1 \<le> band_levels v"
proof -
  have lim: "8*b < band_levels v" unfolding band_levels_pow b(2) by (rule less_exp)
  note p = batch_cutoff_fit[OF b(1)[unfolded b(2)], folded b(2)]
  show "b+b \<le> band_levels v" "bits (b-1) \<le> b+b" "3*batch_exponent b + 1 \<le> band_levels v"
    using lim p(1) bits_le[of "b-1"] by arith+
  show "2^batch_exponent b \<le> v" "2^batch_exponent b + 2^batch_exponent b \<le> v"
    using p(2) bits_le[of v] by arith+
  show "2^(2^batch_exponent b + 2^batch_exponent b) \<le> v" using p(3) by (simp only: mult_2)
qed

lemma tbatch_setup_mag:
  assumes table: "bt = btab_dp (Suc v)"
  shows "tmag (tbatch_setup bt (band_bits v)) \<le> max v (band_levels v)"
proof (cases "6 \<le> band_bits v")
  case True
  let ?b = "band_bits v" and ?e = "batch_exponent (band_bits v)" and ?h = "bt ! (band_bits v-1)"
  let ?M = "max v (band_levels v)"
  note bound = batch_setup_bounds[OF True refl]
  have small: "?b-1 \<le> ?M" "?h \<le> ?M" "?b+?b \<le> ?M" "?b+?b-?h \<le> ?M" "?e \<le> ?M"
      "3*?e \<le> ?M" "3*?e + 1 \<le> ?M" "2^?e \<le> ?M" "2^?e+2^?e \<le> ?M" "2^(2^?e+2^?e) \<le> ?M"
    using bound batch_table(1)[OF table True] by arith+
  show ?thesis
    by (simp only: tbatch_setup_def True if_True tick_simps tmag_simps mag_simps batch_table(2)[OF table True]
        max.bounded_iff small; simp)
qed (simp add: tbatch_setup_def)

context word_rows
begin

lemma batch_region_value:
  assumes b: "6 \<le> bandb" and vs: "distinct vs"
  shows "tval (tdeep_region masses vs (fst (batch_config_of bandb))) = batch_enabled (set vs)"
  by (simp add: tdeep_region_def batch_config_of_def batch_enabled_def b sum_list_distinct_conv_sum_set[OF vs])

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name tbatch_setup};
  val _ = if null (Thm_Deps.all_oracles @{thms tbatch_setup_time tbatch_setup_value tbatch_setup_mag
      word_rows.batch_region_value}) then () else error "Unexpected oracle in batched setup";
\<close>

end
