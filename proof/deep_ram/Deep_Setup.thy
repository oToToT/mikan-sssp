section \<open>Preparing the deep split and testing a region\<close>
theory Deep_Setup
  imports Deep_Choice "Mikan_Deep.Deep_Rows"
begin

text \<open>The four words store the volume threshold, the exponent, the
  number of division levels and the restart limit. A zero threshold
  selects the band solver for the whole graph. We compute the tuple once,
  before scaling, and reuse it for all regions and all scales.\<close>

type_synonym deep_config = "nat \<times> nat \<times> nat \<times> nat"

definition deep_config_of :: "nat \<Rightarrow> deep_config" where
  "deep_config_of b = (if 6 \<le> b then
    ((2^b)^4, deep_exponent b, 2^deep_exponent b, 2^(2^deep_exponent b))
    else (0,0,0,0))"

definition tdeep_setup :: "nat list \<Rightarrow> nat \<Rightarrow> deep_config tick" where
  "tdeep_setup bt b = do {
    enabled \<leftarrow> step 1 (6 \<le> b);
    _ \<leftarrow> step 1 ();
    if enabled then do {
      e \<leftarrow> tdeep_choice bt b;
      tau \<leftarrow> step 1 (2^e);
      fuel \<leftarrow> step 1 (2^tau);
      twice \<leftarrow> step 1 (b+b);
      four \<leftarrow> step 1 (twice+twice);
      cutoff \<leftarrow> step 1 (2^four);
      tret (cutoff,e,tau,fuel) }
    else tret (0,0,0,0) }"

lemma deep_config_powers:
  assumes b: "6 \<le> b"
  shows "deep_exponent b \<le> b" "(2::nat)^deep_exponent b \<le> 2*b"
    "(2::nat)^(2^deep_exponent b) \<le> 2^(8*b)" "(2::nat)^(b+b+(b+b)) \<le> 2^(8*b)"
proof -
  note k = deep_exponent_range(2)[OF b]
  show "deep_exponent b \<le> b" by (rule order_trans[OF k bits_le])
  have "(2::nat)^deep_exponent b \<le> 2^bits b" by (rule power_increasing[OF k]) simp
  then show tau: "(2::nat)^deep_exponent b \<le> 2*b" by (rule order_trans[OF _ choice_word_bounds(1)[OF b]])
  show "(2::nat)^(2^deep_exponent b) \<le> 2^(8*b)" by (rule power_increasing) (use tau in arith, simp)
  show "(2::nat)^(b+b+(b+b)) \<le> 2^(8*b)" by (rule power_increasing) (arith, simp)
qed

lemma tdeep_setup_time: "ttime (tdeep_setup bt b) = (if 6 \<le> b then 25 else 2)"
  by (simp add: tdeep_setup_def tdeep_choice_time)

lemma tdeep_setup_value:
  assumes table: "bt = btab_dp (Suc v)"
  shows "tval (tdeep_setup bt (band_bits v)) = deep_config_of (band_bits v)"
proof (cases "6 \<le> band_bits v")
  case True
  have four: "(2::nat)^(b+b+(b+b)) = (2^b)^4" for b
    by (simp only: power_mult[symmetric]; simp)
  show ?thesis
    by (simp only: tdeep_setup_def tick_simps True if_True deep_config_of_def four
          tdeep_choice_value[OF table True deep_config_index[OF True]])
qed (simp add: deep_config_of_def tdeep_setup_def)

lemma tdeep_setup_mag:
  assumes table: "bt = btab_dp (Suc v)"
  shows "tmag (tdeep_setup bt (band_bits v)) \<le> band_levels v"
proof (cases "6 \<le> band_bits v")
  case True
  let ?b = "band_bits v"
  note idx = deep_config_index[OF True]
  note e = tdeep_choice_value[OF table True idx]
  have lim: "8*?b < band_levels v" unfolding band_levels_pow by (rule less_exp)
  have small: "tmag (tdeep_choice bt ?b) \<le> band_levels v"
      "deep_exponent ?b \<le> band_levels v" "2^deep_exponent ?b \<le> band_levels v"
      "?b+?b \<le> band_levels v" "?b+?b+(?b+?b) \<le> band_levels v"
    using tdeep_choice_mag[OF table True idx] deep_config_powers(1,2)[OF True] lim by linarith+
  have big: "2^(2^deep_exponent ?b) \<le> band_levels v" "2^(?b+?b+(?b+?b)) \<le> band_levels v"
    unfolding band_levels_pow by (rule deep_config_powers(3,4)[OF True])+
  show ?thesis
    by (simp only: tdeep_setup_def True if_True tick_simps tmag_simps mag_simps e
        max.bounded_iff big small; simp)
qed (simp add: tdeep_setup_def)

text \<open>Once the graph has passed the global test, each nonempty
  region needs just a scan of its distinct vertices and a comparison.\<close>

definition tdeep_region :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool tick" where
  "tdeep_region mass vs cutoff = do {
    total \<leftarrow> Tick.tsum 2 ((!) mass) vs 0;
    step 1 (cutoff \<le> total) }"

lemma tdeep_region_time: "ttime (tdeep_region mass vs cutoff) = 2 * length vs + 2"
  by (simp add: tdeep_region_def tsum_eq)

context word_rows
begin

lemma deep_region_mass:
  assumes dis: "distinct vs" and sub: "set vs \<subseteq> V"
  shows "sum_list (map ((!) masses) vs) \<le> volume" "length vs \<le> N"
proof -
  show "sum_list (map ((!) masses) vs) \<le> volume"
    unfolding sum_list_distinct_conv_sum_set[OF dis]
    by (rule sum_mono2[OF _ sub]) simp_all
  show "length vs \<le> N" using card_mono[OF _ sub] distinct_card[OF dis] by simp
qed

lemma tdeep_region_value:
  assumes table: "bt = btab_dp (Suc volume)" and dis: "distinct vs"
  shows "(if 6 \<le> bandb then tval (tdeep_region masses vs (fst (tval (tdeep_setup bt bandb))))
          else False) = deep_enabled (set vs)"
  by (simp only: tdeep_setup_value[OF table] deep_config_of_def tdeep_region_def tsum_eq
        tick_simps deep_enabled_def sum_list_distinct_conv_sum_set[OF dis]; simp)

lemma tdeep_region_mag:
  assumes dis: "distinct vs" and sub: "set vs \<subseteq> V"
  shows "tmag (tdeep_region masses vs cutoff) \<le> volume"
  using deep_region_mass(1)[OF dis sub] by (simp add: tdeep_region_def tsum_eq)

end

ML_val \<open>
  val _ = List.app (Deep_Audit.check @{context}) [@{const_name tdeep_setup}, @{const_name tdeep_region}];
  val _ = if null (Thm_Deps.all_oracles @{thms tdeep_setup_time tdeep_setup_value tdeep_setup_mag
      tdeep_region_time word_rows.tdeep_region_value word_rows.tdeep_region_mag})
    then () else error "Unexpected oracle in deep setup";
\<close>

end
