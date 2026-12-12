section \<open>Choosing the restart exponent from two bit lengths\<close>
theory Deep_Choice
  imports "Mikan_Deep.Deep_Parameters" "Mikan_RAM.Public_RAM" Deep_Audit
begin

text \<open>Write \<open>k = bits b\<close>. The maximal admissible restart count
  \<open>2^e\<close> lies strictly above \<open>b/3\<close> and at most at \<open>2*b\<close>.
  It therefore suffices to test \<open>k\<close> and \<open>k-1\<close> in that order.
  If both tests fail, \<open>k-2\<close> is the answer. The tests themselves
  compare exponents, so they never need to store \<open>2^(2^k)\<close>.\<close>

definition choose_exponent :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "choose_exponent b k h =
     (if 2^k + k + k + h \<le> b + b then k
      else if 2^(k-1) + (k-1) + (k-1) + h \<le> b + b then k-1
      else k-2)"

lemma deep_shift_test:
  fixes b a d :: nat
  assumes pos: "0 < b"
  shows "2^a * b \<le> 2^d \<longleftrightarrow> a + bits (b-1) \<le> d"
proof
  assume ok: "2^a * b \<le> 2^d"
  have "2^a * 1 \<le> 2^a * b" by (rule mult_le_mono2) (use pos in simp)
  also have "\<dots> \<le> 2^d" by (rule ok)
  finally have "2^a \<le> (2::nat)^d" by (simp only: mult_1_right)
  then have ad: "a \<le> d" by simp
  have "2^d = (2::nat)^a * 2^(d-a)" using ad by (simp flip: power_add)
  then have "b \<le> 2^(d-a)" using ok by simp
  then have "b - 1 < 2^(d-a)" using pos by arith
  then show "a + bits (b-1) \<le> d" using ad bits_le_of_less[of "b-1" "d-a"] by arith
next
  assume small: "a + bits (b-1) \<le> d"
  have "b \<le> 2^bits (b-1)" using less_two_power_bits[of "b-1"] by arith
  then have "2^a * b \<le> 2^a * 2^bits (b-1)" by (rule mult_le_mono2)
  also have "\<dots> = 2^(a + bits (b-1))" by (rule power_add[symmetric])
  also have "\<dots> \<le> 2^d" by (rule power_increasing[OF small]) simp
  finally show "2^a * b \<le> 2^d" .
qed

lemma deep_candidate:
  fixes b j :: nat
  assumes b: "0 < b"
  shows "2^(2^j)*(2^j)^2*b \<le> (2^b)^2 \<longleftrightarrow> 2^j+j+j+bits (b-1) \<le> b+b"
  using deep_shift_test[OF b, of "2^j+j+j" "b+b"]
  by (simp only: power_add power2_eq_square mult.assoc)

lemma deep_exponent_range:
  assumes b: "6 \<le> b"
  shows "bits b \<le> deep_exponent b + 2" "deep_exponent b \<le> bits b" "3 \<le> bits b"
proof -
  let ?e = "deep_exponent b"
  note choice = deep_exponent_choice[OF b]
  interpret D: deep_parameters b ?e "2^b" "(2^b)^8" "16*(2^b)^2" "2^?e"
    by (rule deep_parameters.intro[OF b choice(1) refl refl refl refl choice(2)])
  have maximal: "\<And>j. 2 \<le> j \<Longrightarrow> 2^(2^j)*(2^j)^2*b \<le> (2^b)^2 \<Longrightarrow> (2::nat)^j \<le> 2^?e"
    by (rule choice(3))
  note bounds = D.admissible_exponent_bounds[OF maximal]
  have "b < 2^(?e+2)" using bounds(1) by (simp add: power_add; arith)
  then show "bits b \<le> ?e + 2" by (rule bits_le_of_less)
  have "(2::nat)^?e < 2^Suc (bits b)" using bounds(2) less_two_power_bits[of b]
    by (simp only: power_Suc; arith)
  then show "?e \<le> bits b" by (simp del: power_Suc)
  have "(4::nat) < 2^bits b" using b less_two_power_bits[of b] by arith
  then have low: "(2::nat)^2 < 2^bits b" by simp
  have "2 < bits b" by (rule power_less_imp_less_exp[OF _ low]) simp
  then show "3 \<le> bits b" by arith
qed

theorem choose_exponent_correct:
  assumes b: "6 \<le> b"
  shows "choose_exponent b (bits b) (bits (b-1)) = deep_exponent b"
proof -
  let ?k = "bits b" and ?h = "bits (b-1)" and ?e = "deep_exponent b"
  let ?test = "\<lambda>j. (2::nat)^j + j + j + ?h \<le> b + b"
  have pos: "0 < b" using b by arith
  note choice = deep_exponent_choice[OF b]
  note range = deep_exponent_range[OF b]
  have ok: "?test ?e" by (rule deep_candidate[OF pos, THEN iffD1, OF choice(2)])
  have maximal: "j \<le> ?e" if "2 \<le> j" "?test j" for j
    using choice(3)[OF that(1) deep_candidate[OF pos, THEN iffD2, OF that(2)]] by simp
  show ?thesis
  proof (cases "?test ?k")
    case True
    have eq: "?k = ?e" using maximal[OF _ True] range by arith
    show ?thesis unfolding choose_exponent_def if_P[OF True] by (rule eq)
  next
    case False
    have ek: "?e \<noteq> ?k" using False ok by metis
    show ?thesis
    proof (cases "?test (?k-1)")
      case True
      have eq: "?k-1 = ?e" using maximal[OF _ True] range ek by arith
      show ?thesis unfolding choose_exponent_def if_not_P[OF False] if_P[OF True] by (rule eq)
    next
      case fail: False
      have "?e \<noteq> ?k - 1" using fail ok by metis
      then have "?k-2 = ?e" using range ek by arith
      then show ?thesis by (simp only: choose_exponent_def if_not_P[OF False] if_not_P[OF fail])
    qed
  qed
qed

lemma choice_word_bounds:
  assumes b: "6 \<le> b"
  shows "2^bits b \<le> 2*b" "bits b \<le> b" "bits (b-1) \<le> b"
proof -
  have pos: "0 < b" using b by arith
  have step: "bits b = Suc (bits b - 1)" using bits_pos[OF pos] by simp
  have "2 ^ bits b = (2::nat) * 2^(bits b - 1)" by (subst step) (rule power_Suc)
  then show "2^bits b \<le> 2*b" using mult_le_mono2[OF two_power_bits_le[OF pos], of 2] by simp
  show "bits b \<le> b" by (rule bits_le_of_less, rule less_exp)
  show "bits (b-1) \<le> b" by (rule bits_le_of_less) (use less_exp[of b] in arith)
qed


lemma deep_config_index:
  assumes b: "6 \<le> band_bits v"
  shows "band_bits v \<le> v"
proof -
  have d: "(bits (bits v - 1) - 1) div 8 \<le> bits (bits v - 1) - 1" by (rule div_le_dividend)
  have inner: "bits (bits v - 1) - 1 \<le> v - 1"
    by (rule order_trans[OF diff_le_self], rule order_trans[OF bits_le], rule diff_le_mono[OF bits_le])
  have "band_bits v \<le> Suc (v - 1)"
    unfolding band_bits_def by (rule Suc_le_mono[THEN iffD2, OF order_trans[OF d inner]])
  then show "band_bits v \<le> v" using b by (cases v) simp_all
qed

subsection \<open>Counted program\<close>

definition tdeep_test :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool tick" where
  "tdeep_test cap h j = do {
    p \<leftarrow> step 1 ((2::nat)^j);
    x \<leftarrow> step 1 (p+j);
    y \<leftarrow> step 1 (x+j);
    z \<leftarrow> step 1 (y+h);
    step 1 (z \<le> cap) }"

definition tdeep_choice :: "nat list \<Rightarrow> nat \<Rightarrow> nat tick" where
  "tdeep_choice bt b = do {
    i \<leftarrow> step 1 (b-1);
    k \<leftarrow> step 1 (bt ! b);
    h \<leftarrow> step 1 (bt ! i);
    cap \<leftarrow> step 1 (b+b);
    j \<leftarrow> step 1 (k-1);
    l \<leftarrow> step 1 (j-1);
    high \<leftarrow> tdeep_test cap h k;
    mid \<leftarrow> tdeep_test cap h j;
    best \<leftarrow> step 1 (if mid then j else l);
    step 1 (if high then k else best) }"

lemma tdeep_choice_time: "ttime (tdeep_choice bt b) = 18"
  by (simp add: tdeep_choice_def tdeep_test_def)

lemma tdeep_choice_value:
  assumes table: "bt = btab_dp (Suc v)" and b: "6 \<le> b" "b \<le> v"
  shows "tval (tdeep_choice bt b) = deep_exponent b"
proof -
  have lookup: "bt ! b = bits b" "bt ! (b-1) = bits (b-1)"
    unfolding table by (rule btab_dp[of "Suc v", THEN conjunct2, THEN spec, THEN mp], use b in arith)+
  have show_diff2: "n - 1 - 1 = n - 2" for n :: nat by arith
  show ?thesis
    by (simp only: tdeep_choice_def tdeep_test_def lookup tick_simps
          choose_exponent_correct[OF b(1), symmetric] choose_exponent_def
          show_diff2)
qed

lemma deep_test_fit:
  assumes b: "6 \<le> b" and j: "j \<le> bits b"
  shows "2^j + j + j + bits (b-1) \<le> 5*b"
proof -
  have "(2::nat)^j \<le> 2^bits b" by (rule power_increasing[OF j]) simp
  then show ?thesis using j choice_word_bounds[OF b] by linarith
qed

lemma tdeep_choice_mag:
  assumes table: "bt = btab_dp (Suc v)" and b: "6 \<le> b" "b \<le> v"
  shows "tmag (tdeep_choice bt b) \<le> 5*b"
proof -
  have lookup: "bt ! b = bits b" "bt ! (b-1) = bits (b-1)"
    unfolding table by (rule btab_dp[of "Suc v", THEN conjunct2, THEN spec, THEN mp], use b in arith)+
  have test: "tmag (tdeep_test cap (bits (b-1)) j) \<le> 5*b" if "j \<le> bits b" for cap j
    using deep_test_fit[OF b(1) that]
    by (simp only: tdeep_test_def tmag_simps tick_simps max.bounded_iff mag_simps; arith)
  have small: "bits b \<le> 5*b" "bits (b-1) \<le> 5*b" "b-1 \<le> 5*b" "b+b \<le> 5*b"
    using choice_word_bounds[OF b(1)] by arith+
  have pick: "(if P then a else d) \<le> 5*b" if "a \<le> 5*b" "d \<le> 5*b"
    for P a d using that by (cases P) simp_all
  have dec: "x - 1 \<le> 5*b" if "x \<le> 5*b" for x using that by arith
  show ?thesis
    by (simp only: tdeep_choice_def lookup tmag_simps tick_simps max.bounded_iff mag_simps
        test[OF order_refl] test[OF diff_le_self] small dec pick; simp)
qed

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name tdeep_choice};
  val _ = if null (Thm_Deps.all_oracles @{thms tdeep_choice_time tdeep_choice_value tdeep_choice_mag})
    then () else error "Unexpected oracle in the restart exponent proof";
\<close>

end
