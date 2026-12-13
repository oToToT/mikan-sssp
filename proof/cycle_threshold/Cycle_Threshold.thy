section \<open>At most two correction attempts per bit suffice to find a near-critical price\<close>
theory Cycle_Threshold
  imports "Mikan_Cycle_Walks.Cycle_Walks"
begin
hide_const (open) Correctness.cost

definition cycle_bits :: "nat \<Rightarrow> nat" where
  "cycle_bits n = 2 + 3 * bits n"

lemma restore_bit:
  "2*((x::int) div 2^Suc j) \<le> x div 2^j"
  "x div 2^j \<le> 2*(x div 2^Suc j)+1"
proof -
  have a: "x div 2^Suc j = (x div 2^j) div 2"
    by (simp add: zdiv_zmult2_eq[symmetric] ac_simps)
  show "2*(x div 2^Suc j) \<le> x div 2^j" "x div 2^j \<le> 2*(x div 2^Suc j)+1"
    unfolding a by linarith+
qed

lemma cycle_bit_budget:
  "vweight (\<lambda>u v. w u v div 2^j) xs \<le>
     2*vweight (\<lambda>u v. w u v div 2^Suc j) xs + hops xs"
proof (induction xs rule: induct_list012)
  case (3 u v ys)
  show ?case using 3 restore_bit(2)[of "w u v" j] by (simp; linarith)
qed simp_all

context word_scaling
begin

abbreviation "witness_bits \<equiv> cycle_bits (card V)"
abbreviation "witness_scale \<equiv> (2::int)^witness_bits"
abbreviation "witness_count \<equiv> bits W + witness_bits"
definition prefix where "prefix j u v = w u v * witness_scale div 2^j"
definition slack where "slack j h p u v = prefix j u v + h + p u - p v"
definition probe_cost where
  "probe_cost j h p u v = min cap (slack j h p u v - 2)"

definition admissible_price where
  "admissible_price j h p \<longleftrightarrow> (0\<le>h \<and> (\<forall>(u,v)\<in>E. 0 \<le> slack j h p u v))"

definition cheap where
  "cheap j h a \<longleftrightarrow> (\<exists>xs. simple_loop E xs \<and> vweight (prefix j) xs + h*hops xs < a*hops xs)"

definition probe where
  "probe j h p = (if h\<le>2 then (h,p)
    else case fst (correct (probe_cost j h p)) of
        None \<Rightarrow> (h,p) | Some y \<Rightarrow> (h-2,\<lambda>u. p u + y u))"

lemma initial_threshold: "admissible_price witness_count 2 (\<lambda>_.0)"
proof (unfold admissible_price_def, intro conjI ballI, simp, clarify)
  fix u v assume edge: "(u,v)\<in>E"
  have w: "int W < int (2 ^ bits W)" by (simp only: of_nat_less_iff less_two_power_bits)
  have ib: "int W < (2::int)^bits W" using w by simp
  have z: "-(2 ^ bits W) \<le> w u v" using ib lower[OF edge] by linarith
  have "-(2 ^ bits W) * witness_scale \<le> w u v * witness_scale" by (rule mult_right_mono[OF z]) simp
  then have "-(2^witness_count) \<le> w u v * witness_scale" by (simp only: power_add mult_minus_left)
  from zdiv_mono1[OF this, of "2^witness_count"]
  show "0 \<le> slack witness_count 2 (\<lambda>_.0) u v" by (simp add: slack_def prefix_def zdiv_zminus1_eq_if)
qed

lemma double_price:
  assumes ok: "admissible_price (Suc j) h p"
  shows "admissible_price j (2*h) (\<lambda>u. 2*p u)"
proof -
  have a: "0 \<le> slack j (2*h) (\<lambda>u. 2*p u) u v" if e: "(u,v)\<in>E" for u v
  proof -
    have "0 \<le> slack (Suc j) h p u v" using ok e by (auto simp: admissible_price_def)
    then show ?thesis using restore_bit(1)[of "w u v * witness_scale" j]
      unfolding slack_def prefix_def by linarith
  qed
  show ?thesis using a ok unfolding admissible_price_def by auto
qed

lemma double_cheap:
  assumes a: "h\<le>2 \<or> cheap (Suc j) h 3"
  shows "2*h\<le>4 \<or> cheap j (2*h) 7"
proof (cases "h\<le>2")
  case True then show ?thesis by simp
next
  case False
  obtain xs where x: "simple_loop E xs" "vweight (prefix (Suc j)) xs + h*hops xs < 3*hops xs"
    using False a by (auto simp: cheap_def)
  have "vweight (prefix j) xs + (2*h)*hops xs < 7*hops xs"
    using cycle_bit_budget[of "\<lambda>u v. w u v * witness_scale" j xs] x(2)
    unfolding prefix_def[abs_def] mult.assoc by linarith
  then show ?thesis using x(1) by (auto simp: cheap_def)
qed

lemma probe_range:
  assumes ok: "admissible_price j h p" and e: "(u,v)\<in>E"
  shows "-2 \<le> probe_cost j h p u v" "probe_cost j h p u v \<le> cap"
  using ok e unfolding admissible_price_def probe_cost_def by auto

lemma valid_probe:
  assumes ok: "admissible_price j h p" and step: "probe j h p = (h',p')"
  shows "admissible_price j h' p' \<and> (h'\<le>2 \<or> cheap j h' 3 \<or> h'=h-2)"
proof (cases "h\<le>2")
  case True then show ?thesis
    using ok step by (auto simp: probe_def)
next
  case False
  show ?thesis
  proof (cases "fst (correct (probe_cost j h p))")
    case None
    have bad: "\<not>restricted E (probe_cost j h p)"
      using returns[where c="probe_cost j h p"] None probe_range(1)[OF ok] by blast
    have a: "cheap j h 3"
      unfolding cheap_def
      apply (rule clipped_short_loop[OF finite ends _ _ bad, where q="prefix j" and h=h and p=p])
      subgoal by (rule probe_range(1)[OF ok])
      subgoal by (simp add: probe_cost_def slack_def)
      by blast
    show ?thesis
      using ok step a by (simp_all add: probe_def False None)
  next
    case (Some y)
    have eq: "h' = h-2" "p'=(\<lambda>u. p u + y u)" using step by (simp_all add: probe_def False Some)
    have run: "correct (probe_cost j h p) = (Some y,snd (correct (probe_cost j h p)))"
      by (simp only: Some[symmetric] prod.collapse)
    have z: "0 \<le> slack j h' p' u v" if e: "(u,v)\<in>E" for u v
    proof -
      have "u\<in>V" "v\<in>V" using e ends by auto
      then have "y v \<le> y u + probe_cost j h p u v"
        using sound[OF run] e by (simp add: feasible_def)
      then show ?thesis unfolding eq probe_cost_def slack_def by linarith
    qed
    show ?thesis
      using z False eq(1) unfolding admissible_price_def by auto
  qed
qed

lemma probe_cheap:
  assumes ok: "admissible_price j h p" and step: "probe j h p = (h',p')"
    and pre: "h\<le>4 \<or> cheap j h (a+2)" and a: "3\<le>a"
  shows "h'\<le>2 \<or> cheap j h' a"
proof (cases "h'\<le>2")
  case True then show ?thesis by simp
next
  case False note high = False
  have z: "cheap j h' 3 \<or> h'=h-2" using high valid_probe[OF ok step] by blast
  have "cheap j h' a"
  proof (cases "cheap j h' 3")
    case True
    obtain xs where x: "simple_loop E xs" "vweight (prefix j) xs + h'*hops xs < 3*hops xs"
      using True unfolding cheap_def by blast
    have "3*hops xs \<le> a*hops xs" by (rule mult_right_mono[OF a]) simp
    then show ?thesis using x unfolding cheap_def by (intro exI[of _ xs]) auto
  next
    case False
    have eq: "h'=h-2" using z False by blast
    have "cheap j h (a+2)" using eq high pre by auto
    then obtain xs where x: "simple_loop E xs" "vweight (prefix j) xs + h*hops xs < (a+2)*hops xs"
      unfolding cheap_def by blast
    have "vweight (prefix j) xs + h'*hops xs < a*hops xs"
      using x(2) unfolding eq distrib_right left_diff_distrib by linarith
    then show ?thesis using x(1) unfolding cheap_def by blast
  qed
  then show ?thesis by simp
qed

definition threshold_state where
  "threshold_state j h p \<longleftrightarrow> admissible_price j h p \<and> (h\<le>2 \<or> cheap j h 3)"

lemma initial_state: "threshold_state witness_count 2 (\<lambda>_.0)"
  using initial_threshold by (simp add: threshold_state_def)

lemma threshold_step:
  assumes ok: "threshold_state (Suc j) h p"
    and a: "probe j (2*h) (\<lambda>u. 2*p u) = (h1,p1)"
    and b: "probe j h1 p1 = (h2,p2)"
  shows "threshold_state j h2 p2"
proof -
  have p0: "admissible_price j (2*h) (\<lambda>u. 2*p u)" and t0: "2*h\<le>4 \<or> cheap j (2*h) 7"
    using ok double_price double_cheap unfolding threshold_state_def by blast+
  have p1: "admissible_price j h1 p1" using valid_probe[OF p0 a] by blast
  have t1: "h1\<le>2 \<or> cheap j h1 5" by (rule probe_cheap[OF p0 a]) (use t0 in simp_all)
  have "h2\<le>2 \<or> cheap j h2 3" by (rule probe_cheap[OF p1 b]) (use t1 in auto)
  then show ?thesis using valid_probe[OF p1 b] unfolding threshold_state_def by blast
qed

lemma weight_times: "vweight (\<lambda>u v. q u v * b) xs = vweight q xs * b"
  by (induction xs rule: induct_list012) (auto simp: distrib_right)

lemma scale_big:
  "3 * int (card V) * int (card V) * int (card V) < witness_scale"
proof -
  let ?v = "int (card V)"
  have a: "?v < (2::int)^bits (card V)"
    using of_nat_less_iff[where 'a=int, THEN iffD2, OF less_two_power_bits[of "card V"]] by simp
  have "?v^3 \<le> ((2::int)^bits (card V))^3" by (rule power_mono) (use a in auto)
  moreover have "(0::int)<(2^bits (card V))^3" by simp
  ultimately show ?thesis unfolding cycle_bits_def
    by (simp only: mult.commute[of 3 "bits (card V)"] power_add power_mult
        power2_eq_square power3_eq_cube; linarith)
qed

lemma final_value:
  assumes w: "closed_walk E xs"
  shows "vweight (slack 0 h p) xs = vweight w xs * witness_scale + h*hops xs"
proof -
  have q: "prefix 0 = (\<lambda>u v. w u v * witness_scale)" by (rule ext)+ (simp add: prefix_def)
  show ?thesis unfolding slack_def[abs_def] shifted_cycle[OF w] q weight_times by simp
qed

lemma feasible_sum:
  assumes ok: "admissible_price 0 h p" and loop: "closed_walk E xs"
  shows "0 \<le> vweight w xs * witness_scale + h*hops xs"
proof -
  have sub: "set (edges_of xs) \<subseteq> E" using loop by (simp add: closed_walk_def Correctness.walk_def)
  have "0*hops xs \<le> vweight (slack 0 h p) xs"
    by (rule cost_lower) (use sub ok in \<open>auto simp: admissible_price_def\<close>)
  then show ?thesis by (simp only: final_value[OF loop] mult_zero_left)
qed

lemma threshold_high:
  assumes ok: "admissible_price 0 h p" and neg: "\<not>good_cycles"
  shows "3 * int (card V) < h"
proof -
  obtain xs where bad: "closed_walk E xs" "vweight sw xs < 0"
    using neg by (auto simp: good_cycles_def closed_walk_def)
  have "vweight w xs < 0" using bad(2) by (auto simp: weight_times mult_less_0_iff)
  then have "vweight w xs < 0*hops xs" by simp
  then obtain ys where y: "simple_loop E ys" "vweight w ys < 0*hops ys"
    by (rule simple_short[OF bad(1)])
  have yw: "closed_walk E ys" using y(1) by (simp add: simple_loop_def)
  have z: "vweight w ys * witness_scale \<le> -1 * witness_scale"
    by (rule mult_right_mono) (use y(2) in auto)
  have l: "h*hops ys \<le> h*int (card V)"
    by (rule mult_left_mono[OF simple_loop_size(2)[OF y(1) ends finite]]) (use ok in \<open>simp add: admissible_price_def\<close>)
  have hi: "witness_scale \<le> h*int (card V)" using feasible_sum[OF ok yw] z l by linarith
  let ?v = "int (card V)"
  have p: "1 \<le> ?v" using npos by simp
  have q: "3 * ?v * ?v \<le> 3 * ?v * ?v * ?v"
    using mult_left_mono[OF p, of "3 * ?v * ?v"] by simp
  show ?thesis
  proof (rule ccontr)
    assume "\<not>3 * ?v < h"
    then have "h*?v \<le> 3 * ?v * ?v" by (intro mult_right_mono) auto
    then show False using q scale_big hi by linarith
  qed
qed

definition critical where
  "critical h p = {(u,v)\<in>E. slack 0 h p u v < 3 * int (card V)}"

lemma critical_cycle:
  assumes ok: "threshold_state 0 h p" and neg: "\<not>good_cycles"
  obtains xs where "simple_loop (critical h p) xs"
proof -
  have a: "admissible_price 0 h p" and b: "h\<le>2 \<or> cheap 0 h 3"
    using ok unfolding threshold_state_def by blast+
  have "cheap 0 h 3" using threshold_high[OF a neg] npos b by linarith
  then obtain xs where x: "simple_loop E xs" "vweight (prefix 0) xs + h*hops xs < 3*hops xs"
    unfolding cheap_def by blast
  have w: "closed_walk E xs" using x(1) unfolding simple_loop_def by blast
  have t: "vweight (slack 0 h p) xs < 3 * int (card V)"
    using x(2) simple_loop_size(2)[OF x(1) ends finite]
    unfolding slack_def[abs_def] shifted_cycle[OF w] by linarith
  have sub: "set (edges_of xs) \<subseteq> E" using w by (simp add: closed_walk_def Correctness.walk_def)
  have z: "slack 0 h p u v < 3 * int (card V)" if e: "(u,v)\<in>set (edges_of xs)" for u v
  proof -
    have "slack 0 h p u v + 0 * int (length xs - 2) \<le> vweight (slack 0 h p) xs"
      by (rule cost_one_big[OF e order_refl]) (use sub a in \<open>auto simp: admissible_price_def\<close>)
    then show ?thesis using t by simp
  qed
  show thesis by (rule that) (use x(1) z sub in \<open>auto simp: critical_def simple_loop_def closed_walk_def Correctness.walk_def\<close>)
qed

lemma critical_sub: "critical h p \<subseteq> E"
  by (auto simp: critical_def)

lemma critical_original:
  assumes "simple_loop (critical h p) xs"
  shows "simple_loop E xs"
  using assms critical_sub[of h p] unfolding simple_loop_def closed_walk_def Correctness.walk_def by blast

lemma critical_value:
  assumes s: "simple_loop (critical h p) xs"
  shows "vweight w xs * witness_scale + h*hops xs < 3 * int (card V)*hops xs"
proof -
  let ?a = "3 * int (card V)"
  have sub: "set (edges_of xs) \<subseteq> critical h p"
    using s by (simp add: simple_loop_def closed_walk_def Correctness.walk_def)
  have pos: "0<hops xs" using simple_loop_size(1)[OF critical_original[OF s] ends finite] .
  have c: "closed_walk E xs" using critical_original[OF s] by (simp add: simple_loop_def)
  have "(-(?a-1))*hops xs \<le> vweight (\<lambda>u v. slack 0 h p u v * -1) xs"
    by (rule cost_lower) (use sub in \<open>auto simp: critical_def dest!: subsetD\<close>)
  then show ?thesis unfolding weight_times final_value[OF c] left_diff_distrib mult_minus_left
    using pos by (simp only: mult_minus_right mult_1_right; linarith)
qed

lemma critical_negative:
  assumes a: "admissible_price 0 h p" and neg: "\<not>good_cycles" and s: "simple_loop (critical h p) xs"
  shows "vweight w xs < 0"
proof -
  have "3 * int (card V)*hops xs \<le> h*hops xs"
    by (rule mult_right_mono[OF less_imp_le[OF threshold_high[OF a neg]]]) simp
  then have "vweight w xs * witness_scale < 0" using critical_value[OF s] by linarith
  then show ?thesis by (auto simp: mult_less_0_iff)
qed

text \<open>A strict gap below one unit of the cross product.  This step uses
  integrality only after the last bit, so all earlier probes can use
  the same correction routine as ordinary scaling.\<close>
theorem critical_minimum_mean:
  assumes a: "admissible_price 0 h p" and s: "simple_loop (critical h p) xs" and t: "simple_loop E ys"
  shows "vweight w xs * hops ys \<le> vweight w ys * hops xs"
proof -
  let ?x = "hops xs" and ?y = "hops ys" and ?v = "int (card V)"
  note x = simple_loop_size[OF critical_original[OF s] ends finite]
  note y = simple_loop_size[OF t ends finite]
  have loop: "closed_walk E ys" using t by (simp add: simple_loop_def)
  have xy: "3 * ?v * ?x * ?y \<le> 3 * ?v * ?v * ?v"
    by (intro mult_mono x y) auto
  have ex: "(vweight w xs * witness_scale + h*?x)*?y < 3 * ?v * ?x * ?y"
    by (rule mult_strict_right_mono[OF critical_value[OF s] y(1)])
  have ey: "0 \<le> (vweight w ys * witness_scale + h*?y)*?x"
    by (rule mult_nonneg_nonneg[OF feasible_sum[OF a loop]]) simp
  have sep: "(vweight w xs * ?y - vweight w ys * ?x) * witness_scale < witness_scale"
    using ex ey xy scale_big unfolding distrib_right left_diff_distrib
    by (simp only: mult_ac; linarith)
  show ?thesis
  proof (rule ccontr)
    assume "\<not>vweight w xs * ?y \<le> vweight w ys * ?x"
    then have "1 \<le> vweight w xs * ?y - vweight w ys * ?x" by linarith
    then have "1 * witness_scale \<le> (vweight w xs * ?y - vweight w ys * ?x)*witness_scale"
      by (rule mult_right_mono) simp
    then show False using sep by simp
  qed
qed

lemma critical_test:
  assumes e: "(u,v)\<in>E"
  shows "(u,v)\<in>critical h p \<longleftrightarrow> probe_cost 0 h p u v < 3 * int (card V) - 2"
  using e by (auto simp: critical_def probe_cost_def min_def split: if_splits)

end

end
