section \<open>Charging only the reachable compact graph and the unsaved bits\<close>
theory Active_Rate
  imports "Mikan_Cycle_Rate.Cycle_Words"
begin
hide_const (open) Correctness.cost

text \<open>The input scans remain linear in the original dimensions. For the
  rest use the compact dimensions and maximum negative magnitude.
  The exponent h counts certified low bits of path differences.\<close>

definition active_log :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "active_log r W h = grid_log (real r * real W / 2^h)"

definition active_work :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "active_work r e W h = real (e+1) * grid_order r * active_log r W h"

definition active_growth :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "active_growth n m r e W h = 1 + real n + real m + active_work r e W h"

lemma active_nonneg: "0 \<le> active_work r e W h"
  unfolding active_work_def active_log_def
  by (intro mult_nonneg_nonneg) (simp_all add: grid_log_def)

context unbounded_compaction
begin

lemma distinct_pair_bound: "length C \<le> rN*rN"
proof -
  let ?pairs = "map (\<lambda>(u,v,w). (u,v)) C"
  have keys: "length C = card (set ?pairs)"
    using distinct_card[OF record_keys[OF ns(1) reached]] by simp
  have sub: "set ?pairs \<subseteq> {..<rN} \<times> {..<rN}"
  proof
    fix e assume "e\<in>set ?pairs"
    then obtain i j w where ij: "(i,j,w)\<in>set C" "e=(i,j)" by auto
    show "e\<in>{..<rN} \<times> {..<rN}" using ij D.lift_edge[OF ij(1)] by auto
  qed
  show ?thesis using card_mono[OF _ sub] by (simp add: keys)
qed

lemma active_volume: "rvol \<le> 3 * min (length C) (rN*rN) + 1"
  using vol_le n_le_arcs distinct_pair_bound by arith

lemma active_grid:
  "grid_bill rvol \<le> 2^54 * (real (length C+1) * grid_order rN)"
proof -
  have N: "0 < rN" using ns by simp
  have "grid_bill rvol \<le> real (3 * min (length C) (rN*rN) + 1) * grid_input_rate rN"
    by (rule grid_volume_input[OF _ active_volume]) (use N in simp)
  also have "\<dots> \<le> (4 * real (length C+1)) * (2^52 * grid_order rN)"
    apply (rule mult_mono[OF _ grid_input_rate_log[OF N]])
    subgoal using distinct_pair_bound by (simp add: min_def; linarith)
    by (simp_all add: grid_input_rate_def)
  also have "\<dots> = 2^54 * (real (length C+1) * grid_order rN)"
    by (simp only: mult_ac; simp)
  finally show ?thesis .
qed

lemma active_rounds:
  assumes h: "h \<le> P.H.G.saved"
  shows "real (P.round_count+1) \<le> 5 * active_log rN rW h"
proof -
  let ?x = "real rN * real rW"
  have eq: "log 2 (?x / 2^h) = log 2 ?x - real h"
    using ns(2) P.H.G.wpos by (simp add: log_divide log_nat_power)
  have k: "1 \<le> active_log rN rW h" "log 2 (?x / 2^h) \<le> active_log rN rW h"
    by (simp_all add: active_log_def grid_log_def)
  show ?thesis using P.S.rounds_log[unfolded card_lessThan] k eq of_nat_mono[OF h, where 'a=real]
    by (simp only: of_nat_add of_nat_1; linarith)
qed

lemma active_inside:
  assumes h: "h \<le> P.H.G.saved"
  shows "real inside_cost \<le> 2^90 * active_work rN (length C) rW h"
proof -
  have "real inside_cost \<le> 2^32 * grid_bill rvol * real (P.round_count+1)"
    using of_nat_mono[OF inside_nat, where 'a=real]
    by (simp add: scale_units_real distrib_left del: of_nat_sum)
  also have "\<dots> \<le> 2^32 * (2^54 * (real (length C+1) * grid_order rN)) * (5 * active_log rN rW h)"
    by (intro mult_mono active_grid active_rounds[OF h]) (simp_all add: grid_bill_def del: of_nat_sum)
  also have "\<dots> = (2^32 * 2^54 * 5) * active_work rN (length C) rW h"
    by (simp only: active_work_def mult_ac)
  also have "\<dots> \<le> 2^90 * active_work rN (length C) rW h"
    by (rule mult_right_mono[OF _ active_nonneg]) simp
  finally show ?thesis .
qed

lemma active_cycle_rounds:
  "real (cycle_rounds+1) \<le> 11 * active_log rN rW 0"
proof -
  let ?x = "real rN * real rW"
  have l: "1 \<le> real rN" "1 \<le> real rW" using P.npos P.H.G.wpos by simp_all
  have "real rN \<le> ?x" "real rW \<le> ?x"
    using mult_left_mono[OF l(2), of "real rN"] mult_right_mono[OF l(1), of "real rW"] by simp_all
  then have a: "log 2 (real rN) \<le> log 2 ?x" "log 2 (real rW) \<le> log 2 ?x"
    using l by (intro log_mono; linarith)+
  have b: "1 \<le> active_log rN rW 0" "log 2 ?x \<le> active_log rN rW 0"
    by (simp_all add: active_log_def grid_log_def)
  show ?thesis using bits_le_log_plus_one[OF P.npos] bits_le_log_plus_one[OF P.H.G.wpos] a b
    unfolding cycle_bits_def by (simp only: of_nat_add of_nat_mult of_nat_numeral of_nat_1; linarith)
qed

lemma active_cycle_inside:
  "real cycle_inside_cost \<le> 2^94 * active_work rN (length C) rW 0"
proof -
  have "real cycle_inside_cost \<le> 2^35 * grid_bill rvol * real (cycle_rounds+1)"
    using of_nat_mono[OF cycle_inside_nat, where 'a=real]
    by (simp add: scale_units_real distrib_left del: of_nat_sum)
  also have "\<dots> \<le> 2^35 * (2^54 * (real (length C+1) * grid_order rN)) * (11 * active_log rN rW 0)"
    by (intro mult_mono active_grid active_cycle_rounds) (simp_all add: grid_bill_def del: of_nat_sum)
  also have "\<dots> = (2^35 * 2^54 * 11) * active_work rN (length C) rW 0"
    by (simp only: active_work_def mult_ac)
  also have "\<dots> \<le> 2^94 * active_work rN (length C) rW 0"
    by (rule mult_right_mono[OF _ active_nonneg]) simp
  finally show ?thesis .
qed

definition active_saved where "active_saved = P.H.G.saved"

abbreviation witness_saved where
  "witness_saved \<equiv> (if reachable_negative_cycle A source then 0 else active_saved)"

lemma active_entry_price:
  assumes d: "dfs_data.dfs A source = Some ([],rev ns,ord)" and h: "h \<le> active_saved"
  shows "real (public_time n A source) \<le> 2^91 * active_growth n (length A) rN (length C) rW h"
proof -
  have eq: "search_cost n A source = inside_cost"
    by (simp only: search_cost_def wf if_True d option.case prod.case rev_rev_ident)
  have "real (search_cost n A source) \<le> 2^90 * (1 + active_work rN (length C) rW h)"
    unfolding eq by (rule order_trans[OF active_inside[OF h[unfolded active_saved_def]]], rule mult_left_mono) simp_all
  then show ?thesis unfolding public_time_def active_growth_def
    by (rule total_time_arithmetic[OF _ active_nonneg])
qed

lemma active_witness_price:
  assumes d: "dfs_data.dfs A source = Some ([],rev ns,ord)"
  shows "real (witness_time n A source) \<le>
    2^95 * active_growth n (length A) rN (length C) rW witness_saved"
proof -
  let ?z = "active_work rN (length C) rW witness_saved"
  have z: "0 \<le> ?z" by (rule active_nonneg)
  have s: "witness_saved \<le> active_saved" by simp
  have r: "real (recovery_cost n A source) \<le> 33 * real n + 37 * real (length A) + 27 + 2^94 * ?z"
  proof (cases "grid_public n A source = Some Negative_Cycle")
    case False then show ?thesis using z by (simp add: recovery_cost_def; linarith)
  next
    case True
    have neg: "reachable_negative_cycle A source"
      using grid_public_correct(2)[OF True] by (simp add: correct_shortest_paths_def)
    show ?thesis using active_cycle_inside by (simp add: neg recovery_cost_def True d)
  qed
  show ?thesis using active_entry_price[OF d s] z r
    unfolding witness_time_def active_growth_def by (simp add: distrib_left; linarith)
qed

theorem active_instructions:
  assumes d: "dfs_data.dfs A source = Some ([],rev ns,ord)"
  shows "real (Sum_any (the_acost (entry_credits n A source))) \<le>
    (2^91 * real entry_units) * active_growth n (length A) rN (length C) rW active_saved"
    "real (Sum_any (the_acost (witness_credits n A source))) \<le>
    (2^95 * real cycle_units) * active_growth n (length A) rN (length C) rW witness_saved"
proof -
  show "real (Sum_any (the_acost (entry_credits n A source))) \<le>
    (2^91 * real entry_units) * active_growth n (length A) rN (length C) rW active_saved"
    using mult_right_mono[OF active_entry_price[OF d order_refl], of "real entry_units"]
    unfolding entry_credits_def sum_credits_mult of_nat_mult
    by (simp only: mult_ac of_nat_0_le_iff)
  show "real (Sum_any (the_acost (witness_credits n A source))) \<le>
    (2^95 * real cycle_units) * active_growth n (length A) rN (length C) rW witness_saved"
    using mult_right_mono[OF active_witness_price[OF d], of "real cycle_units"]
    unfolding witness_credits_def sum_credits_mult of_nat_mult
    by (simp only: mult_ac of_nat_0_le_iff)
qed

end

text \<open>For a valid input the DFS prefix supplies all parameters in the
  previous theorem. On invalid input the credits are linear.\<close>

theorem compact_instruction_bound:
  assumes valid: "valid_unbounded_input n A s"
  obtains ns ord h where
    "unbounded_compaction n A s ns" "dfs_data.dfs A s = Some ([],rev ns,ord)"
    "h = unbounded_compaction.active_saved A ns"
    "real (Sum_any (the_acost (entry_credits n A s))) \<le>
      (2^91 * real entry_units) * active_growth n (length A) (length ns)
        (length (weighted_records A ns)) (weight_bound (weighted_records A ns)) h"
    "real (Sum_any (the_acost (witness_credits n A s))) \<le>
      (2^95 * real cycle_units) * active_growth n (length A) (length ns)
        (length (weighted_records A ns)) (weight_bound (weighted_records A ns))
        (if reachable_negative_cycle A s then 0 else h)"
proof -
  obtain ns ord where C: "unbounded_compaction n A s ns" and d: "dfs_data.dfs A s = Some ([],rev ns,ord)"
    by (rule tpub_prepare_ready[OF valid]) (blast intro: that)
  show thesis by (rule that[OF C d refl unbounded_compaction.active_instructions[OF C d]])
qed

theorem invalid_witness_credits:
  assumes invalid: "\<not>valid_unbounded_input n A s"
  shows "Sum_any (the_acost (witness_credits n A s)) = (33*n + 40*length A + 33)*cycle_units"
proof -
  have neg: "grid_public n A s \<noteq> Some Negative_Cycle" using grid_public_correct(1)[of n A s] invalid by blast
  show ?thesis using invalid neg
    by (simp add: witness_credits_def witness_time_def sum_credits_mult public_time_def
        search_cost_def recovery_cost_def algebra_simps)
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms compact_instruction_bound invalid_witness_credits})
 then () else error "Oracle in compact time bound"\<close>

end
