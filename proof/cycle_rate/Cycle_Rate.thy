section \<open>Recovering a certificate within the SSSP time bound\<close>
theory Cycle_Rate
  imports "Mikan_Cycle_Entry.Cycle_Entry"
begin
hide_const (open) Correctness.cost

lemma cycle_work:
  "cycle_ids_cost n m v W + 25*n + 52 * m + 36 \<le>
   8 * (compact_cost n m v W (bits W + cycle_bits n) + 23*n + 52 * m + 35)"
proof -
  let ?k = "bits W + cycle_bits n"
  have p: "probe_bit_cost n m v + 1 \<le> 8 * (iteration_cost n m v + 1)"
    unfolding probe_bit_cost_def attempt_cost_def iteration_cost_def distrib_left by linarith
  have t: "?k * (probe_bit_cost n m v + 1) \<le> 8 * (?k * (iteration_cost n m v + 1))"
    using mult_le_mono2[OF p, of ?k] by (simp only: mult_ac)
  show ?thesis unfolding cycle_ids_cost_def threshold_cost_def probe_loop_cost_def
      compact_cost_def scales_cost_def
    using t bits_le[of n] by (simp only: distrib_left; linarith)
qed

context unbounded_compaction
begin

abbreviation "cycle_rounds \<equiv> bits rW + cycle_bits rN"

lemma cycle_inside_nat: "cycle_inside_cost \<le> 2^35 * scale_units rvol * (cycle_rounds+1)"
proof -
  note inside = inside_estimate[OF P.npos rows_volume le_add1 P.units_linear[unfolded length_map],
    of rW "cycle_bits rN"]
  show ?thesis unfolding cycle_inside_cost_def rvol
    by (rule order_trans[OF cycle_work], rule order_trans[OF mult_le_mono2[OF inside]], simp add: mult_ac)
qed

lemma cycle_log_rounds:
  "real (cycle_rounds+1) \<le> 11 * grid_log (real n * real (weight_bound A))"
proof -
  let ?x = "real rN * real rW" and ?y = "real n * real (weight_bound A)"
  have xy: "?x \<le> ?y" by (intro mult_mono) (use compact_vertex_count wb_le in simp_all)
  have l: "1 \<le> real rN" "1 \<le> real rW" using P.npos P.H.G.wpos by simp_all
  have "real rN \<le> ?x" "real rW \<le> ?x"
    using mult_left_mono[OF l(2), of "real rN"] mult_right_mono[OF l(1), of "real rW"] by simp_all
  then have a: "log 2 (real rN) \<le> log 2 ?y" "log 2 (real rW) \<le> log 2 ?y"
    using xy l by (intro log_mono; linarith)+
  have b: "1 \<le> grid_log ?y" "log 2 ?y \<le> grid_log ?y" by (simp_all add: grid_log_def)
  show ?thesis using bits_le_log_plus_one[OF P.npos] bits_le_log_plus_one[OF P.H.G.wpos] a b
    unfolding cycle_bits_def by (simp only: of_nat_add of_nat_mult of_nat_numeral of_nat_1; linarith)
qed

lemma cycle_inside_log:
  assumes nonempty: "A\<noteq>[]"
  shows "real cycle_inside_cost \<le> 2^94 * (real (min (length A) (n*n)) *
     grid_order n * grid_log (real n * real (weight_bound A)))"
proof -
  let ?m = "min (length A) (n*n)"
  let ?L = "grid_order n"
  let ?J = "grid_log (real n * real (weight_bound A))"
  have p: "0 \<le> ?L" "0 \<le> ?J" by (simp_all add: grid_log_def)
  have q: "0 \<le> real ?m * ?L * ?J" by (intro mult_nonneg_nonneg p) simp
  have n: "0<n" using valid by arith
  have k: "1 \<le> ?m" using nonempty n by (simp add: Suc_le_eq)
  have m: "real (3 * ?m + 1) \<le> 4 * real ?m"
    using of_nat_mono[OF k, where 'a=real] by (simp only: of_nat_add of_nat_numeral of_nat_mult of_nat_1; linarith)
  have "real cycle_inside_cost \<le> 2^35 * grid_bill rvol * real (cycle_rounds+1)"
    using of_nat_mono[OF cycle_inside_nat, where 'a=real]
    by (simp add: scale_units_real distrib_left del: of_nat_sum)
  also have "\<dots> \<le> 2^35 * (real (3 * ?m + 1) * grid_input_rate n) * (11 * ?J)"
    by (intro mult_mono grid_volume_input[OF _ compact_volume_count] cycle_log_rounds)
       (use n p in \<open>simp_all add: grid_input_rate_def grid_bill_def del: of_nat_sum\<close>)
  also have "\<dots> \<le> 2^35 * (4 * real ?m * (2^52 * ?L)) * (11 * ?J)"
    by (intro mult_mono m grid_input_rate_log[OF n]) (use p in \<open>simp_all add: grid_input_rate_def\<close>)
  also have "\<dots> = 2^35 * 4 * 2^52 * 11 * (real ?m * ?L * ?J)" by (simp only: mult_ac)
  also have "\<dots> \<le> 2^94 * (real ?m * ?L * ?J)"
    by (rule mult_right_mono[OF _ q]) simp
  finally show ?thesis .
qed

end

lemma recovery_nonempty:
  assumes neg: "grid_public n A s = Some Negative_Cycle"
  obtains ns where "unbounded_compaction n A s ns" "A \<noteq> []"
    "recovery_cost n A s = 33*n + 37*length A + 27 + unbounded_compaction.cycle_inside_cost A ns"
proof -
  have valid: "valid_unbounded_input n A s" using grid_public_correct(1)[of n A s] neg by blast
  obtain v zs where loop: "is_arc_walk A v zs v" "walk_weight zs < 0"
    using grid_public_correct(2)[OF neg] unfolding correct_shortest_paths_def
    by (auto simp: reachable_negative_cycle_def)
  have a: "A \<noteq> []" using loop by (cases zs; auto simp: walk_weight_def split: prod.splits)
  obtain ns where c: "unbounded_compaction n A s ns" "\<exists>ord. dfs_data.dfs A s = Some ([],rev ns,ord)"
    by (rule tpub_prepare_ready[OF valid]) (blast intro: that)
  obtain ord where d: "dfs_data.dfs A s = Some ([],rev ns,ord)" using c(2) by blast
  show thesis by (rule that[OF c(1) a])
    (simp only: recovery_cost_def if_P[OF neg] d option.case prod.case rev_rev_ident)
qed

theorem witness_time_log:
  "real (witness_time n A s) \<le> 2^95 * public_growth n (length A) (weight_bound A)"
proof -
  let ?z = "real (min (length A) (n*n)) *
     grid_order n * grid_log (real n * real (weight_bound A))"
  have z: "0 \<le> ?z" by (intro mult_nonneg_nonneg) (simp_all add: grid_log_def)
  have r: "real (recovery_cost n A s) \<le> 33 * real n + 37 * real (length A) + 27 + 2^94 * ?z"
  proof (cases "grid_public n A s = Some Negative_Cycle")
    case False then show ?thesis using z by (simp add: recovery_cost_def; linarith)
  next
    case True
    obtain ns where c: "unbounded_compaction n A s ns" "A \<noteq> []"
       "recovery_cost n A s = 33*n + 37*length A + 27 + unbounded_compaction.cycle_inside_cost A ns"
      by (rule recovery_nonempty[OF True]) (rule that)
    show ?thesis using unbounded_compaction.cycle_inside_log[OF c(1,2)] by (simp add: c(3))
  qed
  show ?thesis using public_time_log[of n A s] z r
    unfolding witness_time_def public_growth_def by (simp add: distrib_left; linarith)
qed

definition witness_credits where "witness_credits n A s = witness_time n A s *m Kcycle_code"

abbreviation "cycle_units \<equiv> Sum_any (the_acost Kcycle_code)"

theorem witness_instruction_bound:
  "wfR2 (witness_credits n A s)"
  "real (Sum_any (the_acost (witness_credits n A s))) \<le>
     (2^95 * real cycle_units) * public_growth n (length A) (weight_bound A)"
proof -
  show "wfR2 (witness_credits n A s)" unfolding witness_credits_def
    by (rule wfR2_costmult[OF wfR2_Kcycle_code])
  note r = mult_right_mono[OF witness_time_log, of "real cycle_units"]
  show "real (Sum_any (the_acost (witness_credits n A s))) \<le>
     (2^95 * real cycle_units) * public_growth n (length A) (weight_bound A)"
    unfolding witness_credits_def sum_credits_mult of_nat_mult
    using r[of n A s] by (simp only: mult_ac of_nat_0_le_iff)
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms witness_llvm witness_instruction_bound})
  then () else error "Oracle in the cost of reporting a cycle"\<close>

end
