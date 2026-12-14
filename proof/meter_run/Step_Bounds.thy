section \<open>Step bounds for the word program including evaluation\<close>
theory Step_Bounds
  imports "Mikan_Meter_Program.Metered_Code" "Mikan_Word_RAM.Machine_Charges"
begin
hide_const (open) Correctness.cost

definition step_run where
  "step_run TYPE('w::len2) n A s f =
    run (costed_call (of_nat n::'w word) (of_nat (length A)) (of_nat s)
       (input_handle (length A))) (flat_input TYPE('w) A f)"

lemma step_rate_value: "step_rate = 2^18"
  by (simp add: step_rate_def)

lemma step_rows: "step_rate \<le> b \<Longrightarrow> row_stride \<le> b"
  by (rule order_trans[of _ step_rate]) (simp_all add: step_rate_def row_stride_def bank_count_def)

lemma step_room:
  assumes r: "step_rate \<le> b"
    and space: "b * (ram_size n A s + T) < max_snat LENGTH('w::len2)"
  shows "T < max_snat LENGTH('w)" "step_rate * (1+T) < max_snat LENGTH('w)"
proof -
  have bound: "step_rate * (1+T) < max_snat LENGTH('w)"
    by (rule le_less_trans[OF mult_le_mono[OF r] space]) (simp add: ram_size_def add.commute)
  have one: "1 \<le> step_rate" by (simp add: step_rate_def)
  have "T \<le> step_rate * (1+T)"
    using mult_le_mono[OF one order.refl, of "1+T"] by simp
  then show "T < max_snat LENGTH('w)" by (rule le_less_trans[OF _ bound])
  show "step_rate * (1+T) < max_snat LENGTH('w)" by (rule bound)
qed

lemma costed_steps:
  assumes row: "machine_run TYPE('w::len2) n A s f = SUCC r T t"
    and lim: "T < max_snat LENGTH('w)"
  obtains V where "step_run TYPE('w) n A s f = SUCC r V t" "V \<le> step_rate * (1+T)"
proof (rule meterD[OF costed_call_sim row[unfolded machine_run_def] lim])
  fix V
  assume ok: "run (costed_call (of_nat n::'w word) (of_nat (length A)) (of_nat s)
     (input_handle (length A))) (flat_input TYPE('w) A f) = SUCC r V t"
    and time: "V \<le> step_rate * T + step_rate"
  show thesis by (rule that[OF ok[folded step_run_def]])
    (simp only: distrib_left mult_1_right add.commute[of step_rate] time)
qed

lemma step_bound:
  assumes cost: "V \<le> step_rate * (1+T)" and bill: "real T \<le> g"
  shows "real V \<le> 2^18 * (1+g)"
proof -
  have real: "real V \<le> real (step_rate*(1+T))" using cost by (simp only: of_nat_le_iff)
  have eq: "real (step_rate * (1+T)) = 2^18 * (1 + real T)"
    by (simp add: step_rate_def)
  show ?thesis by (rule order_trans[OF real[unfolded eq]],
      rule mult_left_mono, rule add_left_mono[OF bill]) simp
qed

text \<open>The two executions below have identical results and final
  memory, down to the unused cells. V includes evaluating functions,
  transferring fields, control and initialization. T is the charge
  inherited from the timed LLVM run.\<close>

theorem word_step_execution:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and reserve: "step_rate \<le> b"
  obtains r V t T where
    "step_run TYPE('w) n A s f = SUCC r V t"
    "witness_contract n A s (ram_answer t n r)"
    "ram_edges t (input_handle (length A)) (length A) = A"
    "real V \<le> 2^18 * (1 + 2^95 * 823294 * public_growth n (length A) (weight_bound A))"
    "V < max_snat LENGTH('w)"
    "machine_run TYPE('w) n A s f = SUCC r T t" "V \<le> step_rate * (1+T)"
    "b * (ram_size n A s + T) < max_snat LENGTH('w)"
    "unat (high_water t) \<le> length A + T" "unat (num_blocks t) \<le> unat (high_water t)"
    "rows_fit TYPE('w) (unat (high_water t))"
proof (rule word_machine_execution[OF w step_rows[OF reserve], where f=f])
  fix r T t
  assume run: "machine_run TYPE('w) n A s f = SUCC r T t"
    and out: "witness_contract n A s (ram_answer t n r)"
    and kept: "ram_edges t (input_handle (length A)) (length A) = A"
    and time: "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    and space: "b * (ram_size n A s + T) < max_snat LENGTH('w)"
    and addr: "unat (high_water t) \<le> length A + T" "unat (num_blocks t) \<le> unat (high_water t)"
      "rows_fit TYPE('w) (unat (high_water t))"
  note room = step_room[OF reserve space]
  obtain V where v: "step_run TYPE('w) n A s f = SUCC r V t" "V \<le> step_rate * (1+T)"
    by (rule costed_steps[OF run room(1)])
  show thesis by (rule that[OF v(1) out kept step_bound[OF v(2) time]
      le_less_trans[OF v(2) room(2)] run v(2) space addr])
qed

lemma realized_steps:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and reserve: "step_rate \<le> b"
    and run: "step_run TYPE('w) n A s f = SUCC r V t"
  obtains T where "machine_run TYPE('w) n A s f = SUCC r T t" "V \<le> step_rate * (1+T)"
proof -
  obtain q U u T where v: "step_run TYPE('w) n A s f = SUCC q U u"
    and t: "machine_run TYPE('w) n A s f = SUCC q T u" "U \<le> step_rate * (1+T)"
    by (rule word_step_execution[OF w reserve, where f=f], rule that, assumption+)
  have eq: "q=r" "U=V" "u=t" using v run by simp_all
  show thesis by (rule that[OF t[unfolded eq]])
qed

theorem step_compact_time:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and reserve: "step_rate \<le> b"
    and run: "step_run TYPE('w) n A s f = SUCC r V t" and valid: "valid_unbounded_input n A s"
  obtains ns ord h where "unbounded_compaction n A s ns"
    "dfs_data.dfs A s = Some ([],rev ns,ord)" "h = unbounded_compaction.active_saved A ns"
    "real V \<le> 2^18 * (1 + 2^95 * 823294 * active_growth n (length A) (length ns)
        (length (weighted_records A ns)) (weight_bound (weighted_records A ns))
        (if reachable_negative_cycle A s then 0 else h))"
proof -
  obtain T where row: "machine_run TYPE('w) n A s f = SUCC r T t" "V \<le> step_rate * (1+T)"
    by (rule realized_steps[OF w reserve run])
  show thesis by (rule machine_compact_time[OF w step_rows[OF reserve] row(1) valid])
     (rule that, assumption+, rule step_bound[OF row(2)], assumption)
qed

lemma step_rejection_time:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and reserve: "step_rate \<le> b"
    and run: "step_run TYPE('w) n A s f = SUCC r V t" and invalid: "\<not>valid_unbounded_input n A s"
  shows "V \<le> step_rate * (1 + (33*n + 40*length A + 33)*823294)"
proof -
  obtain T where row: "machine_run TYPE('w) n A s f = SUCC r T t" "V \<le> step_rate * (1+T)"
    by (rule realized_steps[OF w reserve run])
  show ?thesis by (rule order_trans[OF row(2)],
    rule mult_le_mono2, rule add_left_mono,
    rule machine_rejection_time[OF w step_rows[OF reserve] row(1) invalid])
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms word_step_execution step_compact_time step_rejection_time})
  then () else error "Oracle in evaluation time bounds"\<close>

end
