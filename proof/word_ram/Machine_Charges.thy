section \<open>Realized time on the compact reachable subgraph\<close>
theory Machine_Charges
  imports Machine_Run "Mikan_Active_Rate.Row_Modulus"
begin

lemma machine_charges:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and pos: "row_stride \<le> b"
    and run: "machine_run TYPE('w) n A s f = SUCC r T t"
  shows "T \<le> charges (witness_credits n A s)"
proof -
  obtain u x c h where src: "witness_run TYPE('w) n A s = SUCC u c h"
      "c \<le> witness_credits n A s"
    by (rule witness_succeeds[OF w]) blast
  note le = spent_sum_le[OF src(2) witness_instruction_bound(1)]
  have space: "b * (ram_size n A s + charges c) < max_snat LENGTH('w)"
    by (rule le_less_trans[OF _ witness_fits(3)[OF w]])
       (unfold witness_space_def, intro mult_le_mono2 add_left_mono le(2))
  show ?thesis
    apply (rule machine_simulation[OF w pos src(1) le(1) space, where f=f])
    using le(2) run by simp
qed

theorem machine_compact_time:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and pos: "row_stride \<le> b"
    and run: "machine_run TYPE('w) n A s f = SUCC r T t" and valid: "valid_unbounded_input n A s"
  obtains ns ord h where "unbounded_compaction n A s ns"
    "dfs_data.dfs A s = Some ([],rev ns,ord)" "h = unbounded_compaction.active_saved A ns"
    "real T \<le> (2^95 * 823294) * active_growth n (length A) (length ns)
        (length (weighted_records A ns)) (weight_bound (weighted_records A ns))
        (if reachable_negative_cycle A s then 0 else h)"
proof -
  have bound: "real T \<le> real (charges (witness_credits n A s))"
    using machine_charges[OF w pos run] by simp
  show thesis
    apply (rule compact_instruction_bound[OF valid])
    subgoal for ns ord h
      apply (rule that[of ns ord h])
      apply assumption+
      by (rule order_trans[OF bound]) (simp only: cycle_total of_nat_numeral)
    done
qed

lemma machine_rejection_time:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and pos: "row_stride \<le> b"
    and run: "machine_run TYPE('w) n A s f = SUCC r T t" and invalid: "\<not>valid_unbounded_input n A s"
  shows "T \<le> (33*n + 40*length A + 33)*823294"
  by (rule machine_charges[OF w pos run, unfolded invalid_witness_credits[OF invalid] cycle_total])

ML_val \<open>if null (Thm_Deps.all_oracles @{thms machine_compact_time machine_rejection_time})
  then () else error "Oracle in compact word machine time bounds"\<close>

end
