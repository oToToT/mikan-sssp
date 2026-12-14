section \<open>Running the complete solver on word-indexed arrays\<close>
theory Machine_Run
  imports Word_Interface
begin

definition machine_run where
  "machine_run TYPE('w::len2) n A s f =
     run (machine_solver (of_nat n::'w word) (of_nat (length A)) (of_nat s)
        (input_handle (length A))) (flat_input TYPE('w) A f)"

lemma room_from_space:
  assumes pos: "row_stride \<le> b" and space: "b * (ram_size n A s + T) < max_snat LENGTH('w::len2)"
  shows "rows_fit TYPE('w) (length A + T)"
  unfolding rows_fit_def
  by (rule le_less_trans[OF _ space], rule mult_le_mono[OF pos]) (simp add: ram_size_def)

lemma machine_simulation:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)"
    and pos: "row_stride \<le> b"
    and run: "witness_run TYPE('w) n A s = SUCC r c h"
    and wf: "wfR2 c" and space: "b * (ram_size n A s + charges c) < max_snat LENGTH('w)"
  obtains u t where "machine_run TYPE('w) n A s f = SUCC u (charges c) t"
      "reply_rel r u" "materializes h t" "unat (high_water t) \<le> length A + charges c"
proof -
  let ?in = "flat_input TYPE('w) A f"
  let ?ys = "word_edges A::'w word_edge list"
  let ?p = "array_base ?ys"
  have fit: "rows_fit TYPE('w) (length A + charges c)" by (rule room_from_space[OF pos space])
  have st: "materializes (array_memory ?ys) ?in"
    by (rule input_state, rule rows_fit_mono[OF fit]) simp
  have size: "unat (high_water ?in) = length A"
    by (simp add: flat_input_def small_word[OF witness_inputs(2)[OF w]])
  have room: "room_for ?in c" unfolding room_for_def size by (rule fit)
  note spec = machine_refines[where n="of_nat n::'w word" and m="of_nat (length A)"
     and s="of_nat s" and p="?p"]
  show thesis
    apply (rule ram_run[OF spec run[unfolded witness_run_def] wf st room])
    subgoal for u t
      by (rule that[where u=u and t=t]) (simp_all only: input_handle_eq size machine_run_def)
    done
qed

text \<open>The postcondition, the preserved input and the total time are
  stated entirely in terms of the RAM program. The same charges also
  bound the final allocation frontier, even though release reclaims
  no addresses.\<close>

theorem word_machine_execution:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and pos: "row_stride \<le> b"
  obtains r T t where
    "machine_run TYPE('w) n A s f = SUCC r T t"
    "witness_contract n A s (ram_answer t n r)"
    "ram_edges t (input_handle (length A)) (length A) = A"
    "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "b * (ram_size n A s + T) < max_snat LENGTH('w)"
    "unat (high_water t) \<le> length A + T" "unat (num_blocks t) \<le> unat (high_water t)"
    "rows_fit TYPE('w) (unat (high_water t))"
proof (rule witness_reply[OF w])
  fix p c h
  assume ok: "witness_run TYPE('w) n A s = SUCC p c h"
    and rep: "readable_reply h p" and answer: "witness_contract n A s (read_witness h p)"
    and input: "stored_block h (array_base (word_edges A)) (word_edges A::'w word_edge list)"
    and wf: "wfR2 c"
    and time: "real (charges c) \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    and space: "b * (ram_size n A s + charges c) < max_snat LENGTH('w)"
  obtain r t where out: "machine_run TYPE('w) n A s f = SUCC r (charges c) t"
      "reply_rel p r" "materializes h t" "unat (high_water t) \<le> length A + charges c"
    by (rule machine_simulation[OF w pos ok wf space])
  have blocks: "unat (num_blocks t) \<le> unat (high_water t)"
    by (rule materialized_shape[OF out(3)])
  have fit: "rows_fit TYPE('w) (unat (high_water t))"
    by (rule rows_fit_mono[OF room_from_space[OF pos space] out(4)])
  show thesis by (rule that[OF out(1) read_ram_result[OF out(3) rep out(2) answer]
      preserved_edges[OF out(3) input witness_inputs(4)[OF w]] time space out(4) blocks fit])
qed

corollary input64_machine:
  assumes input: "input64 n A s"
  obtains r T t where
    "machine_run TYPE(1024) n A s f = SUCC r T t"
    "witness_contract n A s (ram_answer t n r)"
    "ram_edges t (input_handle (length A)) (length A) = A"
    "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "2^64 * (ram_size n A s + T) < max_snat LENGTH(1024)"
    "unat (high_water t) \<le> length A + T" "unat (num_blocks t) \<le> unat (high_water t)"
    "rows_fit TYPE(1024) (unat (high_water t))"
  by (rule word_machine_execution[OF input64_width[OF input]]) (simp add: row_stride_def bank_count_def, rule that)

ML_val \<open>if null (Thm_Deps.all_oracles @{thms word_machine_execution input64_machine})
  then () else error "Oracle in word-addressed execution theorem"\<close>

end
