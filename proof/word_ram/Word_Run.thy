section \<open>Running the metered word program on an edge list\<close>
theory Word_Run
  imports Word_Code
begin
hide_const (open) Correctness.cost

definition step_run where
  "step_run TYPE('w::len2) n A s f =
    run (costed_call (of_nat n::'w word) (of_nat (length A)) (of_nat s)
       (input_handle (length A))) (flat_input TYPE('w) A f)"

lemma room_from_space:
  assumes pos: "row_stride \<le> b" and space: "b * (ram_size n A s + T) < max_snat LENGTH('w::len2)"
  shows "rows_fit TYPE('w) (length A + T)"
  unfolding rows_fit_def
  by (rule le_less_trans[OF _ space], rule mult_le_mono[OF pos]) (simp add: ram_size_def)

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

text \<open>The input occupies the first rows of otherwise arbitrary memory. The LLVM run
  starts with the same edges in one block.\<close>

lemma word_simulation:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and r: "step_rate \<le> b"
    and run: "witness_run TYPE('w) n A s = SUCC p c h"
    and wf: "wfR2 c" and space: "b * (ram_size n A s + charges c) < max_snat LENGTH('w)"
  obtains u V t where "step_run TYPE('w) n A s f = SUCC u V t"
      "reply_rel p u" "materializes h t" "unat (high_water t) \<le> length A + charges c"
      "V \<le> step_rate * (1 + charges c)"
proof -
  let ?in = "flat_input TYPE('w) A f"
  let ?ys = "word_edges A::'w word_edge list"
  let ?p = "array_base ?ys"
  have fit: "rows_fit TYPE('w) (length A + charges c)" by (rule room_from_space[OF step_rows[OF r] space])
  have st: "materializes (array_memory ?ys) ?in"
    by (rule input_state, rule rows_fit_mono[OF fit]) simp
  have size: "unat (high_water ?in) = length A"
    by (simp add: flat_input_def small_word[OF witness_inputs(2)[OF w]])
  have room: "room_for ?in c" unfolding room_for_def size by (rule fit)
  have lim: "charges c < max_snat LENGTH('w)" by (rule step_room(1)[OF r space])
  note spec = word_program_refines[where n="of_nat n::'w word" and m="of_nat (length A)"
     and s="of_nat s" and p="?p"]
  show thesis
    apply (rule word_simD[OF spec run[unfolded witness_run_def] wf lim st room])
    subgoal for u V t
      by (rule that[where u=u and V=V and t=t])
         (simp_all only: input_handle_eq size step_run_def distrib_left mult_1_right add.commute[of step_rate])
    done
qed

text \<open>The result, the preserved input and the step count are stated in terms of the word
  program alone. T is the charge of the LLVM run. The same charges bound the final
  allocation frontier, even though release reclaims no addresses.\<close>

theorem word_step_execution:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and r: "step_rate \<le> b"
  obtains z V t T where
    "step_run TYPE('w) n A s f = SUCC z V t"
    "witness_contract n A s (ram_answer t n z)"
    "ram_edges t (input_handle (length A)) (length A) = A"
    "V \<le> step_rate * (1+T)"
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
  obtain z V t where out: "step_run TYPE('w) n A s f = SUCC z V t"
      "reply_rel p z" "materializes h t" "unat (high_water t) \<le> length A + charges c"
      "V \<le> step_rate * (1 + charges c)"
    by (rule word_simulation[OF w r ok wf space])
  have blocks: "unat (num_blocks t) \<le> unat (high_water t)"
    by (rule materialized_shape[OF out(3)])
  have fit: "rows_fit TYPE('w) (unat (high_water t))"
    by (rule rows_fit_mono[OF room_from_space[OF step_rows[OF r] space] out(4)])
  show thesis by (rule that[OF out(1) read_ram_result[OF out(3) rep out(2) answer]
      preserved_edges[OF out(3) input witness_inputs(4)[OF w]] out(5) time space out(4) blocks fit])
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms word_step_execution})
  then () else error "Oracle in the run of the word program"\<close>

end
