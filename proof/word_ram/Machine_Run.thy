section \<open>Running the complete solver on word-indexed arrays\<close>
theory Machine_Run
  imports Word_Interface
begin

definition machine_run where
  "machine_run TYPE('w::len2) n A s =
     run (machine_solver (of_nat n::'w word) (of_nat (length A)) (of_nat s)
        (input_handle (length A))) (input_store TYPE('w) A)"

lemma machine_simulation:
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)"
    and pos: "b\<ge>1"
    and run: "witness_run TYPE('w) n A s = SUCC r c h"
    and wf: "wfR2 c" and space: "b * (ram_size n A s + charges c) < max_snat LENGTH('w)"
  obtains u t where "machine_run TYPE('w) n A s = SUCC u (charges c) t"
      "reply_rel r u" "stores h t" "unat (frontier t) \<le> length A + charges c"
proof -
  let ?in = "input_store TYPE('w) A"
  let ?ys = "word_edges A::'w word_edge list"
  let ?p = "array_base ?ys"
  have st: "stores (array_memory ?ys) ?in"
    unfolding stores_def by (intro conjI input_banks input_table[OF witness_inputs(2)[OF w]])
  have size: "unat (frontier ?in) = length A"
    by (simp add: input_store_def small_word[OF witness_inputs(2)[OF w]])
  have more: "ram_size n A s + charges c \<le> b * (ram_size n A s + charges c)"
    using mult_le_mono1[OF pos, of "ram_size n A s + charges c"] by simp
  have room: "room_for ?in c"
    using le_less_trans[OF more space] unfolding room_for_def size ram_size_def by arith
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
  assumes w: "witness_width b n A s \<le> LENGTH('w::len2)" and pos: "1\<le>b"
  obtains r T t where
    "machine_run TYPE('w) n A s = SUCC r T t"
    "witness_contract n A s (ram_answer t n r)"
    "ram_edges t (input_handle (length A)) (length A) = A"
    "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "b * (ram_size n A s + T) < max_snat LENGTH('w)"
    "unat (frontier t) \<le> length A + T" "unat (allocated t) \<le> unat (frontier t)"
    "banks_fit t"
proof (rule witness_reply[OF w])
  fix p c h
  assume ok: "witness_run TYPE('w) n A s = SUCC p c h"
    and rep: "readable_reply h p" and answer: "witness_contract n A s (read_witness h p)"
    and input: "stored_block h (array_base (word_edges A)) (word_edges A::'w word_edge list)"
    and wf: "wfR2 c"
    and time: "real (charges c) \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    and space: "b * (ram_size n A s + charges c) < max_snat LENGTH('w)"
  obtain r t where out: "machine_run TYPE('w) n A s = SUCC r (charges c) t"
      "reply_rel p r" "stores h t" "unat (frontier t) \<le> length A + charges c"
    by (rule machine_simulation[OF w pos ok wf space])
  have tbl: "word_table (heap_blocks h) t" and fit: "banks_fit t"
    using out(3) by (simp_all add: stores_def)
  have blocks: "unat (allocated t) \<le> unat (frontier t)"
    using table_shape(1,2)[OF tbl] by simp
  show thesis by (rule that[OF out(1) read_ram_result[OF out(3) rep out(2) answer]
      preserved_edges[OF out(3) input witness_inputs(4)[OF w]] time space out(4) blocks fit])
qed

corollary input64_machine:
  assumes input: "input64 n A s"
  obtains r T t where
    "machine_run TYPE(1024) n A s = SUCC r T t"
    "witness_contract n A s (ram_answer t n r)"
    "ram_edges t (input_handle (length A)) (length A) = A"
    "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "2^64 * (ram_size n A s + T) < max_snat LENGTH(1024)"
    "unat (frontier t) \<le> length A + T" "unat (allocated t) \<le> unat (frontier t)"
    "banks_fit t"
  by (rule word_machine_execution[OF input64_width[OF input]]) (simp, rule that)

ML_val \<open>if null (Thm_Deps.all_oracles @{thms word_machine_execution input64_machine})
  then () else error "Oracle in word-addressed execution theorem"\<close>

end
