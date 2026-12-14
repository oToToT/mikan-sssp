section \<open>The complete word RAM on consecutive input and output\<close>
theory Packed_Solver
  imports Packed_Input Packed_Output
begin

text \<open>Here n, m and s are words supplied in registers. Read m
  triples from addresses zero through 3m-1. The input preparation
  sets the two allocation registers and returns the input handle.
  Count one for setting its offset to zero. The two sequencings
  around the solver each cost two.\<close>

definition pack_initial :: "'w::len2 word \<Rightarrow> ('w,'w handle_words) ram_prog" where
  "pack_initial m = M.M (\<lambda>u.
     let (k,v) = stage_input m (ram_cells u)
     in SUCC (num_blocks v,0) (1+k) v)"

definition packed_solver ::
    "'w::len2 word \<Rightarrow> 'w word \<Rightarrow> 'w word \<Rightarrow> ('w,'w word \<times> 'w word) ram_prog" where
  "packed_solver n m s = debit 2 (Monad.bind (pack_initial m) (\<lambda>p.
       debit 2 (Monad.bind (costed_call n m s p) (copy_result n))))"

lemma pack_initial_run:
  fixes u :: "'w::len2 flat_store"
  assumes fit: "rows_fit TYPE('w) (length A)" and src: "packed_input A (ram_cells u)"
  shows "run (pack_initial (of_nat (length A))) u =
    SUCC (input_handle (length A)) (8 + 17 * length A) (flat_input TYPE('w) A (ram_cells u))"
  by (simp add: pack_initial_def stage_input_eq[OF fit src] input_handle_def flat_input_def
      split: if_splits)

lemma packed_compose:
  fixes u :: "'w::len2 flat_store"
  assumes fit: "rows_fit TYPE('w) (length A)" and src: "packed_input A (ram_cells u)"
    and step: "step_run TYPE('w) n A s (ram_cells u) = SUCC r V t"
    and out: "run (copy_result (of_nat n) r) t = SUCC y C v"
  shows "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u =
        SUCC y (12 + 17 * length A + V + C) v"
  by (simp add: packed_solver_def run_debit run_bind pack_initial_run[OF fit src]
        step[unfolded step_run_def] out add.assoc)

lemma input_output_room:
  assumes r: "step_rate \<le> b"
    and space: "b * (ram_size n A s + T) < max_snat LENGTH('w::len2)"
  shows "rows_fit TYPE('w) (length A)" "3*n < max_snat LENGTH('w)"
proof -
  show "rows_fit TYPE('w) (length A)"
    by (rule rows_fit_mono[OF room_from_space[OF step_rows[OF r] space]]) simp
  have three: "3\<le>b" by (rule order_trans[OF _ r]) (simp add: step_rate_def)
  show "3*n < max_snat LENGTH('w)"
    by (rule le_less_trans[OF mult_le_mono[OF three] space]) (simp add: ram_size_def)
qed

lemma interface_bill:
  assumes cost: "V \<le> step_rate * (1+T)" and out: "C \<le> 5 + 26*n"
  shows "12 + 17 * m + V + C \<le> step_rate * (n + m + 2 + T)"
proof -
  have small: "17 \<le> step_rate" "26 \<le> step_rate" by (simp_all add: step_rate_def)
  have "12 + 17 * m + V + C \<le> 12 + 17 * m + step_rate * (1+T) + (5+26*n)"
    by (intro add_mono order_refl cost out)
  also have "\<dots> = 17 + 17 * m + step_rate * (1+T) + 26*n" by (simp add: algebra_simps)
  also have "\<dots> \<le> step_rate + step_rate * m + step_rate * (1+T) + step_rate*n"
    by (intro add_mono mult_le_mono1 order_refl small)
  also have "\<dots> = step_rate * (n + m + 2 + T)" by (simp add: algebra_simps numeral_2_eq_2)
  finally show ?thesis .
qed

lemma packed_time:
  assumes rate: "U \<le> step_rate * (n + m + 2 + T)" and t: "real T \<le> g"
  shows "real U \<le> 2^18 * (2 + real n + real m + g)"
proof -
  have bound: "real U \<le> real (step_rate * (n + m + 2 + T))"
    by (simp only: of_nat_le_iff rate)
  have eq: "real (step_rate * (n + m + 2 + T)) = 2^18 * (2 + real n + real m + real T)"
    by (simp add: step_rate_def algebra_simps)
  show ?thesis by (rule order_trans[OF bound[unfolded eq]],
       rule mult_left_mono, rule add_left_mono[OF t]) simp
qed

lemma packed_profile:
  fixes u :: "'w::len2 flat_store"
  assumes w: "witness_width b n A s \<le> LENGTH('w)" and r: "step_rate \<le> b"
    and src: "packed_input A (ram_cells u)"
  obtains a k U v T z t V where
    "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC (a,k) U v"
    "witness_contract n A s (packed_answer v n a k)"
    "ram_edges v (input_handle (length A)) (length A) = A"
    "unat k \<le> n" "3*n < max_snat LENGTH('w)"
    "machine_run TYPE('w) n A s (ram_cells u) = SUCC z T t"
    "step_run TYPE('w) n A s (ram_cells u) = SUCC z V t"
    "U \<le> 17 + 17 * length A + V + 26*n"
    "U \<le> step_rate * (n + length A + 2 + T)"
    "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "b * (ram_size n A s + T) < max_snat LENGTH('w)"
proof (rule word_machine_execution[OF w step_rows[OF r], where f="ram_cells u"])
  fix z T t
  assume run: "machine_run TYPE('w) n A s (ram_cells u) = SUCC z T t"
    and c: "witness_contract n A s (ram_answer t n z)"
    and time: "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    and space: "b * (ram_size n A s + T) < max_snat LENGTH('w)"
  note room = input_output_room[OF r space]
  obtain V where exec: "step_run TYPE('w) n A s (ram_cells u) = SUCC z V t" "V \<le> step_rate * (1+T)"
    by (rule costed_steps[OF run step_room(1)[OF r space]])
  note stable = safe_output_zone[OF w step_rows[OF r] run]
  obtain a k C v where out: "run (copy_result (of_nat n) z) t = SUCC (a,k) C v"
      "packed_answer v n a k = ram_answer t n z" "same_lower t v" "C \<le> 5 + 26*n" "unat k \<le> n"
    by (rule copy_result_post[OF c _ room(2)], rule stable(1), assumption, rule that, assumption+)
  have contract: "witness_contract n A s (packed_answer v n a k)" by (simp only: out(2) c)
  have bill: "12+17*length A+V+C \<le> 17+17*length A+V+26*n"
    by (rule order_trans[OF add_left_mono[OF out(4)]]) (simp add: algebra_simps)
  show thesis by (rule that[OF packed_compose[OF room(1) src exec(1) out(1)] contract
       stable(2)[OF out(3)] out(5) room(2) run exec(1) bill interface_bill[OF exec(2) out(4)] time space])
qed

lemma total_fits:
  assumes r: "step_rate \<le> b" and cost: "U \<le> step_rate * (n + length A + 2 + T)"
    and space: "b * (ram_size n A s + T) < max_snat LENGTH('w::len2)"
  shows "U < max_snat LENGTH('w)"
  by (rule le_less_trans[OF cost], rule le_less_trans[OF mult_le_mono[OF r] space])
     (simp add: ram_size_def)

text \<open>The entire run starts with an ordinary packed array. Its length
  and the vertex and source numbers are passed as words. The two
  result registers and the cells of v determine the mathematical
  answer. The bound includes both copies.\<close>

theorem packed_word_ram:
  fixes u :: "'w::len2 flat_store"
  assumes w: "witness_width b n A s \<le> LENGTH('w)" and r: "step_rate \<le> b"
    and src: "packed_input A (ram_cells u)"
  obtains a k U v where
    "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC (a,k) U v"
    "witness_contract n A s (packed_answer v n a k)"
    "ram_edges v (input_handle (length A)) (length A) = A"
    "unat k \<le> n" "3*n < max_snat LENGTH('w)" "U < max_snat LENGTH('w)"
    "real U \<le> 2^18 * (2 + real n + real (length A)
                  + 2^95 * 823294 * public_growth n (length A) (weight_bound A))"
proof (rule packed_profile[OF w r src])
  fix a k U v T z t V
  assume run: "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC (a,k) U v"
    and c: "witness_contract n A s (packed_answer v n a k)"
    and input: "ram_edges v (input_handle (length A)) (length A) = A"
    and sizes: "unat k \<le> n" "3*n < max_snat LENGTH('w)"
    and bill: "U \<le> step_rate * (n + length A + 2 + T)"
    and time: "real T \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    and space: "b * (ram_size n A s + T) < max_snat LENGTH('w)"
  show thesis by (rule that[OF run c input sizes total_fits[OF r bill space] packed_time[OF bill time]])
qed

corollary input64_packed:
  fixes u :: "1024 flat_store"
  assumes input: "input64 n A s" and src: "packed_input A (ram_cells u)"
  obtains a k U v where
    "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC (a,k) U v"
    "witness_contract n A s (packed_answer v n a k)"
    "ram_edges v (input_handle (length A)) (length A) = A"
    "unat k \<le> n" "3*n < max_snat LENGTH(1024)" "U < max_snat LENGTH(1024)"
    "real U \<le> 2^18 * (2 + real n + real (length A)
                  + 2^95 * 823294 * public_growth n (length A) (weight_bound A))"
  by (rule packed_word_ram[OF input64_width[OF input] _ src]) (simp add: step_rate_def, rule that)

lemma packed_charges:
  fixes u :: "'w::len2 flat_store"
  assumes w: "witness_width b n A s \<le> LENGTH('w)" and r: "step_rate \<le> b"
    and src: "packed_input A (ram_cells u)"
    and run: "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC p U v"
  obtains T z t where "machine_run TYPE('w) n A s (ram_cells u) = SUCC z T t"
    "U \<le> step_rate * (n + length A + 2 + T)"
proof -
  obtain a k R v' T z t where
      full: "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC (a,k) R v'"
        "machine_run TYPE('w) n A s (ram_cells u) = SUCC z T t"
        "R \<le> step_rate * (n + length A + 2 + T)"
    by (rule packed_profile[OF w r src], rule that, assumption+)
  have eq: "R=U" using full(1) run by simp
  show thesis by (rule that[OF full(2) full(3)[unfolded eq]])
qed

theorem packed_compact_time:
  fixes u :: "'w::len2 flat_store"
  assumes w: "witness_width b n A s \<le> LENGTH('w)" and r: "step_rate \<le> b"
    and src: "packed_input A (ram_cells u)"
    and run: "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC p U v"
    and valid: "valid_unbounded_input n A s"
  obtains ns ord h where "unbounded_compaction n A s ns"
    "dfs_data.dfs A s = Some ([],rev ns,ord)" "h = unbounded_compaction.active_saved A ns"
    "real U \<le> 2^18 * (2 + real n + real (length A) + 2^95 * 823294 *
       active_growth n (length A) (length ns) (length (weighted_records A ns))
         (weight_bound (weighted_records A ns)) (if reachable_negative_cycle A s then 0 else h))"
proof -
  obtain T z t where row: "machine_run TYPE('w) n A s (ram_cells u) = SUCC z T t"
    "U \<le> step_rate * (n + length A + 2 + T)" by (rule packed_charges[OF w r src run])
  show thesis by (rule machine_compact_time[OF w step_rows[OF r] row(1) valid])
     (rule that, assumption+, rule packed_time[OF row(2)], assumption)
qed

theorem packed_rejection_time:
  fixes u :: "'w::len2 flat_store"
  assumes w: "witness_width b n A s \<le> LENGTH('w)" and r: "step_rate \<le> b"
    and src: "packed_input A (ram_cells u)"
    and run: "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC p U v"
    and invalid: "\<not>valid_unbounded_input n A s"
  shows "U \<le> step_rate * (n + length A + 2 + (33*n + 40*length A + 33)*823294)"
proof -
  obtain T z t where row: "machine_run TYPE('w) n A s (ram_cells u) = SUCC z T t"
    "U \<le> step_rate * (n + length A + 2 + T)" by (rule packed_charges[OF w r src run])
  show ?thesis by (rule order_trans[OF row(2)], rule mult_le_mono2, rule add_left_mono,
                   rule machine_rejection_time[OF w step_rows[OF r] row(1) invalid])
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms packed_word_ram input64_packed
             packed_compact_time packed_rejection_time packed_input_exists})
  then () else error "Oracle in the packed word-RAM solver"\<close>

end
