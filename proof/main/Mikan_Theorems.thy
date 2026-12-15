section \<open>The theorems of the project\<close>
theory Mikan_Theorems
  imports "Mikan_Word_RAM.Packed_Solver" "Mikan_Graph_Library.Library_Agreement" Distance_Range
begin

text \<open>Everything else in the project serves the two theorems at the end of this theory.
  \<open>mikan_word_ram\<close> runs the solver on a word RAM with one array of words and counts every
  step. \<open>mikan_llvm\<close> runs the Isabelle-LLVM program that the native library exports, and
  \<open>mikan_library\<close> fixes its width at 256 bits.

  Each states its answer twice. \<open>witness_contract\<close> uses the definitions of \<open>SSSP_Spec\<close>,
  which a reader checks by eye. \<open>library_contract\<close> says the same about distances and
  reachability with the Bellman--Ford of the Isabelle Graph Library, and makes a reported
  cycle a closed vertex list of negative weight in that library. The library has no
  notion of a minimum mean, so that part stays in \<open>witness_contract\<close>.\<close>

definition library_contract where
  "library_contract n A s x \<longleftrightarrow> (case x of (z, out) \<Rightarrow>
     (if valid_input n A s then
        \<exists>r. wpub_observe z = Some r \<and> graph_answer n A s r \<and>
          (if r = Negative_Cycle then library_cycle A s (snd out) else out = (0, []))
      else wpub_observe z = None))"

lemma witness_library:
  assumes c: "witness_contract n A s x"
  shows "library_contract n A s x"
proof -
  obtain z out where x: "x = (z, out)" by (cases x)
  have pub: "public_contract n A s z"
    and cyc: "wpub_observe z = Some Negative_Cycle \<Longrightarrow> reported_cycle A s out"
    and none: "wpub_observe z \<noteq> Some Negative_Cycle \<Longrightarrow> out = (0, [])"
    using c unfolding x witness_contract_def by (simp_all split: if_splits)
  show ?thesis
  proof (cases "valid_input n A s")
    case False
    then show ?thesis using pub unfolding x library_contract_def public_contract_def by simp
  next
    case True
    obtain r where r: "wpub_observe z = Some r" "correct_shortest_paths n A s r"
      using pub True unfolding public_contract_def by auto
    have answer: "graph_answer n A s r" using r(2) by (simp only: graph_answer_iff)
    have tail: "if r = Negative_Cycle then library_cycle A s (snd out) else out = (0, [])"
    proof (cases "r = Negative_Cycle")
      case False
      then show ?thesis using none r(1) by simp
    next
      case neg: True
      obtain k zs where out: "out = (k, zs)" by (cases out)
      have "cycle_witness A s zs" using cyc r(1) neg unfolding out reported_cycle_def by simp
      then obtain v where v: "SSSP_Spec.reachable A s v" "is_arc_walk A v zs v" "walk_weight zs < 0"
        unfolding cycle_witness_def by blast
      show ?thesis using neg library_cycleI[OF v] by (simp add: out)
    qed
    show ?thesis unfolding x library_contract_def using True r(1) answer tail by auto
  qed
qed

text \<open>The word RAM. The input is n, the number of edges and the source in registers and
  the edge triples in the first cells of an otherwise arbitrary memory. The run expands
  the triples in place into the rows of its first block, which overwrites those cells.
  The rows keep the edges: \<open>ram_edges\<close> reads them back at the input handle. The
  registers a and k return the tag and the length of the cycle. The output occupies at
  most 3n words. U counts loading the input, evaluation, control, memory operations and
  writing the output.

  Here b is the room per word of input and per charge that the layout of the memory may
  use. The RAM needs \<open>step_rate \<le> b\<close> (2^18), so that the row addresses, the step count
  and the allocation counters fit. Its words are therefore longer than those of the LLVM
  program, which takes b = 0. On valid inputs \<open>witness_width_log\<close> bounds both widths
  by 9 log2(n + m + W + 8) plus a constant that depends on b.\<close>

theorem mikan_word_ram:
  fixes u :: "'w::len2 flat_store"
  assumes w: "witness_width b n A s \<le> LENGTH('w)" and r: "step_rate \<le> b"
    and src: "packed_input A (ram_cells u)"
  obtains a k U v where
    "run (packed_solver (of_nat n) (of_nat (length A)) (of_nat s)) u = SUCC (a,k) U v"
    "witness_contract n A s (packed_answer v n a k)"
    "library_contract n A s (packed_answer v n a k)"
    "ram_edges v (input_handle (length A)) (length A) = A"
    "unat k \<le> n" "3*n < max_snat LENGTH('w)" "U < max_snat LENGTH('w)"
    "real U \<le> 2^18 * (2 + real n + real (length A)
                  + 2^95 * 823294 * public_growth n (length A) (weight_bound A))"
  by (rule packed_word_ram[OF w r src]) (rule that, assumption+, erule witness_library, assumption+)

text \<open>The LLVM program, started on the edge list in one block of LLVM memory. The vector c
  holds the instructions charged in this run. LLVM pointers need no address room, so the
  width is \<open>witness_width 0\<close>. Its sum has no term for addresses.\<close>

theorem mikan_llvm:
  assumes w: "witness_width 0 n A s \<le> LENGTH('l::len2)"
  obtains r x c h where
    "witness_run TYPE('l) n A s = SUCC r c h"
    "witness_contract n A s x" "library_contract n A s x"
    "witness_storage TYPE('l) A x r h"
    "real (Sum_any (the_acost c)) \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
  by (rule witness_execution[OF w]) (rule that, assumption+, erule witness_library, assumption+)

text \<open>The instance that the native library exports: 256-bit words, for every input whose
  size \<open>ram_size\<close> is below 2^32. Every distance it returns lies strictly between -2^62
  and 2^62 (\<open>input32_distance\<close>), so the library can pass it on as a signed 64-bit
  integer.\<close>

corollary mikan_library:
  assumes "input32 n A s"
  obtains r x c h where
    "witness_run TYPE(256) n A s = SUCC r c h"
    "witness_contract n A s x" "library_contract n A s x"
    "witness_storage TYPE(256) A x r h"
    "real (Sum_any (the_acost c)) \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "\<forall>ds d. wpub_observe (fst x) = Some (Distances ds) \<longrightarrow> Some d \<in> set ds \<longrightarrow> \<bar>d\<bar> < 2^62"
  by (rule mikan_llvm[OF input32_width[OF assms]])
     (rule that, assumption+, erule witness_distance_range[OF assms])

ML_val \<open>if null (Thm_Deps.all_oracles @{thms mikan_word_ram mikan_llvm mikan_library witness_library graph_answer_iff
    witness_distance_range})
  then () else error "Oracle in the main theorems"\<close>

end
