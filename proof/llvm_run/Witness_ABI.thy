section \<open>A 256-bit entry point for inputs below 2^32 with explicit credit constants\<close>
theory Witness_ABI
  imports "Mikan_Cycle.Cycle_Words"
begin
hide_const (open) Correctness.cost

definition counted :: "(string,nat) acost \<Rightarrow> nat \<Rightarrow> bool" where
  "counted K n \<longleftrightarrow> wfR2 K \<and> Sum_any (the_acost K) = n"

lemma counted_single: "counted (cost s n) n"
  by (simp add: counted_def sum_credits_single)

lemma counted_add: "counted x m \<Longrightarrow> counted y n \<Longrightarrow> counted (x+y) (m+n)"
  by (simp add: counted_def sum_credits_add)

lemma counted_mult: "counted x n \<Longrightarrow> counted (k *m x) (k*n)"
  by (simp add: counted_def wfR2_costmult sum_credits_mult)

lemma counted_zero: "counted 0 0"
  by (simp add: counted_def wfR2_def zero_acost_def)

text \<open>Sum a fixed instruction vector with a proof at every node. Shared
  subexpressions occur many times after refinement. Keep the equality for
  each one and simplify only its numeric right-hand side.\<close>

local_setup \<open>fn ctxt =>
  let
    val cache = Unsynchronized.ref Termtab.empty
    fun simplify_number th =
      Conv.fconv_rule (Conv.arg_conv (Conv.arg_conv (Simplifier.rewrite ctxt))) th
    fun calc ct =
      let val t = Thm.term_of ct
      in
        (case Termtab.lookup (!cache) t of SOME th => th
        | NONE =>
          let val th = compute ct
              val _ = cache := Termtab.update (t,th) (!cache)
          in th end)
      end
    and compute ct =
      let val h = Term.head_of (Thm.term_of ct) |> dest_Const |> fst
          fun left () = Thm.dest_arg (Thm.dest_fun ct)
          fun right () = Thm.dest_arg ct
      in
        if h = @{const_name cost} then
          Drule.infer_instantiate ctxt [(("s",0),left ()),(("n",0),right ())]
            @{thm counted_single} |> simplify_number
        else if h = @{const_name Groups.plus} then
          (@{thm counted_add} OF [calc (left ()),calc (right ())]) |> simplify_number
        else if h = @{const_name costmult} then
          (Drule.infer_instantiate ctxt [(("k",0),left ())] @{thm counted_mult}
            OF [calc (right ())]) |> simplify_number
        else if h = @{const_name Groups.zero} then @{thm counted_zero}
        else
          let val def = Proof_Context.get_thm ctxt (h ^ "_def") |> mk_meta_eq
              val eq = Conv.rewr_conv def ct
              val fold = Conv.arg_conv (Conv.fun_conv (Conv.arg_conv (K (Thm.symmetric eq))))
          in Conv.fconv_rule fold (calc (Thm.rhs_of eq)) end
      end
    fun record (vector, binding) lthy =
      snd (Local_Theory.note ((binding, []), [calc vector]) lthy)
  in fold record [(@{cterm Kentry}, @{binding entry_counted}),
                  (@{cterm Kcycle_code}, @{binding cycle_counted})] ctxt end\<close>

lemma counted_value: "counted K n \<Longrightarrow> Sum_any (the_acost K) = n"
  by (simp add: counted_def)

lemma cycle_total: "cycle_units = 823294"
  by (rule counted_value[OF cycle_counted])

ML_val \<open>if null (Thm_Deps.all_oracles @{thms cycle_total})
  then () else error "Oracle in the instruction vector sums"\<close>

text \<open>The native library runs the program on 256-bit words. Its inputs are those whose
  vertex count, edge count, source and \<open>mag\<close> (the largest endpoint or absolute weight)
  sum to less than 2^32 - 8. No room is reserved for the layout of the array (b = 0): the
  program addresses its memory through LLVM pointers. On these inputs the level count
  is 256, the largest term of the room, the cube of a call's envelope, is about 2^222,
  and the cycle search's prices stay below about 2^171 (\<open>input32_room\<close>).\<close>

definition input32 :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "input32 n A s \<longleftrightarrow> ram_size n A s < 2^32"

lemma input32_room:
  assumes size: "input32 n A s"
  shows "witness_room 0 n A s < 2^255"
proof -
  let ?X = "(2::nat)^32"
  let ?m = "length A" and ?Y = "mag A"
  have U: "n + ?m + ?Y + s + 8 < ?X" using size unfolding input32_def ram_size_def .
  have n: "n \<le> ?X" "?m \<le> ?X" "?Y \<le> ?X" "s \<le> ?X" "n + 2 * ?m + 1 \<le> 3 * ?X" using U by linarith+
  have v: "n + 2 * ?m < 2^256" using n(5) by simp
  have L: "band_levels (n + 2 * ?m) = 256" by (rule band_levels_small[OF v])
  have sb: "scale_base n ?m (n + 2 * ?m) \<le> 16 * ?X"
  proof -
    have x: "(300::nat) \<le> ?X" by simp
    show ?thesis unfolding scale_base_def L using U x by linarith
  qed
  have c: "(calc_limit (scale_base n ?m (n + 2 * ?m)) 256 + 8)^3 \<le> (calc_limit (16 * ?X) 256 + 8)^3"
    by (rule power_mono, rule add_right_mono, rule calc_limit_mono[OF sb order_refl]) simp
  have t: "Suc (n + 2 * ?m) ^ 3 \<le> (3 * ?X)^3"
    by (rule power_mono) (use n(5) in simp_all)
  have k: "2*((4*n+4)+5*n+4) + ?m \<le> 2*((4*?X+4)+5*?X+4) + ?X" using n by simp
  have r: "2 * (2*((4*n+4)+5*n+4) + ?m + 2^78 * Suc (n + 2 * ?m) ^ 3 + 1) + 1 \<le>
      2 * (2*((4*?X+4)+5*?X+4) + ?X + 2^78 * (3 * ?X)^3 + 1) + 1"
    by (intro add_mono mult_le_mono2 order_refl k t)
  have p: "8 * (n+8) * (price_bound n (Suc ?Y) + 4) \<le> 8 * (?X+8) * (price_bound ?X (Suc ?X) + 4)"
    unfolding price_bound_def by (intro mult_le_mono add_right_mono order_refl) (use n in simp_all)
  have y: "8 * (cycle_limit n (Suc ?Y) + 4) \<le> 8 * (cycle_limit ?X (Suc ?X) + 4)"
    unfolding cycle_limit_def by (intro mult_le_mono add_right_mono order_refl) (use n in simp_all)
  have q: "4 * ((?m+1) * (?Y+1)) \<le> 4 * ((?X+1) * (?X+1))"
    by (intro mult_le_mono2 mult_le_mono) (use n in simp_all)
  have e: "2 * (?m+2) \<le> 2 * (?X+2)" "8*(n+?m+?Y+8) \<le> 8*(?X+?X+?X+8)" using n by simp_all
  have room: "witness_room 0 n A s \<le> 4 * ((?X+1) * (?X+1)) + ((calc_limit (16 * ?X) 256 + 8)^3 +
      (2 * (2*((4*?X+4)+5*?X+4) + ?X + 2^78 * (3 * ?X)^3 + 1) + 1) +
      8 * (?X+8) * (price_bound ?X (Suc ?X) + 4) + 2 * (?X+2)) + 8*(?X+?X+?X+8) +
      8 * (cycle_limit ?X (Suc ?X) + 4) + ?X"
    using c r p y q e n(4) unfolding witness_room_def public_max_def scale_max_def L witness_space_def mult_zero_left
    by linarith
  have big: "4 * ((?X+1) * (?X+1)) + ((calc_limit (16 * ?X) 256 + 8)^3 +
      (2 * (2*((4*?X+4)+5*?X+4) + ?X + 2^78 * (3 * ?X)^3 + 1) + 1) +
      8 * (?X+8) * (price_bound ?X (Suc ?X) + 4) + 2 * (?X+2)) + 8*(?X+?X+?X+8) +
      8 * (cycle_limit ?X (Suc ?X) + 4) + ?X < 2^255"
    by (simp add: price_bound_def cycle_limit_def)
  show ?thesis by (rule le_less_trans[OF room big])
qed

lemma input32_width_bound:
  assumes size: "input32 n A s"
  shows "witness_width 0 n A s \<le> 256"
proof -
  have "bits (witness_room 0 n A s) \<le> 255" by (rule bits_le_of_less[OF input32_room[OF size]])
  then show ?thesis unfolding witness_width_def by simp
qed

lemma input32_width:
  "input32 n A s \<Longrightarrow> witness_width 0 n A s \<le> LENGTH(256)"
  by (rule order_trans[OF input32_width_bound]) simp_all

definition cycle_abi where
  "cycle_abi p = (case p of (n,m,s,es) \<Rightarrow> wcycle_entry_impl n m s es)"

lemma cycle_abi_apply:
  "cycle_abi (n,m,s,es) = wcycle_entry_impl n m s es"
  by (simp only: cycle_abi_def prod.case)

lemmas input32_llvm = witness_ram_llvm[OF input32_width,
  unfolded uncurry_def prod.case, folded cycle_abi_apply]

ML_val \<open>
  val th = @{thm input32_llvm}
  val command = Thm.concl_of th |> HOLogic.dest_Trueprop |> dest_comb |> fst |> dest_comb |> snd
  val _ = if Term.head_of command = @{term "cycle_abi :: (256 word \<times> 256 word \<times> 256 word \<times>
     (256 word \<times> 256 word \<times> 256 word) ptr) \<Rightarrow> _"}
    andalso null (Thm_Deps.all_oracles @{thms input32_llvm witness_instruction_bound})
    then () else error "Unexpected ABI or oracle dependency in the 256-bit entry"
\<close>

end
