section \<open>A 512-bit entry point for inputs below 2^32 with explicit credit constants\<close>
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

lemma entry_total: "entry_units = 275796"
  by (rule counted_value[OF entry_counted])

lemma cycle_total: "cycle_units = 823294"
  by (rule counted_value[OF cycle_counted])

ML_val \<open>if null (Thm_Deps.all_oracles @{thms entry_total cycle_total})
  then () else error "Oracle in the instruction vector sums"\<close>

text \<open>The native library runs the program on 512-bit words. Its inputs are those whose
  vertex count, edge count, source, largest endpoint and largest absolute weight sum to
  less than 2^32 - 8. No room is reserved for the layout of the array (b = 0): the
  program addresses its memory through LLVM pointers.\<close>

definition input32 :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "input32 n A s \<longleftrightarrow> ram_size n A s < 2^32"

lemma input32_width_bound:
  assumes size: "input32 n A s"
  shows "witness_width 0 n A s \<le> 510"
proof -
  have u: "bits (ram_size n A s) \<le> 32"
    by (rule bits_le_of_less) (use size in \<open>simp add: input32_def\<close>)
  have k: "bits (Suc 0 * Suc cycle_units) \<le> 20"
    by (rule bits_le_of_less) (simp only: cycle_total; simp)
  show ?thesis using u k unfolding witness_width_def by linarith
qed

lemma input32_width:
  "input32 n A s \<Longrightarrow> witness_width 0 n A s \<le> LENGTH(512)"
  by (rule order_trans[OF input32_width_bound]) simp_all

lemmas input32_fits = witness_fits[OF input32_width]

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
  val _ = if Term.head_of command = @{term "cycle_abi :: (512 word \<times> 512 word \<times> 512 word \<times>
     (512 word \<times> 512 word \<times> 512 word) ptr) \<Rightarrow> _"}
    andalso null (Thm_Deps.all_oracles @{thms input32_llvm input32_fits witness_instruction_bound})
    then () else error "Unexpected ABI or oracle dependency in the 512-bit entry"
\<close>

end
