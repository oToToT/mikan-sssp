section \<open>A 1024-bit entry point for all 64-bit inputs with explicit credit constants\<close>
theory Witness_ABI
  imports "Mikan_Cycle_Rate.Cycle_Words"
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

definition input64 :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "input64 n A s \<longleftrightarrow> n < 2^64 \<and> length A < 2^64 \<and> s < 2^64 \<and>
    (\<forall>(u,v,z)\<in>set A. u < 2^64 \<and> v < 2^64 \<and> -(2^63) \<le> z \<and> z < 2^63)"

lemma input64_size:
  assumes size: "input64 n A s"
  shows "bits (ram_size n A s) \<le> 67"
proof -
  have a: "mag A \<le> 2^64"
  proof (unfold mag_list_le, intro ballI)
    fix e assume e: "e\<in>set A"
    obtain u v w where eq: "e=(u,v,w)" by (cases e rule: prod_cases3)
    have u: "u<2^64" and v: "v<2^64" and w: "-(2^63) \<le> w" "w < 2^63"
      using size e unfolding eq input64_def by auto
    have z: "\<bar>w\<bar> \<le> 2^63" using w by (simp add: abs_le_iff)
    show "mag e \<le> 2^64" using u v nat_mono[OF z] unfolding eq by simp
  qed
  have sm: "n<2^64" "length A<2^64" "s<2^64" using size by (simp_all add: input64_def)
  show ?thesis unfolding ram_size_def by (rule bits_le_of_less) (use sm a in \<open>simp; linarith\<close>)
qed

text \<open>This instance reserves a factor of 2^64 words per charged unit for
  the layout. Addressability here is in the abstract word RAM. A machine
  with 64-bit pointers can still run out of memory.\<close>

lemma input64_width_bound:
  assumes size: "input64 n A s"
  shows "witness_width (2^64) n A s \<le> 889"
proof -
  have k: "bits (Suc (2^64) * Suc cycle_units) \<le> 84"
    by (rule bits_le_of_less) (simp only: cycle_total; simp)
  show ?thesis using k input64_size[OF size] unfolding witness_width_def
    by linarith
qed

lemma input64_width:
  "input64 n A s \<Longrightarrow> witness_width (2^64) n A s \<le> LENGTH(1024)"
  by (rule order_trans[OF input64_width_bound]) simp_all

lemmas input64_fits = witness_fits[OF input64_width]

definition cycle_abi where
  "cycle_abi p = (case p of (n,m,s,es) \<Rightarrow> wcycle_entry_impl n m s es)"

lemma cycle_abi_apply:
  "cycle_abi (n,m,s,es) = wcycle_entry_impl n m s es"
  by (simp only: cycle_abi_def prod.case)

lemmas input64_llvm = witness_ram_llvm[OF input64_width,
  unfolded uncurry_def prod.case, folded cycle_abi_apply]

ML_val \<open>
  val th = @{thm input64_llvm}
  val command = Thm.concl_of th |> HOLogic.dest_Trueprop |> dest_comb |> fst |> dest_comb |> snd
  val _ = if Term.head_of command = @{term "cycle_abi :: (1024 word \<times> 1024 word \<times> 1024 word \<times>
     (1024 word \<times> 1024 word \<times> 1024 word) ptr) \<Rightarrow> _"}
    andalso null (Thm_Deps.all_oracles @{thms input64_llvm input64_fits witness_instruction_bound})
    then () else error "Unexpected ABI or oracle dependency in the 1024-bit entry"
\<close>

end
