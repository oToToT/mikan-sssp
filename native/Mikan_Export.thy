theory Mikan_Export
  imports "Mikan_Witness_ABI.Witness_ABI"
begin

declare cycle_abi_def[llvm_code] wregion_impl_def[llvm_inline]
declare dfree_impl_def[llvm_inline] narrayo_new_def[llvm_inline]
declare wwalk_impl_def[llvm_inline]

text \<open>The collection loop passes four components of its state to a
  partially applied continuation. Expose the continuation before
  translating the tuple constructors to insertion instructions.\<close>

declare wvcput_impl_def[llvm_inline]

text \<open>Some Sepref equations retain initialization premises. Replace
  these in the export context with the unconditional defining equations
  for the same constants. Inline the higher-order helpers, so that
  the first-order functions passed to them are visible at every use.\<close>

declaration \<open>
  let
    val lthy = @{context}
    val thy = Proof_Context.theory_of lthy
    val n = @{named_theorems llvm_code}
    val old = Named_Theorems.get lthy n
    val bad = filter_out (LLC_Lib.is_eqn o Thm.prop_of) old
    fun raw th =
      (case try (LLC_Lib.head_of_eqn o Thm.concl_of) th of
        SOME (Const (c, _)) =>
          (case try (Thm.axiom thy) (c ^ "_def_raw") of
            SOME def =>
              if Thm.nprems_of def = 0 andalso
                 (case LLC_Lib.head_of_eqn_thm def of Const (x, _) => x = c | _ => false)
              then SOME def else NONE
          | NONE => NONE)
      | _ => NONE)
    val defs = map_filter raw bad
    val _ = if length defs = length bad then () else error "Missing unconditional definitions"
    val helpers = filter (fn th =>
      exists (exists_subtype LLC_Lib.is_llM) (binder_types (fastype_of (LLC_Lib.head_of_eqn_thm th))))
      (filter (LLC_Lib.is_eqn o Thm.prop_of) old @ defs)
    val _ = writeln ("Unconditional definitions substituted: " ^ string_of_int (length defs) ^
      ". Inlined higher-order definitions: " ^ string_of_int (length helpers))
  in fn phi => fold (Named_Theorems.del_thm n o Morphism.thm phi) bad #>
               fold (Named_Theorems.add_thm n o Morphism.thm phi) defs #>
               fold (Named_Simpsets.add_simp @{named_simpset llvm_inline} o Morphism.thm phi) helpers end
\<close>

lemma region_emit_mono[partial_function_mono]:
  "M.mono_body (\<lambda>rec. wregion_body_impl (\<lambda>x. ll_call (rec x)) a)"
  by (rule mono_body_consume[OF wregion_body_impl_mono])

lemma walk_emit_mono[partial_function_mono]:
  "M.mono_body (\<lambda>rec. wwalk_body_impl (\<lambda>x. ll_call (rec x)) a)"
  by (rule mono_body_consume[OF wwalk_body_impl_mono])

ML_file "Mikan_Export.ML"

local_setup \<open>fn lthy =>
  let
    val output = getenv "MIKAN_LLVM_OUTPUT"
    val _ = if output = "" then error "Set MIKAN_LLVM_OUTPUT to the destination LLVM file" else ()
    val entry = @{term "cycle_abi :: (1024 word \<times> 1024 word \<times> 1024 word
       \<times> (1024 word \<times> 1024 word \<times> 1024 word) ptr) \<Rightarrow> _"}
  in Mikan_Export.write (Path.explode output) "mikan_witness" entry lthy end
\<close>

end
