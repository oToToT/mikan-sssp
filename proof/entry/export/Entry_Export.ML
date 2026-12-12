(* The large entry, split, merge and scaling equations can be normalized
   independently. Only recursion extraction introduces definitions into the
   theory. Keep that pass sequential, then check the resulting equations in
   parallel. All three passes use the Isabelle-LLVM preprocessor. *)
structure Entry_Export =
struct
  local
    open LLC_Preprocessor
  in
    fun equations roots lthy =
      let
        val rules = Named_Theorems.get lthy @{named_theorems llvm_code}
          |> map dep_prep_code_thm
          |> Refine_Util.subsume_sort fst (Proof_Context.theory_of lthy)

        fun prepare ctxt c =
          let
            val _ = check_valid_head c
            val _ = assert_monomorphic_const c
            val raw = dep_find_code_thm ctxt rules c
          in (Long_Name.base_name (name_of_head c), monadify_inline_cthm ctxt raw) end

        fun extract (name, eqn) ctxt =
          let
            val ((main, aux, _), ctxt') = Definition_Utils.extract_recursion_eqs
              (default_extractions ctxt) name eqn ctxt
          in (main :: aux, ctxt') end

        fun gather pending (tab, ctxt) =
          (case distinct (op aconv) (filter_out (Termtab.defined tab) pending) of
            [] => (map snd (Termtab.dest tab), ctxt)
          | batch =>
              let
                val prepared = Par_List.map (prepare ctxt) batch
                val (groups, ctxt') = fold_map extract prepared ctxt
                val finish = monadify_inline_cthm ctxt' #> cthm_format ctxt'
                val eqns = Par_List.map finish (flat groups)
                val tab' = fold (Termtab.update_new o dep_prep_code_thm) eqns tab
              in gather (maps calls_of_cthm eqns) (tab', ctxt') end)
      in gather roots (Termtab.empty, lthy) end
  end

  fun write path entries helpers lthy =
    let
      val ctxt = Local_Theory.begin_nested lthy |> snd |> Config.put Syntax_Trans.eta_contract false
      val (eqns, ctxt') = equations (map fst entries @ helpers) ctxt
      val _ = if forall Thm.no_prems eqns andalso null (Thm_Deps.all_oracles eqns) then ()
              else error "Unresolved premises or oracle dependencies in entry equations"
      val names = LLC_Compiler.compute_fun_names entries eqns
      val program = LLC_Compiler.parse_cthms names eqns ctxt'
      val dir = Resources.master_directory (Proof_Context.theory_of ctxt')
      val _ = File.write (File.full_path dir path) (LLC_Backend.compile_to_llvm ctxt' program)
    in Local_Theory.end_nested ctxt' end
end
