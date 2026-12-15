(* Export the timed word program with guarded native allocation counts. *)
structure Mikan_Export =
struct
  open LLC_Intermediate

  val malloc = @{const_name ll_malloc}
  fun var ty name = (ty, OVar name)
  fun bind_instr name operands dst next = BlBind (SOME dst, CmInstr (name, operands), next)

  fun bound_names (BlReturn _) = []
    | bound_names (BlBind (dst, cmd, rest)) = map snd (the_list dst) @ nested_names cmd @ bound_names rest
  and nested_names (CmIf (_, yes, no)) = bound_names yes @ bound_names no
    | nested_names (CmWhile ((_, name), test, body, _)) = name :: (bound_names test @ bound_names body)
    | nested_names _ = []

  fun lower_eqn (EQN (result, proc, params, code)) =
    let
      val names = Unsynchronized.ref (fold Name.declare (map snd params @ bound_names code) Name.context)
      fun fresh ty stem =
        let val (name, names') = Name.variant stem (!names)
        in names := names'; (ty, name) end
      val guarded = Unsynchronized.ref 0
      val size = TInt 64

      fun block (BlBind (dst, CmInstr (opname, [OOType elem, OOOp (n as (wide as TInt bits, _))]), rest)) =
            if opname <> malloc orelse bits <= 64 then
              BlBind (dst, CmInstr (opname, [OOType elem, OOOp n]), block rest)
            else
              let
                val _ = guarded := !guarded + 1
                val narrow = fresh size "mikan_count"
                val restored = fresh wide "mikan_count_restored"
                val fits = fresh (TInt 1) "mikan_count_fits"
                val ptr = TPtr elem
                val allocation = fresh ptr "mikan_allocation"
                val yes = bind_instr malloc [OOType elem, OOOp (var size (snd narrow))]
                  allocation (BlReturn (SOME (var ptr (snd allocation))))
                val no = BlBind (NONE, CmCall (NONE, "llvm.trap", []),
                  BlReturn (SOME (ptr, OConst CNull)))
              in
                bind_instr @{const_name ll_trunc} [OOOp n, OOType size] narrow
                  (bind_instr @{const_name ll_zext} [OOOp (var size (snd narrow)), OOType wide] restored
                    (bind_instr @{const_name ll_icmp_eq} [OOOp n, OOOp (var wide (snd restored))] fits
                      (BlBind (dst, CmIf (var (TInt 1) (snd fits), yes, no), block rest))))
              end
        | block (BlBind (dst, CmIf (test, yes, no), rest)) =
            BlBind (dst, CmIf (test, block yes, block no), block rest)
        | block (BlBind (dst, CmWhile (state, test, body, init), rest)) =
            BlBind (dst, CmWhile (state, block test, block body, init), block rest)
        | block (BlBind (dst, command, rest)) = BlBind (dst, command, block rest)
        | block ret = ret
      val code' = block code
    in (EQN (result, proc, params, code'), !guarded) end

  (* Intern repeated workspace products as LLVM structs. The generic
     parser re-derives both field types at every anonymous occurrence.
     Leave every type in the external signature anonymous. *)
  fun intern abi thms ctxt =
    let
      open LLC_Compiler
      fun supported (Type (@{type_name word}, _)) = true
        | supported (Type (@{type_name ptr}, [T])) = supported T
        | supported (Type (@{type_name prod}, [A,B])) = supported A andalso supported B
        | supported _ = false
      fun memo T (cache, ctxt) =
        if Typtab.defined cache T then (cache,ctxt)
        else
          let
            val (cache, ctxt) = fold memo (case T of Type (_, Ts) => Ts | _ => []) (cache,ctxt)
            val cache = Typtab.update (T, ()) cache
            val ctxt =
              if can HOLogic.dest_prodT T andalso supported T
                 andalso not (Term.exists_subtype (fn U => U = T) abi)
              then
                let val (_, fields) = inst_pair_type ctxt T
                    val (types, ctxt) = fold_map llc_parse_type fields ctxt
                    val name = "product" ^ string_of_int (Typtab.size cache)
                in NTInst_Tab.map (Typtab.update_new (T,(name,types))) ctxt end
              else ctxt
          in (cache,ctxt) end
    in snd (fold (Term.fold_types memo o Thm.prop_of) thms (Typtab.empty,ctxt)) end

  (* A first-order helper in a Sepref definition is a macro in the timed
     semantics. Expanding all such helpers at every use would duplicate
     large pieces of the program. Share their bodies in the unverified
     printing step only. Reject any cycle of implicit calls, so full
     inlining would be finite. Explicit ll_call nodes are left intact.
     No equation with an extra charge is asserted or used in a proof.
     A marked helper call is not searched for nested helper calls: in a
     monadic normal form every argument is a variable or a constant, and
     llc_parse_op rejects any other argument, so such a call would stop
     the export rather than be printed. *)
  fun parse term names thms lthy =
    let
      open LLC_Compiler
      val graph = Unsynchronized.ref
        (fold (fn (_, name) => Graph.new_node (name, ())) (Termtab.dest names) Graph.empty)
      fun mark caller t =
        let val (head, args) = strip_comb t
        in
          (case Termtab.lookup names head of
             SOME callee =>
               let val _ = graph := Graph.add_edge_acyclic (caller, callee) (!graph)
                   val T = body_type (fastype_of head)
               in Const (@{const_name ll_call}, T --> T) $ t end
           | NONE =>
             (case head of
                Const (@{const_name ll_call}, _) => t
              | Abs (v, T, body) => list_comb (Abs (v, T, mark caller body), map (mark caller) args)
              | _ => list_comb (head, map (mark caller) args)))
        end
      fun parse_thm th ctxt =
        let val (lhs, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of th))
            val caller = ftab_lookup ctxt (Term.head_of lhs)
            val raw = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs, mark caller rhs))
        in llc_parse_eqn raw ctxt end
      val ctxt = Fun_Tab.put names lthy |> build_named_type_tables |> intern (fastype_of term) thms
      val (eqns, ctxt) = fold_map parse_thm thms ctxt
      val types = NTInst_Tab.get ctxt |> Typtab.dest |> map (Named_Type o snd)
    in (types, eqns) end

  fun write file sym term lthy =
    let
      val lthy = Config.put Syntax_Trans.eta_contract false lthy
        |> Local_Theory.begin_nested |> snd
      val _ = writeln "Gathering Isabelle-LLVM code equations"
      val (thms, lthy) = LLC_Preprocessor.gather_code_thms [term] lthy
      val _ = if null (Thm_Deps.all_oracles thms) then () else error "Code equations contain oracle dependencies"
      val _ = writeln ("Translating " ^ string_of_int (length thms) ^ " oracle-free code equations")
      val names = LLC_Compiler.compute_fun_names [(term, sym)] thms
      val (types, eqns) = parse term names thms lthy
      val (eqns, guarded) = split_list (map lower_eqn eqns)
      val count = fold (fn n => fn sum => n + sum) guarded 0
      val _ = writeln ("Wide allocation sites guarded: " ^ string_of_int count)
      val ir = LLC_Backend.compile_to_llvm lthy (types, eqns)
      val ir = ir ^ (if count = 0 then "" else "\ndeclare void @llvm.trap() noreturn\n")
      val _ = File.write file ir
      val _ = writeln ("Wrote " ^ Path.print file)
    in Local_Theory.end_nested lthy end
end
