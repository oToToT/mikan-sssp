(* Compile the paired HOL definitions together with a proof of their
   relation. The translator has no special rule for the SSSP contract. *)
structure Word_Machine =
struct
  val entry = @{term "wcycle_entry_impl :: 'w::len2 word \<Rightarrow> _"}
  val handles = @{typ "'w::len2 handle_words"}
  val store = @{typ "'w::len2 flat_store"}
  val width = @{typ "'w::len2"}
  fun prog U = Type (@{type_name M}, [U, @{typ unit}, @{typ nat}, store, @{typ unit}])

  fun target (Type (@{type_name word}, [N])) =
        if N=width orelse N = @{typ 1} then Type (@{type_name word}, [N])
        else raise TYPE ("Unsupported scalar length", [N], [])
    | target (Type (@{type_name ptr}, _)) = handles
    | target (Type (@{type_name prod}, [A,B])) = HOLogic.mk_prodT (target A, target B)
    | target (Type (@{type_name fun}, [A,B])) = target A --> target B
    | target T =
        if LLC_Lib.is_llM T then prog (target (LLC_Lib.dest_llM T))
        else if T = HOLogic.unitT then T
        else raise TYPE ("Unsupported LLVM value", [T], [])

  fun relT T = T --> target T --> HOLogic.boolT
  fun relation T =
    let
      fun pair c A B = Const (c, relT A --> relT B --> relT T) $ relation A $ relation B
    in
      (case T of
         Type (@{type_name fun}, [A,B]) => pair @{const_name rel_fun} A B
       | Type (@{type_name prod}, [A,B]) => pair @{const_name rel_prod} A B
       | Type (@{type_name ptr}, _) => Const (@{const_name handle_rel}, relT T)
       | _ =>
         if LLC_Lib.is_llM T then
           let val U = LLC_Lib.dest_llM T
           in Const (@{const_name ram_rel}, relT U --> relT T) $ relation U end
         else HOLogic.eq_const T)
    end

  (* Retrieve the existing raw defining theorem, specialize its type and
     abstract higher-order parameters. This is the same lookup used in
     Region_Rec_W. The head of the left side must be the requested constant. *)
  fun definition ctxt (t as Const (c,_)) =
    let
      val d = Thm.axiom (Proof_Context.theory_of ctxt) (c ^ "_def_raw")
      val head = fst (Drule.strip_comb (Thm.lhs_of d))
      val d = Thm.instantiate (Thm.match (head, Thm.cterm_of ctxt t)) d
      val xs = snd (Drule.strip_comb (Thm.lhs_of d))
      fun abstract x d =
        let
          val ((name,i),T) = Term.dest_Var (Thm.term_of x)
          val v = Thm.cterm_of ctxt (Free (name,T))
          val d = Thm.instantiate (TVars.empty, Vars.make [(((name,i),T),v)]) d
        in Thm.abstract_rule name v d end
      val result = fold_rev abstract xs d |> Drule.eta_contraction_rule
      val _ = if Thm.term_of (Thm.lhs_of result) aconv t then ()
        else raise THM ("Unexpected left side", 0, [result])
    in result end
    | definition _ t = raise TERM ("Expected a constant", [t])

  (* Use the HOL type as well as the name in the key. For example the
     same array helper can act on both flags and full-width words. *)
  fun collect ctxt root =
    let
      val sorted = Unsynchronized.ref []
      val seen = Unsynchronized.ref Termtab.empty
      fun visit t =
        if Termtab.defined (!seen) t then ()
        else
          let
            val d = definition ctxt t
            val rhs = Thm.term_of (Thm.rhs_of d)
            val children = filter (String.isSuffix "_impl" o fst) (Term.add_consts rhs [])
            val _ = List.app (visit o Const) children
          in
            seen := Termtab.update_new (t, ()) (!seen);
            sorted := (t,d) :: !sorted
          end
    in visit root; rev (!sorted) end

  fun specialize ctxt t rule =
    let
      val lhs = rule |> Thm.cconcl_of |> Thm.dest_arg |> Thm.dest_fun
      val goal = Thm.cterm_of ctxt (relation (fastype_of t) $ t)
    in Thm.instantiate (Thm.match (lhs,goal)) rule end

  val data_rules = @{thms llvm_prim_arith_setup.add_op llvm_prim_arith_setup.sub_op
    llvm_prim_arith_setup.mul_op llvm_prim_arith_setup.udiv_op llvm_prim_arith_setup.and_op
    llvm_prim_arith_setup.or_op llvm_prim_arith_setup.xor_op llvm_prim_arith_setup.shl_op
    llvm_prim_arith_setup.ashr_op llvm_prim_arith_setup.eq_op llvm_prim_arith_setup.ne_op
    llvm_prim_arith_setup.sle_op llvm_prim_arith_setup.slt_op
    ram_bind ram_return ram_call_transfer ram_if_transfer ram_while_transfer ram_free_transfer
    case_prod_transfer Pair_transfer}

  fun name_of_rule th =
    let val tm = Thm.concl_of th |> HOLogic.dest_Trueprop |> Term.dest_comb |> fst
    in Term.dest_comb tm |> snd |> Term.dest_Const |> fst end

  val primitives = Symtab.make (map (fn th => (name_of_rule th,th)) data_rules)

  fun dest_output th = Thm.concl_of th |> HOLogic.dest_Trueprop |> Term.dest_comb |> snd
  fun quick_simp ctxt term =
    Goal.prove ctxt [] [] term
      (fn {context,...} => simp_tac (fold Simplifier.add_simp @{thms
        field_count_word_def field_count_prod_def bank_count_def} context) 1)

  (* Both the round trip and the capacity of the fields are proof
     obligations. An unrecognized element type stops translation. *)
  fun codec ctxt T =
    let
      val r = relation T
      val R = fastype_of r
      val ty = Logic.mk_type width
      val claim = Const (@{const_name word_codec}, fastype_of ty --> R --> HOLogic.boolT) $ ty $ r
      fun inst rule = Thm.instantiate
        (Thm.match (Thm.dest_arg (Thm.cconcl_of rule), Thm.cterm_of ctxt claim)) rule
    in
      (case T of
         Type (@{type_name word}, [N]) =>
           if N = @{typ 1} then inst @{thm flag_codec}
           else let val th = inst @{thm scalar_codec}
           in Thm.implies_elim th (quick_simp ctxt (Thm.term_of (Thm.cprem_of th 1))) end
       | Type (@{type_name ptr}, _) => inst @{thm handle_codec}
       | Type (@{type_name prod}, [A,B]) =>
           Drule.implies_elim_list (inst @{thm pair_codec}) [codec ctxt A,codec ctxt B]
       | _ => raise TYPE ("Unsupported array type", [T], []))
    end

  fun array_rule ctxt t T generic =
    let
      val th = specialize ctxt t (codec ctxt T RS generic)
    in
      if Thm.nprems_of th = 0 then th
      else Thm.implies_elim th (quick_simp ctxt (Thm.term_of (Thm.cprem_of th 1)))
    end

  fun literal ctxt t =
    let
      val _ = if fastype_of t = target (fastype_of t) then ()
              else raise TERM ("Non-word literal", [t])
    in Thm.reflexive (Thm.cterm_of ctxt t) RS @{thm meta_eq_to_obj_eq} end

  fun leaf ctxt t =
    (case t of
       Const (@{const_name narray_new},_) $ T =>
         array_rule ctxt t (Logic.dest_type T) @{thm ram_new_transfer}
     | Const (@{const_name narrayo_new},_) $ T =>
         array_rule ctxt t (Logic.dest_type T) @{thm ram_newo_transfer}
     | Const (@{const_name array_nth},T) =>
         array_rule ctxt t (LLC_Lib.dest_ptrT (domain_type T)) @{thm ram_nth_transfer}
     | Const (@{const_name array_upd},T) =>
         array_rule ctxt t (LLC_Lib.dest_ptrT (domain_type T)) @{thm ram_upd_transfer}
     | Const (@{const_name Product_Type.Unity},_) => literal ctxt t
     | Const (@{const_name Groups.zero_class.zero},_) => literal ctxt t
     | Const (@{const_name Groups.one_class.one},_) => literal ctxt t
     | Const (@{const_name Num.numeral_class.numeral},_) $ _ =>
         (ignore (HOLogic.dest_number t); literal ctxt t)
     | Const (c,_) =>
         (case Symtab.lookup primitives c of
            SOME rule => specialize ctxt t rule
          | NONE => raise TERM ("Unsupported instruction " ^ c, [t]))
     | _ => raise TERM ("Unexpected leaf", [t]))

  fun compile nodes thy =
    let
      fun name (i,t) =
        Binding.name (if t aconv entry then "machine_solver"
          else "rm" ^ string_of_int i ^ "_" ^ Long_Name.base_name (fst (Term.dest_Const t)))
      fun declare (i,(t,_)) = (name (i,t),target (fastype_of t),NoSyn)
      val thy = Sign.add_consts (map_index declare nodes) thy
      val ctxt = Variable.declare_term entry (Proof_Context.init_global thy)
      val cache = Unsynchronized.ref Termtab.empty
      fun cached ctxt t =
        (case Termtab.lookup (!cache) t of
           SOME th => th
         | NONE =>
             let val th = leaf ctxt t
             in cache := Termtab.update_new (t,th) (!cache); th end)
      (* Unfold just the higher-order callbacks for the two target
         fixed-point monotonicity proofs. The input proofs were already
         established when closing the recursive refinements. *)
      val higher = Unsynchronized.ref []
      fun recursive ctxt F =
        let
          val body = cached ctxt F
          val rule = body RSN (3,@{thm ram_rec_transfer})
          fun prove i tactic =
            Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of rule i))
              (fn {context,...} => tactic context)
          val source = prove 1 (fn cx =>
            resolve_tac cx @{thms region_call_mono walk_call_mono} 1)
          val dest = prove 2 (fn cx =>
            Local_Defs.unfold0_tac cx (!higher) THEN
            simp_tac (Simplifier.add_simp @{thm split_beta} (put_simpset HOL_basic_ss cx)) 1 THEN
            Partial_Function.mono_tac cx 1)
        in rule OF [source,dest] end
      (* The theorem for each subterm contains the target code as its
         right argument. Lambda and application use the function relator.
         All other leaves must be literals or have a transfer theorem. *)
      fun go _ env (Bound i) = nth env i
        | go ctxt env (Abs (_,T,body)) =
            let
              val ([a,b],context) = Variable.variant_fixes ["source","target"] ctxt
              val u = Free (a,T)
              val v = Free (b,target T)
              fun ct t = Thm.cterm_of context t
              val prem = ct (HOLogic.mk_Trueprop (relation T $ u $ v))
              val th = go context (Thm.assume prem :: env) body
              val dom = Thm.dest_fun2 (Thm.dest_arg prem)
              val ran = Thm.dest_fun2 (Thm.dest_arg (Thm.cprop_of th))
              val intro = Drule.infer_instantiate context [(("A",0),dom),(("B",0),ran)] @{thm rel_funI}
            in
              Thm.forall_intr (ct u) (Thm.forall_intr (ct v) (Thm.implies_intr prem th))
                COMP intro
            end
        | go ctxt _ (t as Const (@{const_name narray_new},_) $ _) = cached ctxt t
        | go ctxt _ (t as Const (@{const_name narrayo_new},_) $ _) = cached ctxt t
        | go ctxt _ (t as Const (@{const_name Num.numeral_class.numeral},_) $ _) = cached ctxt t
        | go ctxt _ (Const (@{const_name REC'},_) $ F) = recursive ctxt F
        | go ctxt env (p $ x) =
            let val f = go ctxt env p
                val a = go ctxt env x
            in a RS (f RS @{thm rel_funD}) end
        | go ctxt _ t = cached ctxt t
      (* Introduce one checked, non-recursive definition in dependency
         order. A congruence with the two defining equations gives the
         theorem for the new function without expanding its callers. *)
      fun emit (i,(t,d)) thy =
        let
          val th = go (Proof_Context.transfer thy ctxt) [] (Thm.term_of (Thm.rhs_of d))
          val binding = name (i,t)
          val dst = Const (Sign.full_name thy binding,target (fastype_of t))
          val body = dest_output th
          val prop = Logic.mk_equals (dst,body)
          val (generic,thy') = Global_Theory.add_def (Thm.def_binding binding,prop) thy
          val def = Thm.instantiate (Thm.match (Thm.lhs_of generic,Thm.global_cterm_of thy' dst)) generic
          val r = Thm.dest_fun2 (Thm.dest_arg (Thm.cprop_of th))
          val eq = Thm.combination (Thm.combination (Thm.reflexive r)
              (Thm.symmetric d)) (Thm.symmetric def)
          val result = Thm.equal_elim (Thm.combination
            (Thm.reflexive (Thm.global_cterm_of thy' HOLogic.Trueprop)) eq) th
          val _ = if exists (exists_subtype LLC_Lib.is_llM) (binder_types (fastype_of t))
                  then higher := generic :: !higher else ()
          val _ = cache := Termtab.update_new (t,result) (!cache)
        in (result,thy') end
    in fold_map emit (map_index I nodes) thy end

  fun define_solver thy =
    let
      val nodes = collect (Proof_Context.init_global thy) entry
      val (results,thy') = compile nodes thy
      val thm = Thm.varifyT_global (List.last results)
      val _ = writeln ("Translated and checked " ^ string_of_int (length results) ^
        " specialized definitions for the word RAM")
    in snd (Global_Theory.store_thm (@{binding machine_solver_transfer},thm) thy') end

end
