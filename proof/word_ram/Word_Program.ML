(* Translate the timed LLVM definitions of the solver into word programs
   that count their own steps, with a proof that each one simulates its
   source (relation word_sim). No rule mentions the SSSP contract. *)
structure Word_Program =
struct
  val entry = @{term "wcycle_entry_impl :: 'w::len2 word \<Rightarrow> _"}
  val handles = @{typ "'w::len2 handle_words"}
  val store = @{typ "'w::len2 flat_store"}
  val width = @{typ "'w::len2"}
  val depth = Free ("depth", @{typ nat})
  val limit = @{term "max_snat LENGTH('w::len2)"}
  val space = HOLogic.mk_Trueprop (@{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ depth $ limit)

  fun prog U = Type (@{type_name M}, [U, @{typ unit}, @{typ nat}, store, @{typ unit}])
  fun measured T = HOLogic.mk_prodT (@{typ nat}, T)

  (* Values: words of the machine width or of width one, pointers as
     handles, pairs and unit. Functions return measured results. *)
  fun data (Type (@{type_name word}, [N])) =
        if N = width orelse N = @{typ 1} then Type (@{type_name word}, [N])
        else raise TYPE ("Unsupported scalar length", [N], [])
    | data (Type (@{type_name ptr}, _)) = handles
    | data (Type (@{type_name prod}, [A,B])) = HOLogic.mk_prodT (data A, data B)
    | data T = if T = HOLogic.unitT then T else raise TYPE ("Unsupported LLVM value", [T], [])

  fun target (Type (@{type_name fun}, [A,B])) = target A --> measured (target B)
    | target T = if LLC_Lib.is_llM T then prog (data (LLC_Lib.dest_llM T)) else data T

  fun relT T = T --> target T --> HOLogic.boolT
  fun evalT T = T --> measured (target T) --> HOLogic.boolT

  fun data_rel T =
    (case T of
       Type (@{type_name prod}, [A,B]) =>
         Const (@{const_name rel_prod}, relT A --> relT B --> relT T) $ data_rel A $ data_rel B
     | Type (@{type_name ptr}, _) => Const (@{const_name handle_rel}, relT T)
     | _ => HOLogic.eq_const (data T))

  fun parameter s = Free ("allow_" ^ s, @{typ nat})
  fun parameters p = filter (String.isPrefix "allow_") (Term.add_free_names p [])

  (* The relation assumed for a bound variable. A recursive callback has
     one argument and starts at a charged call. Other callbacks have
     several arguments: abstract their costs, then specialize both the
     bound and any loop obligations at the call site. *)
  fun relation T =
    let
      val callback = length (binder_types T) = 1
      fun arg i = if callback then @{term "1::nat"} else parameter (string_of_int i)
      val slack = if callback then @{term "0::nat"} else parameter "end"
      fun rel i (A as Type (@{type_name fun}, [X,Y])) =
            let
              val S = Const (@{const_name eval_rel}, @{typ nat} --> relT Y --> evalT Y)
                        $ arg i $ rel (i+1) Y
            in Const (@{const_name rel_fun}, relT X --> evalT Y --> relT A) $ data_rel X $ S end
        | rel _ U =
            if LLC_Lib.is_llM U then
              let val V = LLC_Lib.dest_llM U
              in Const (@{const_name word_sim}, @{typ nat} --> @{typ nat} --> relT V --> relT U)
                   $ depth $ slack $ data_rel V end
            else data_rel U
    in rel 0 T end

  (* The raw defining theorem of an LLVM definition, specialized to the
     requested type, with its parameters abstracted. *)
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

  (* The key includes the HOL type: the same array helper can act on
     flags and on full-width words. *)
  fun collect ctxt root =
    let
      val sorted = Unsynchronized.ref []
      val seen = Unsynchronized.ref Termtab.empty
      fun visit t =
        if Termtab.defined (!seen) t then ()
        else
          let
            val d = definition ctxt t
            val children = filter (String.isSuffix "_impl" o fst) (Term.add_consts (Thm.term_of (Thm.rhs_of d)) [])
            val _ = List.app (visit o Const) children
          in
            seen := Termtab.update_new (t, ()) (!seen);
            sorted := (t,d) :: !sorted
          end
    in visit root; rev (!sorted) end

  fun source th = th |> Thm.concl_of |> HOLogic.dest_Trueprop |> Term.dest_comb |> fst |> Term.dest_comb |> snd
  fun dest th = th |> Thm.concl_of |> HOLogic.dest_Trueprop |> Term.dest_comb |> snd

  val operations = @{thms llvm_prim_arith_setup.add_op llvm_prim_arith_setup.sub_op
    llvm_prim_arith_setup.mul_op llvm_prim_arith_setup.udiv_op llvm_prim_arith_setup.and_op
    llvm_prim_arith_setup.or_op llvm_prim_arith_setup.xor_op llvm_prim_arith_setup.shl_op
    llvm_prim_arith_setup.ashr_op llvm_prim_arith_setup.eq_op llvm_prim_arith_setup.ne_op
    llvm_prim_arith_setup.sle_op llvm_prim_arith_setup.slt_op}

  val primitives = Symtab.make (map (fn th => (fst (Term.dest_Const (source th)), th))
    (map (fn th => th RS @{thm binary_sim}) operations @
     @{thms return_sim bind_sim call_sim branch_sim while_sim release_sim pair_sim split_sim}))

  (* Match the LLVM side of a rule. The width of the store does not occur
     there in the control rules, so fix it to the machine width. *)
  fun specialize ctxt t rule =
    let
      val left = rule |> Thm.cconcl_of |> Thm.dest_arg |> Thm.dest_fun |> Thm.dest_arg
      val th = Thm.instantiate (Thm.match (left, Thm.cterm_of ctxt t)) rule
      val stores = filter (fn (_,S) => S = @{sort len2}) (Term.add_tvars (Thm.prop_of th) [])
      val th = Thm.instantiate (TVars.make (map (fn v => (v, Thm.ctyp_of ctxt width)) stores),
        Vars.empty) th
    in
      if Term.exists_subterm (fn Var (("n",_),_) => true | _ => false) (Thm.prop_of th)
      then Drule.infer_instantiate ctxt [(("n",0), Thm.cterm_of ctxt depth)] th else th
    end

  fun sum_ss ctxt =
    fold Simplifier.add_simp @{thms add_numeral_special numeral_plus_numeral
      add_0_left add_0_right add_num_simps} (put_simpset HOL_basic_ss ctxt)

  (* Field counts and array bounds are closed at specialization. Loop
     budgets become closed once both functions have been supplied. *)
  fun discharge ctxt th =
    if Thm.nprems_of th = 0 then th
    else
      let val p = Thm.term_of (Thm.cprem_of th 1)
      in
        if Term.exists_subterm is_Var p then th
        else
          let
            val fact =
              if null (parameters p) then
                Goal.prove ctxt [] [] p (fn {context,...} =>
                  simp_tac (sum_ss context) 1 THEN
                  simp_tac (fold Simplifier.add_simp @{thms step_rate_def fixed_scalar fixed_pair
                    field_count_word_def field_count_prod_def bank_count_def} context) 1)
              else
                let val eq = Simplifier.rewrite (sum_ss ctxt) (Thm.cterm_of ctxt p)
                in Thm.equal_elim (Thm.symmetric eq) (Thm.assume (Thm.rhs_of eq)) end
          in discharge ctxt (Thm.implies_elim th fact) end
      end

  (* The element of an array must round-trip through its words. An
     unrecognized element type stops the translation. *)
  fun codec ctxt T =
    let
      val r = data_rel T
      val claim = Const (@{const_name word_codec}, Term.itselfT width --> fastype_of r --> HOLogic.boolT)
        $ Logic.mk_type width $ r
      fun inst rule = Thm.instantiate
        (Thm.match (Thm.dest_arg (Thm.cconcl_of rule), Thm.cterm_of ctxt claim)) rule
    in
      (case T of
         Type (@{type_name word}, [N]) =>
           if N = @{typ 1} then inst @{thm flag_codec}
           else discharge ctxt (inst @{thm scalar_codec})
       | Type (@{type_name ptr}, _) => inst @{thm handle_codec}
       | Type (@{type_name prod}, [A,B]) =>
           Drule.implies_elim_list (inst @{thm pair_codec}) [codec ctxt A, codec ctxt B]
       | _ => raise TYPE ("Unsupported array type", [T], []))
    end

  fun array_rule ctxt t T generic = discharge ctxt (specialize ctxt t (codec ctxt T RS generic))

  fun leaf ctxt t =
    (case t of
       Const (@{const_name narray_new},_) $ T => array_rule ctxt t (Logic.dest_type T) @{thm new_sim}
     | Const (@{const_name narrayo_new},_) $ T => array_rule ctxt t (Logic.dest_type T) @{thm newo_sim}
     | Const (@{const_name array_nth},T) =>
         array_rule ctxt t (LLC_Lib.dest_ptrT (domain_type T)) @{thm read_sim}
     | Const (@{const_name array_upd},T) =>
         array_rule ctxt t (LLC_Lib.dest_ptrT (domain_type T)) @{thm write_sim}
     | Const (@{const_name Product_Type.Unity},_) => specialize ctxt t @{thm const_rule}
     | Const (@{const_name Groups.zero_class.zero},_) => specialize ctxt t @{thm const_rule}
     | Const (@{const_name Groups.one_class.one},_) => specialize ctxt t @{thm const_rule}
     | Const (@{const_name Num.numeral_class.numeral},_) $ _ =>
         (ignore (HOLogic.dest_number t); specialize ctxt t @{thm const_rule})
     | Const (c,_) =>
         (case Symtab.lookup primitives c of
            SOME rule => discharge ctxt (specialize ctxt t rule)
          | NONE => raise TERM ("Unsupported instruction " ^ c, [t]))
     | _ => raise TERM ("Unexpected leaf", [t]))

  fun compile nodes thy =
    let
      fun name (i,t) =
        Binding.name (if t aconv entry then "costed_solver"
          else "costed_" ^ string_of_int i ^ "_" ^ Long_Name.base_name (fst (Term.dest_Const t)))
      fun declare (i,(t,_)) = (name (i,t), measured (target (fastype_of t)), NoSyn)
      val thy = Sign.add_consts (map_index declare nodes) thy
      val ctxt = fold Variable.declare_term [entry, space] (Proof_Context.init_global thy)
      val cache = Unsynchronized.ref Termtab.empty
      fun cached ctxt t =
        (case Termtab.lookup (!cache) t of
           SOME th => th
         | NONE =>
             let val th = leaf ctxt t
             in cache := Termtab.update_new (t,th) (!cache); th end)
      (* A recursive definition unfolds only on the LLVM side. The metered
         side descends with a counter, so it needs no fixed point. *)
      fun recursive ctxt F =
        let
          fun ct t = Thm.cterm_of ctxt t
          val body = Thm.forall_intr (ct depth) (Thm.implies_intr (ct space) (cached ctxt F))
          val rec_thm = Thm.permute_prems 0 1 @{thm rec_sim}
          val match = Thm.match (Thm.cprem_of rec_thm 1, Thm.cprop_of body)
          val rule = Thm.permute_prems 0 (~1) (Thm.implies_elim (Thm.instantiate match rec_thm) body)
          val mono = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of rule 1))
            (fn {context,...} => resolve_tac context @{thms region_call_mono walk_call_mono} 1)
        in discharge ctxt (Thm.assume (ct space) RSN (2, mono RS rule)) end
      (* The theorem for each subterm has the metered code as its right
         argument. Lambda and application use the measured function
         relator. Every other leaf needs a literal or a rule above. *)
      fun go _ env (Bound i) = nth env i
        | go ctxt env (Abs (_,T,body)) =
            let
              val ([a,b],context) = Variable.variant_fixes ["source","metered"] ctxt
              val u = Free (a,T)
              val v = Free (b,target T)
              fun ct t = Thm.cterm_of context t
              val prem = ct (HOLogic.mk_Trueprop (relation T $ u $ v))
              val dom = Thm.dest_fun2 (Thm.dest_arg prem)
              val base = Drule.infer_instantiate context [(("R",0),dom)] @{thm atom_rule}
              val th = go context ((Thm.assume prem RS base) :: env) body
              val ran = Thm.dest_fun2 (Thm.dest_arg (Thm.cprop_of th))
              (* The relation of the body can keep schematic types. Lift the
                 rule above them before instantiating. *)
              val k = Thm.maxidx_of th + 1
              val intro = Drule.infer_instantiate context
                [(("R",k),dom),(("S",k),Thm.dest_arg ran)]
                (Thm.incr_indexes k @{thm lambda_rule})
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
            in
              discharge ctxt (@{thm apply_rule} OF [f,a])
              handle THM _ =>
                (* Report the two relations that failed to match. *)
                let
                  val typed = Config.put show_types true ctxt
                  fun rel th = th |> Thm.concl_of |> HOLogic.dest_Trueprop |> Term.strip_comb |> snd |> (fn xs => nth xs 1)
                  val domain = (case rel f of _ $ R $ _ => R | R => R)
                in
                  error ("Cannot apply\n" ^ Syntax.string_of_term typed domain ^ "\nto\n" ^
                    Syntax.string_of_term typed (rel a))
                end
            end
        | go ctxt _ t = cached ctxt t
      (* Introduce one checked, non-recursive definition in dependency
         order. A congruence with the two defining equations gives the
         theorem for the new function without expanding its callers. *)
      fun emit (i,(t,d)) thy =
        let
          val cx = Proof_Context.transfer thy ctxt
          val th = go cx [] (Thm.term_of (Thm.rhs_of d))
          val binding = name (i,t)
          val dst = Const (Sign.full_name thy binding, measured (target (fastype_of t)))
          val prop = Logic.mk_equals (dst, dest th)
          val (generic,thy') = Global_Theory.add_def (Thm.def_binding binding, prop) thy
          val def = Thm.instantiate (Thm.match (Thm.lhs_of generic, Thm.global_cterm_of thy' dst)) generic
          val r = Thm.dest_fun2 (Thm.dest_arg (Thm.cprop_of th))
          val eq = Thm.combination (Thm.combination (Thm.reflexive r)
              (Thm.symmetric d)) (Thm.symmetric def)
          val result = Thm.equal_elim (Thm.combination
            (Thm.reflexive (Thm.global_cterm_of thy' HOLogic.Trueprop)) eq) th
          val result = Conv.fconv_rule
            (Conv.arg_conv (Conv.fun_conv (Conv.fun_conv
              (Simplifier.rewrite (sum_ss (Proof_Context.transfer thy' cx)))))) result
          val conditions = filter_out (fn p => p aconv space) (Thm.hyps_of result)
          val result = fold_rev (Thm.implies_intr o Thm.global_cterm_of thy') conditions result
          val variables = parameters (Thm.prop_of result)
          val result = if null variables then result else
            Thm.generalize (Names.empty, Names.make_set variables) (Thm.maxidx_of result + 1) result
          val _ = cache := Termtab.update_new (t,result) (!cache)
        in (result,thy') end
    in fold_map emit (map_index I nodes) thy end

  fun define_solver thy =
    let
      val nodes = collect (Proof_Context.init_global thy) entry
      val (results,thy') = compile nodes thy
      val ct = Thm.global_cterm_of thy'
      val goal = Thm.forall_intr (ct depth) (Thm.implies_intr (ct space) (List.last results))
      val thm = goal |> Thm.forall_elim_vars 0 |> Thm.varifyT_global
      val _ = writeln ("Translated and checked " ^ string_of_int (length results) ^
        " metered word programs")
    in snd (Global_Theory.store_thm (@{binding costed_solver_transfer}, thm) thy') end

end
