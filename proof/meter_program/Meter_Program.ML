(* Construct the time-instrumented program from the actual RAM definitions.
   All cost bounds are theorems, including the constants used for each loop. *)
structure Meter_Program =
struct
  val entry = @{term "machine_solver :: 'w::len2 word \<Rightarrow> _"}
  val depth = Free ("depth", @{typ nat})
  val limit = @{term "max_snat LENGTH('w::len2)"}
  val space = HOLogic.mk_Trueprop (@{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ depth $ limit)

  fun measured T = HOLogic.mk_prodT (@{typ nat},T)
  fun target (Type (@{type_name fun}, [U,V])) = target U --> measured (target V)
    | target T = T

  fun source th = th |> Thm.concl_of |> HOLogic.dest_Trueprop |> Term.dest_comb |> fst |> Term.dest_comb |> snd
  fun dest th = th |> Thm.concl_of |> HOLogic.dest_Trueprop |> Term.dest_comb |> snd

  fun definition ctxt (t as Const (c,_)) =
    let
      val d = Thm.axiom (Proof_Context.theory_of ctxt) (c ^ "_def")
      val h = Thm.lhs_of d
      val d = Thm.instantiate (Thm.match (h,Thm.cterm_of ctxt t)) d
      val _ = if Thm.term_of (Thm.lhs_of d) aconv t then ()
              else raise THM ("Not the requested RAM definition",0,[d])
    in d end
    | definition _ t = raise TERM ("Expected a RAM function", [t])

  fun collect ctxt root =
    let
      val seen = Unsynchronized.ref Termtab.empty
      val defs = Unsynchronized.ref []
      fun go t =
        if Termtab.defined (!seen) t then ()
        else
          let
            val d = definition ctxt t
            val body = Thm.term_of (Thm.rhs_of d)
            val calls = filter (String.isSuffix "_impl" o fst) (Term.add_consts body [])
            val _ = List.app (go o Const) calls
          in
            seen := Termtab.update_new (t,()) (!seen);
            defs := (t,d) :: !defs
          end
    in go root; rev (!defs) end

  fun relT T = T --> target T --> HOLogic.boolT
  fun evalT T = T --> measured (target T) --> HOLogic.boolT
  fun parameter s = Free ("allow_" ^ s, @{typ nat})
  fun parameters p = filter (String.isPrefix "allow_") (Term.add_free_names p [])

  (* A recursive callback starts at a charged call. Other callbacks
     have several arguments. Abstract their costs, then specialize
     both the bound and any loop obligations at the actual call site. *)
  fun relation T =
    let
      val callback = length (binder_types T) = 1
      fun arg i = if callback then @{term "1::nat"} else parameter (string_of_int i)
      val slack = if callback then @{term "0::nat"} else parameter "end"
      fun rel i (A as Type (@{type_name fun},[X,Y])) =
            let
              val S = Const (@{const_name eval_rel}, @{typ nat} --> relT Y --> evalT Y)
                        $ arg i $ rel (i+1) Y
            in Const (@{const_name rel_fun},relT X --> evalT Y --> relT A) $ HOLogic.eq_const X $ S end
        | rel _ (P as Type (@{type_name M},_)) =
            Const (@{const_name meter_rel}, @{typ nat} --> @{typ nat} --> relT P) $ depth $ slack
        | rel _ A = HOLogic.eq_const A
    in rel 0 T end

  val primitives = Symtab.make (map (fn th => (fst (Term.dest_Const (source th)),th))
    @{thms pair_rule split_rule return_rule bind_rule call_rule branch_rule
        while_rule read_rule write_rule release_rule})

  fun specialize ctxt t rule =
    let
      val left = rule |> Thm.cconcl_of |> Thm.dest_arg |> Thm.dest_fun |> Thm.dest_arg
      val th = Thm.instantiate (Thm.match (left,Thm.cterm_of ctxt t)) rule
    in
      if Term.exists_subterm (fn Var (("n",_),_) => true | _ => false) (Thm.prop_of th)
      then Drule.infer_instantiate ctxt [(("n",0),Thm.cterm_of ctxt depth)] th else th
    end

  fun sum_ss ctxt =
    fold Simplifier.add_simp @{thms add_numeral_special numeral_plus_numeral
      add_0_left add_0_right add_num_simps} (put_simpset HOL_basic_ss ctxt)

  (* Array bounds are closed at specialization. Loop bounds become
     closed when the two functions have been supplied. *)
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

  (* Only the fixed scalar operations of the first translation can be
     charged as unit binary operations. *)
  val binary_ops = map_filter (fn th =>
    case dest th of t as Const (@{const_name ram_binary},_) $ _ => SOME t | _ => NONE)
    Word_Machine.data_rules

  fun leaf ctxt t =
    let
      val rule =
        (case t of
           Const (@{const_name ram_new},_) $ _ => @{thm new_rule}
         | Const (@{const_name ram_binary},_) $ _ =>
             if exists (fn opn => Pattern.matches (Proof_Context.theory_of ctxt) (opn,t)) binary_ops
             then @{thm binary_rule} else raise TERM ("Unknown binary operation",[t])
         | Const (@{const_name Product_Type.Unity},_) => @{thm const_rule}
         | Const (@{const_name Groups.zero_class.zero},_) => @{thm const_rule}
         | Const (@{const_name Groups.one_class.one},_) => @{thm const_rule}
         | Const (@{const_name Num.numeral_class.numeral},_) $ _ =>
             (ignore (HOLogic.dest_number t); @{thm const_rule})
         | Const (c,_) =>
             (case Symtab.lookup primitives c of
                SOME th => th
              | NONE => raise TERM ("No time rule for " ^ c,[t]))
         | _ => raise TERM ("Unexpected leaf",[t]))
    in specialize ctxt t rule |> discharge ctxt end

  fun compile nodes thy =
    let
      fun name (i,t) =
        Binding.name (if t aconv entry then "costed_solver" else "costed_" ^ string_of_int i)
      fun declare (i,(t,_)) = (name (i,t),measured (target (fastype_of t)),NoSyn)
      val thy = Sign.add_consts (map_index declare nodes) thy
      val ctxt = fold Variable.declare_term [entry,space] (Proof_Context.init_global thy)
      val cache = Unsynchronized.ref Termtab.empty
      fun cached ctxt t =
        (case Termtab.lookup (!cache) t of
           SOME th => th
         | NONE =>
             let val th = leaf ctxt t
             in cache := Termtab.update_new (t,th) (!cache); th end)
      val higher = Unsynchronized.ref []
      fun recursive ctxt F =
        let
          fun ct t = Thm.cterm_of ctxt t
          val body = Thm.forall_intr (ct depth) (Thm.implies_intr (ct space) (cached ctxt F))
          val rec_thm = Thm.permute_prems 0 1 @{thm rec_rule}
          val match = Thm.match (Thm.cprem_of rec_thm 1, Thm.cprop_of body)
          val rule = Thm.permute_prems 0 (~1)
            (Thm.implies_elim (Thm.instantiate match rec_thm) body)
          val mono = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of rule 1))
            (fn {context,...} =>
              Local_Defs.unfold0_tac context (!higher) THEN
              simp_tac (Simplifier.add_simp @{thm split_beta} (put_simpset HOL_basic_ss context)) 1 THEN
              Partial_Function.mono_tac context 1)
        val rule = mono RS rule
        in discharge ctxt (Thm.assume (ct space) RSN (2,rule)) end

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
              val intro = Drule.infer_instantiate context
                [(("R",0),dom),(("S",0),Thm.dest_arg ran)] @{thm lambda_rule}
            in
              Thm.forall_intr (ct u) (Thm.forall_intr (ct v) (Thm.implies_intr prem th))
                COMP intro
            end
        | go ctxt _ (t as Const (@{const_name ram_new},_) $ _) = cached ctxt t
        | go ctxt _ (t as Const (@{const_name ram_binary},_) $ _) = cached ctxt t
        | go ctxt _ (t as Const (@{const_name Num.numeral_class.numeral},_) $ _) = cached ctxt t
        | go ctxt _ (Const (@{const_name ram_rec},_) $ F) = recursive ctxt F
        | go ctxt env (p $ x) =
            let val f = go ctxt env p
                val a = go ctxt env x
            in discharge ctxt (@{thm apply_rule} OF [f,a]) end
        | go ctxt _ t = cached ctxt t

      fun emit (i,(t,d)) thy =
        let
          val cx = Proof_Context.transfer thy ctxt
          val th = go cx [] (Thm.term_of (Thm.rhs_of d))
          val binding = name (i,t)
          val dst = Const (Sign.full_name thy binding,measured (target (fastype_of t)))
          val prop = Logic.mk_equals (dst,dest th)
          val (generic,thy') = Global_Theory.add_def (Thm.def_binding binding,prop) thy
          val def = Thm.instantiate (Thm.match (Thm.lhs_of generic,Thm.global_cterm_of thy' dst)) generic
          val r = Thm.dest_fun2 (Thm.dest_arg (Thm.cprop_of th))
          val eq = Thm.combination (Thm.combination (Thm.reflexive r)
              (Thm.symmetric d)) (Thm.symmetric def)
          val result = Thm.equal_elim (Thm.combination
            (Thm.reflexive (Thm.global_cterm_of thy' HOLogic.Trueprop)) eq) th
          val result = Conv.fconv_rule
            (Conv.arg_conv (Conv.fun_conv (Conv.fun_conv (Simplifier.rewrite (sum_ss (Proof_Context.transfer thy' cx)))))) result
          val _ = if exists (exists_subtype (fn Type (@{type_name M},_) => true | _ => false))
                        (binder_types (fastype_of t))
                  then higher := d :: !higher else ()
          val conditions = filter_out (fn p => p aconv space) (Thm.hyps_of result)
          val result = fold_rev (Thm.implies_intr o Thm.global_cterm_of thy') conditions result
          val variables = parameters (Thm.prop_of result)
          val result = if null variables then result else
            Thm.generalize (Names.empty,Names.make_set variables) (Thm.maxidx_of result + 1) result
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
      val _ = writeln ("Checked evaluation costs for " ^ string_of_int (length results) ^
        " word RAM definitions")
    in snd (Global_Theory.store_thm (@{binding costed_solver_transfer},thm) thy') end

end
