section \<open>Counted loops with costs\<close>
theory NREST_Loops
  imports Isabelle_LLVM_Time.Sorting_Setup
begin

text \<open>
  \<open>wfor T a b body s\<close> runs \<open>body i\<close> for \<open>i = a, \<dots>, b - 1\<close>. Its rule turns a per-index
  specification of the body into one for the loop: the invariant moves from \<open>I a\<close> to
  \<open>I b\<close>, and the cost is the sum of the body costs plus a fixed overhead per index.
\<close>

definition wfor :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 's \<Rightarrow> ('s, ecost) nrest) \<Rightarrow> 's \<Rightarrow> ('s, ecost) nrest" where
  "wfor T a b body s\<^sub>0 \<equiv> doN {
     (_, s) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN {
         s \<leftarrow> body i s;
         ASSERT (i + 1 < max_snat LENGTH('l));
         i \<leftarrow> SPECc2 ''add'' (+) i 1;
         RETURN (i, s)
       }) (a, s\<^sub>0);
     RETURN s
   }"

definition for_it_cost :: "(char list, nat) acost" where
  "for_it_cost = cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''add'' 1 + cost ''call'' 1"

definition for_exit_cost :: "(char list, nat) acost" where
  "for_exit_cost = cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1"

lemma acost_le_add_left: "(x :: ('c, nat) acost) \<le> y + x"
  by (cases x; cases y) (auto simp: less_eq_acost_def plus_acost_alt)

lemma wfR2_add [simp]: "wfR2 (x :: ('c, nat) acost) \<Longrightarrow> wfR2 y \<Longrightarrow> wfR2 (x + y)"
  unfolding wfR2_def
  by (cases x; cases y) (auto simp: plus_acost_alt elim!: finite_subset[rotated] intro: finite_UnI)

lemma wfR2_zero [simp]: "wfR2 (0 :: ('c, nat) acost)"
  by (simp add: wfR2_def zero_acost_def)

lemma wfR2_cost [simp]: "wfR2 (cost n (k :: nat))"
  by (simp add: wfR2_def cost_def zero_acost_def)

lemma wfR2_sum_list: "(\<And>x. x \<in> set xs \<Longrightarrow> wfR2 (x :: ('c, nat) acost)) \<Longrightarrow> wfR2 (sum_list xs)"
  by (induction xs) auto

text \<open>Compare a fixed part with \<open>sc_solve\<close> and keep symbolic summands such as \<open>k *m c\<close> intact.\<close>

lemma acost_add_le_add: "(A :: ecost) \<le> B \<Longrightarrow> C \<le> D \<Longrightarrow> A + C \<le> B + D"
  by (cases A; cases B; cases C; cases D) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma acost_le_refl: "(a :: ('c, 'd :: order) acost) \<le> a"
  by (cases a) (simp add: less_eq_acost_def)

text \<open>\<open>sc_solve\<close> only matches \<open>cost n x\<close> atoms. When both sides also carry the same
  symbolic summand, finish by AC-normalising and merging atoms of one currency.\<close>
lemma enat_Suc0: "enat (Suc 0) = 1" by (simp add: one_enat_def)

lemma enat_Suc_plus: "enat (Suc n) = enat n + 1" by (simp add: one_enat_def)

lemmas sym_cost_simps = leq_sidecon_def add_ac cost_same_curr_add cost_same_curr_left_add
  enat_Suc0 enat_Suc_plus enat_0 enat_numeral acost_le_refl

lemma emb_leI: "P x \<Longrightarrow> t \<le> T \<Longrightarrow> Some t \<le> emb P T x"
  by (simp add: emb'_def)

lemma gwp_use_spec:
  fixes m :: "('x, ecost) nrest" and t :: ecost
  assumes "m \<le> SPECT (emb' X T)" "\<And>x. X x \<Longrightarrow> Some (t + T x) \<le> Q x"
  shows "Some t \<le> gwp m Q"
  using gwp_SPECT_emb_I[of X t T Q, OF assms(2)] gwp_antimono[OF assms(1), of Q]
  by (rule order_trans)

lemma wfor_rule:
  fixes C :: "nat \<Rightarrow> (char list, nat) acost"
  assumes ab: "a \<le> b" "b < max_snat LENGTH('l::len2)" and I0: "I a s\<^sub>0" and wfC: "\<And>i. wfR2 (C i)"
    and step: "\<And>i s. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> I i s
                 \<Longrightarrow> body i s \<le> SPECT (emb (I (Suc i)) (lift_acost (C i)))"
  shows "wfor TYPE('l::len2) a b body s\<^sub>0
           \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. C i + for_it_cost) [a..<b]) + for_exit_cost)))"
proof -
  define I' where "I' = (\<lambda>(i, s). a \<le> i \<and> i \<le> b \<and> I i s)"
  define E where "E = (\<lambda>(i::nat, s::'a). sum_list (map (\<lambda>j. C j + for_it_cost) [i..<b]))"
  have W: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat LENGTH('l::len2)); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)
    \<le> monadic_WHILEIET I' E (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat LENGTH('l::len2)); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  have L: "monadic_WHILEIET I' E (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat LENGTH('l::len2)); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)
    \<le> SPECT (emb (\<lambda>(i, s). I b s) (lift_acost (E (a, s\<^sub>0) + for_exit_cost)))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_monadic_WHILEIET)
    subgoal for s
      apply (rule wfR2_If_if_wfR2)
      apply (cases s)
      by (auto simp: E_def for_it_cost_def wfC intro!: wfR2_sum_list)
    subgoal for s
      apply (cases s)
      apply (simp only: I'_def E_def case_prod_beta)
      unfolding SPECc2_def
      apply (refine_vcg \<open>-\<close>)
      apply (simp only: fst_conv snd_conv)
      subgoal for i t
        apply (cases "i < b")
        subgoal
          apply (simp only: if_True)
          apply (rule gwp_consume)
          apply (rule gwp_bindT_I)
          apply (rule gwp_use_spec[where X = "I (Suc i)" and T = "\<lambda>_. lift_acost (C i)"])
          subgoal using step[of i t] by (simp add: emb'_def)
          subgoal for x
            apply (refine_vcg \<open>-\<close>)
            subgoal
              apply (simp only: fst_conv snd_conv)
              apply (rule loop_body_conditionI)
              subgoal
                apply (rule lift_acost_mono)
                by (simp add: upt_conv_Cons acost_le_add_left)
              subgoal
                by (simp add: upt_conv_Cons lift_acost_propagate for_it_cost_def lift_acost_cost
                    one_enat_def add_ac)
              subgoal by simp
              done
            subgoal using ab by simp
            done
          done
        subgoal
          apply (simp only: if_False)
          apply (rule loop_exit_conditionI)
          apply (subgoal_tac "i = b")
           prefer 2 apply simp
          by (simp add: lift_acost_propagate for_exit_cost_def lift_acost_cost one_enat_def add_ac emb'_def)
        done
      done
    subgoal using ab I0 by (simp add: I'_def)
    done
  show ?thesis
    unfolding wfor_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF order_trans[OF W L]])
    by (auto simp: emb'_def E_def intro!: gwp_RETURNT_I)
qed

text \<open>
  A general loop: each iteration pays for its condition, its body and the loop overhead out
  of a potential \<open>E\<close> that the body decreases accordingly.
\<close>

lemma SPECT_single_emb': "SPECT [x \<mapsto> t] = SPECT (emb' (\<lambda>y. y = x) (\<lambda>_. t))"
  by (auto simp: emb'_def fun_eq_iff)

lemma acost_minus_le: "(a :: ('c, nat) acost) - b \<le> a"
  by (cases a; cases b) (auto simp: less_eq_acost_def minus_acost_alt)

lemma acost_le_add_nat: "(x :: ('c, nat) acost) \<le> x + y"
  by (cases x; cases y) (auto simp: less_eq_acost_def plus_acost_alt)

lemma acost_le_trans: "(a :: ('c, nat) acost) \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> a \<le> c"
  by (cases a; cases b; cases c) (auto simp: less_eq_acost_def intro: order_trans)

lemma while_rule:
  fixes E B :: "'s \<Rightarrow> (char list, nat) acost" and Cc :: "(char list, nat) acost"
  assumes I0: "I s\<^sub>0" and wfE: "\<And>s. wfR2 (E s)"
    and cond: "\<And>s. I s \<Longrightarrow> c s \<le> SPECT [g s \<mapsto> lift_acost Cc]"
    and body: "\<And>s. I s \<Longrightarrow> g s \<Longrightarrow> f s \<le> SPECT (emb (\<lambda>s'. I s'
                 \<and> E s' + (Cc + B s + cost ''if'' 1 + cost ''call'' 1) \<le> E s) (lift_acost (B s)))"
  shows "monadic_WHILEIT (\<lambda>_. True) c f s\<^sub>0
           \<le> SPECT (emb (\<lambda>s. I s \<and> \<not> g s) (lift_acost (E s\<^sub>0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
proof -
  have W: "monadic_WHILEIT (\<lambda>_. True) c f s\<^sub>0 \<le> monadic_WHILEIET I E c f s\<^sub>0"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  have L: "monadic_WHILEIET I E c f s\<^sub>0
      \<le> SPECT (emb (\<lambda>s. I s \<and> \<not> g s) (lift_acost (E s\<^sub>0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_monadic_WHILEIET)
    subgoal for s by (rule wfR2_If_if_wfR2) (rule wfE)
    subgoal for s
      apply (rule gwp_use_spec[OF cond[of s, unfolded SPECT_single_emb']], assumption)
      subgoal premises p for x
        apply (rule gwp_SPECT_I)
        apply (cases "g s")
        subgoal
          apply (simp only: p(2) if_True)
          apply (rule gwp_consume)
          apply (rule gwp_use_spec[OF body[OF p(1)]], assumption)
          subgoal premises q for s'
          proof (rule loop_body_conditionI)
            have h: "E s' + (Cc + B s + cost ''if'' 1 + cost ''call'' 1) \<le> E s"
              using q(2) by blast
            show "lift_acost (E s') \<le> lift_acost (E s)"
              using acost_le_trans[OF acost_le_add_nat h] by (rule lift_acost_mono)
            have "lift_acost (E s' + (Cc + B s + cost ''if'' 1 + cost ''call'' 1)) \<le> lift_acost (E s)"
              by (rule lift_acost_mono[OF h])
            then show "cost ''call'' 1 + (0 + lift_acost Cc + cost ''if'' 1) + lift_acost (B s)
                + lift_acost (E s') \<le> lift_acost (E s)"
              by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)
            show "I s'" using q(2) by blast
          qed
          done
        subgoal
          apply (simp only: p(2) if_False)
          apply (rule loop_exit_conditionI)
        proof -
          assume ng: "\<not> g s"
          have m: "lift_acost (E s\<^sub>0 - E s) \<le> lift_acost (E s\<^sub>0)"
            by (rule lift_acost_mono[OF acost_minus_le])
          have eq: "0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1)
                      = lift_acost (Cc + cost ''if'' 1 + cost ''call'' 1)"
            by (simp add: lift_acost_propagate lift_acost_cost one_enat_def)
          have "lift_acost (E s\<^sub>0 - E s) + (0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1))
              \<le> lift_acost (E s\<^sub>0) + lift_acost (Cc + cost ''if'' 1 + cost ''call'' 1)"
            unfolding eq by (rule acost_add_le_add[OF m]) (simp add: less_eq_acost_def)
          then show "Some (lift_acost (E s\<^sub>0 - E s) + (0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1)))
              \<le> emb (\<lambda>s. I s \<and> \<not> g s) (lift_acost (E s\<^sub>0 + (Cc + cost ''if'' 1 + cost ''call'' 1))) s"
            using p(1) ng by (simp add: emb'_def lift_acost_propagate)
        qed
        done
      done
    subgoal by (rule I0)
    done
  show ?thesis
    by (rule order_trans[OF W L])
qed

lemma sum_credits_add:
  fixes x y :: "(string,nat) acost"
  assumes "wfR2 x" "wfR2 y"
  shows "Sum_any (the_acost (x + y)) = Sum_any (the_acost x) + Sum_any (the_acost y)"
  using assms unfolding the_acost_propagate wfR2_def by (rule Sum_any.distrib)

lemma sum_credits_single: "Sum_any (the_acost (cost op (n::nat))) = n"
  by (simp add: cost_def zero_acost_def)

lemma sum_credits_mult:
  fixes c :: "(string,nat) acost"
  shows "Sum_any (the_acost (n *m c)) = n * Sum_any (the_acost c)"
  unfolding costmult_def by (cases "finite {x. the_acost c x \<noteq> 0}"; cases "n=0")
    (simp_all add: Sum_any_right_distrib)

lemma llvm_costed_refinement:
  assumes impl: "hn_refine A f B R m"
    and spec: "m \<le> SPECT (emb P (lift_acost T))"
  shows "llvm_htriple ($lift_acost T ** A) f (\<lambda>r. (EXS x. \<up>(P x) ** R x r) ** B)"
proof -
  have H: "hn_refine A f B (hr_comp R Id) (SPECT (emb P (lift_acost T)))"
    apply (rule hn_refine_result[OF impl])
    subgoal using spec by simp
    subgoal by (rule attains_sup_sv) simp
    done
  show ?thesis
    apply (rule ht_from_hnr[where \<Phi>=True and E=TId, simplified timerefineA_TId_eq])
    using H by (simp_all add: timerefine_id)
qed

lemma wfR2_costmult: "wfR2 (c :: ('a, nat) acost) \<Longrightarrow> wfR2 (k *m c)"
  unfolding wfR2_def costmult_def by (cases c) (auto elim!: finite_subset[rotated])

subsection \<open>Refining large solver loops\<close>

text \<open>The loops carry many arrays and counters. Keep the following rules
  local to \<open>sepref_solver\<close> so they only affect the selected refinements.\<close>

subsection \<open>Constant operands\<close>

text \<open>Check the common indices and divisors once. Returning a constant
  leaves every array in the surrounding frame unchanged.\<close>

lemma solver_numerals:
  "2 \<in> snats LENGTH(64)" "3 \<in> snats LENGTH(64)" "4 \<in> snats LENGTH(64)" "128 \<in> snats LENGTH(64)"
  by (simp_all add: snats_def max_snat_def)

lemma frame_constant:
  assumes "hn_refine \<box> c \<box> R a"
  shows "hn_refine G c G R a"
  using hn_refine_frame[OF assms entails_refl, where F=G] by simp

lemmas solver_constants =
  frame_constant[OF hn_snat_0] frame_constant[OF hn_snat_1]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(1)]]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(2)]]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(3)]]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(4)]]

subsection \<open>Tuple patterns\<close>

text \<open>When a loop unpacks a pair and uses only its components, the
  refinement can track those components directly. This avoids carrying
  a second, invalidated copy of every intermediate pair.\<close>

lemma unpack_pair:
  assumes frame: "G \<turnstile> hn_ctxt (A \<times>\<^sub>a B) p q ** F"
    and body: "\<And>a1' a2' a1 a2. hn_refine (hn_ctxt A a1' a1 ** hn_ctxt B a2' a2 ** F)
        (f a1 a2) (post a1' a2' a1 a2) R (g a1' a2')"
    and finish: "\<And>a1' a2' a1 a2. post a1' a2' a1 a2 \<turnstile> hn_ctxt A' a1' a1 ** hn_ctxt B' a2' a2 ** F'"
  shows "hn_refine G (case_prod f q) (hn_ctxt (A' \<times>\<^sub>a B') p q ** F') R
          (case_prod $ (\<lambda>\<^sub>2a1' a2'. g a1' a2') $ p)"
  apply (rule hn_refine_cons_pre[OF _ frame])
  apply (cases p; cases q)
  unfolding APP_def PROTECT2_def hn_ctxt_def
  by (simp only: prod.case prod_assn_pair_conv sep_conj_assoc,
      rule hn_refine_cons_post[OF body[unfolded hn_ctxt_def] finish[unfolded hn_ctxt_def]])

subsection \<open>Branch joins\<close>

text \<open>At a branch join, Sepref determines what each branch must free and
  which resources both branches keep. In the recursive solver the surrounding
  proof can bind hundreds of variables. Solve the join on its two input frames
  alone, then apply the resulting theorem to the original goal. The ordinary
  translation step remains available if the local proof does not apply.\<close>

method_setup solver_translation = \<open>Scan.succeed (fn ctxt =>
  let
    val ctxt = ctxt |> Context.proof_map
      (Sepref_Translate.sepref_comb_rules.del_thm @{thm hn_case_prod_simple'} #>
       fold Sepref_Translate.sepref_comb_rules.add_thm @{thms unpack_pair solver_constants})

    fun prove_join state =
      let
        val ((_, goal), inner) = Variable.focus_cterm NONE (Thm.cprem_of state 1) ctxt
        val target = HOLogic.dest_Trueprop (Thm.term_of (Drule.strip_imp_concl goal))
        val first = Term.maxidx_of_term target + 1
        fun fresh i t = Var (("result", first + i), fastype_of t)
        fun apply_join proof =
          resolve_tac ctxt (Variable.export inner ctxt [Goal.conclude proof]) 1 state
      in
        case strip_comb target of
          (head, [left, free_left, right, free_right, output]) =>
            list_comb (head, [left, fresh 0 free_left, right, fresh 1 free_right, fresh 2 output])
            |> HOLogic.mk_Trueprop |> Thm.cterm_of inner |> Goal.init
            |> SOLVED' (Sepref_Translate.side_merge_tac inner) 1
            |> Seq.maps apply_join
        | _ => Seq.empty
      end

    val translate = Sepref_Translate.trans_step_tac ctxt 1
    val step = COND (fn st => Sepref_Frame.is_merge (Logic.concl_of_goal (Thm.prop_of st) 1))
      (prove_join ORELSE translate) translate
  in SIMPLE_METHOD (IF_EXGOAL (K (REPEAT_DETERM step THEN
       Sepref_Constraints.process_constraint_slot ctxt)) 1) end)\<close>

text \<open>Use Sepref's standard phases with the local rules in the translation phase.\<close>

method sepref_solver =
  (sepref_dbg_preproc, sepref_dbg_cons_init, sepref_dbg_id,
   sepref_dbg_monadify, sepref_dbg_opt_init, solver_translation,
   sepref_dbg_opt, sepref_dbg_cons_solve, sepref_dbg_cons_solve, sepref_dbg_constraints)

end
