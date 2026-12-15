section \<open>The metered word program and its simulation theorem\<close>
theory Word_Code
  imports Word_Interface
begin
hide_const (open) Correctness.cost

lemma region_call_mono:
  "M.mono_body (\<lambda>rec. wregion_body_impl (\<lambda>x. ll_call (rec x)) a)"
  by (rule mono_body_consume[OF wregion_body_impl_mono])

lemma walk_call_mono:
  "M.mono_body (\<lambda>rec. wwalk_body_impl (\<lambda>x. ll_call (rec x)) a)"
  by (rule mono_body_consume[OF wwalk_body_impl_mono])

text \<open>Translate the typed LLVM definitions directly into word programs that count their
  steps. Shared helpers stay shared. A rule of \<open>Word_Sim\<close> justifies every instruction,
  and the translation proves the field counts of allocation and update and the step
  budget of every loop and recursive body.\<close>

ML_file "Word_Program.ML"
setup \<open>Word_Program.define_solver\<close>

definition costed_call where
  "costed_call n m s p =
    invoke (apply_cost (apply_cost (apply_cost (apply_cost costed_solver (atom_cost n))
       (atom_cost m)) (atom_cost s)) (atom_cost p))"

text \<open>The word program pays at most \<open>step_rate\<close> steps for every instruction the LLVM
  program is charged, plus \<open>step_rate\<close> steps in total.\<close>

theorem word_program_refines:
  fixes n :: "'w::len2 word"
  shows "word_sim (max_snat LENGTH('w)) step_rate reply_rel
    (wcycle_entry_impl n m s p) (costed_call n m s (word_handle p))"
proof -
  have p: "handle_rel p (word_handle p :: 'w handle_words)" by (simp add: handle_rel_def)
  note first = apply_rule[OF costed_solver_transfer[OF order_refl] const_rule]
  note second = apply_rule[OF first const_rule]
  note third = apply_rule[OF second const_rule]
  note out = apply_rule[OF third atom_rule[where R=handle_rel, OF p]]
  show ?thesis unfolding costed_call_def
    by (rule word_sim_mono[OF word_sim_invoke[OF out] order_refl]) (simp add: step_rate_def)
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms word_program_refines})
  then () else error "Oracle in the word program"\<close>

end
