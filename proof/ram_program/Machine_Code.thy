section \<open>Generating a word-addressed solver and checking its transfer theorem\<close>
theory Machine_Code
  imports "Mikan_Cycle_Entry.Cycle_Entry" "Mikan_RAM_State.RAM_Arrays" "Mikan_RAM_State.RAM_Arithmetic"
begin
hide_const (open) Correctness.cost

lemma flag_codec:
  "word_codec TYPE('w::len2) ((=)::1 word \<Rightarrow> _)"
  by (rule scalar_codec) (simp add: Suc_le_eq)

lemma region_call_mono:
  "M.mono_body (\<lambda>rec. wregion_body_impl (\<lambda>x. ll_call (rec x)) a)"
  by (rule mono_body_consume[OF wregion_body_impl_mono])

lemma walk_call_mono:
  "M.mono_body (\<lambda>rec. wwalk_body_impl (\<lambda>x. ll_call (rec x)) a)"
  by (rule mono_body_consume[OF wwalk_body_impl_mono])

text \<open>Translate from the actual typed LLVM definitions. Shared helpers
  stay shared. Every instruction is justified by a theorem, including
  the field count checks for allocation and update.\<close>

ML_file "Word_Machine.ML"
setup \<open>Word_Machine.define_solver\<close>

abbreviation reply_rel where
  "reply_rel \<equiv> rel_prod (rel_prod (=) (rel_prod handle_rel handle_rel))
                   (rel_prod (=) handle_rel)"

theorem machine_refines:
  fixes n :: "'w::len2 word"
  shows "ram_rel reply_rel (wcycle_entry_impl n m s p) (machine_solver n m s (word_handle p))"
  by (rule rel_funD[OF rel_funD[OF rel_funD[OF rel_funD[OF machine_solver_transfer]]]])
     (simp_all add: handle_rel_def)

ML_val \<open>if null (Thm_Deps.all_oracles @{thms machine_refines})
  then () else error "Oracle in word RAM translation"\<close>

end
