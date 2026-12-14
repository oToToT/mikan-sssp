section \<open>Charging the complete word program for evaluation and memory operations\<close>
theory Metered_Code
  imports "Mikan_RAM_Program.Machine_Code" "Mikan_RAM_Meter.Meter_Arrays"
begin
hide_const (open) Correctness.cost

ML_file "Meter_Program.ML"

setup \<open>Meter_Program.define_solver\<close>

definition costed_call where
  "costed_call n m s p =
    invoke (apply_cost (apply_cost (apply_cost (apply_cost costed_solver (atom_cost n))
       (atom_cost m)) (atom_cost s)) (atom_cost p))"

theorem costed_call_sim:
  fixes n :: "'w::len2 word"
  shows "meter_rel (max_snat LENGTH('w)) step_rate
    (machine_solver n m s p) (costed_call n m s p)"
proof -
  note first = apply_rule[OF costed_solver_transfer[OF order_refl] const_rule]
  note second = apply_rule[OF first const_rule]
  note third = apply_rule[OF second const_rule]
  note out = apply_rule[OF third const_rule]
  show ?thesis unfolding costed_call_def
    by (rule meter_mono[OF invoke_sim[OF out] order_refl]) (simp add: step_rate_def)
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms costed_call_sim})
  then () else error "Oracle in word program accounting"\<close>

end
