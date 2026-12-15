section \<open>Charging loop tests and recursive calls\<close>
theory Meter_Control
  imports Costed_Eval
begin

lemma ram_rec_eq:
  assumes mono: "\<And>x. M.mono_body (\<lambda>r. F (\<lambda>a. ram_call (r a)) x)"
  shows "ram_rec F x = F (\<lambda>a. ram_call (ram_rec F a)) x"
  unfolding ram_rec_def by (subst REC_unfold[OF reflexive mono]) (rule refl)

lemma ram_while_eq:
  "ram_while b f x = ram_call
    (Monad.bind (b x) (\<lambda>v. ram_if v (Monad.bind (f x) (ram_while b f)) (Monad.return x)))"
  unfolding ram_while_def[abs_def]
  by (subst ram_rec_eq, pf_mono_prover, rule refl)

lemma call_as_debit: "ram_call p = debit 1 p"
  by (simp add: ram_call_def debit_def)

lemma meter_refl: "meter_rel n 0 p p"
proof (rule meterI)
  fix s x t s' assume r: "run p s = SUCC x t s'"
  have "t \<le> step_rate*t" using mult_le_mono1[of 1 step_rate t] by (simp add: step_rate_def)
  then show "\<exists>u. run p s = SUCC x u s' \<and> u \<le> step_rate*t + 0" by (simp add: r)
qed

definition test_cost where
  "test_cost f x = debit 1 (invoke (f x))"

definition while_cost where
  "while_cost b = atom_cost (\<lambda>f. atom_cost (\<lambda>x.
      atom_cost (debit 1 (ram_while (test_cost b) (test_cost f) x))))"

text \<open>The quantity below is an unsigned word, one half of the
  address space. A counter decremented on recursive descent suffices
  even if every charged call creates a fresh activation. The zero case
  can only be reached outside the proved budget.\<close>

type_synonym ('w,'a,'b) callback = "'a \<Rightarrow> ('w,'b) ram_prog measured"

text \<open>An action can be constructed in a branch that is never
  taken. Delay the recursive descent until that action is run.\<close>

definition suspend_ram :: "(unit \<Rightarrow> ('w::len2,'a) ram_prog) \<Rightarrow> ('w,'a) ram_prog" where
  "suspend_ram f = M.M (\<lambda>s. run (f ()) s)"

lemma suspend_ram_eq: "suspend_ram f = f ()"
  unfolding suspend_ram_def by (cases "f ()") simp

primrec descend ::
  "nat \<Rightarrow> (('w::len2,'a,'b) callback \<Rightarrow> ('w,'a,'b) callback measured) \<Rightarrow>
     'a \<Rightarrow> ('w,'b) ram_prog" where
  "descend 0 F x = Monad.fail ()"
| "descend (Suc n) F x = debit 4 (invoke (apply_cost
    (F (\<lambda>a. atom_cost (suspend_ram (\<lambda>_. debit 1 (descend n F a))))) (atom_cost x)))"

abbreviation rec_extra :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rec_extra i j a \<equiv> 4 + ((1+i+1+j)+a)"

definition rec_cost ::
    "(('w::len2,'a,'b) callback \<Rightarrow> ('w,'a,'b) callback measured) \<Rightarrow> ('w,'a,'b) callback" where
  "rec_cost F x = atom_cost (suspend_ram (\<lambda>_. descend (max_snat LENGTH('w)) F x))"

definition close_rec where
  "close_rec G = charge_eval (1+fst G) (atom_cost (rec_cost (snd G)))"

end
