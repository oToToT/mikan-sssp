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

lemma meter_while:
  assumes b: "\<And>x. meter_rel N a (b x) (B x)" and f: "\<And>x. meter_rel N d (f x) (F x)"
    and budget: "1 + (a + ((d+0)+0)) \<le> step_rate"
  shows "meter_rel N 0 (ram_while b f x) (ram_while B F x)"
proof -
  have step: "meter_rel n 0 (ram_while b f y) (ram_while B F y)" if "n\<le>N" for n y
    using that
  proof (induction n arbitrary: y)
    case 0 then show ?case by (simp add: meter_rel_def)
  next
    case (Suc n)
    have n: "n\<le>N" using Suc.prems by simp
    show ?case
      apply (subst ram_while_eq)
      apply (subst ram_while_eq[of B F])
      apply (subst (2) call_as_debit)
      apply (rule meter_call[OF _ budget], rule meter_bind[OF meter_mono[OF b n order_refl]])
      apply (rule meter_if[OF _ meter_refl], rule meter_bind[OF meter_mono[OF f n order_refl]])
      by (rule Suc.IH[OF n])
  qed
  show ?thesis by (rule step[OF order_refl])
qed

definition test_cost where
  "test_cost f x = debit 1 (invoke (f x))"

definition while_cost where
  "while_cost b = atom_cost (\<lambda>f. atom_cost (\<lambda>x.
      atom_cost (debit 1 (ram_while (test_cost b) (test_cost f) x))))"

lemma test_rule:
  "rel_fun (=) (eval_rel i (meter_rel n a)) b B \<Longrightarrow>
     meter_rel n (1 + (i+a)) (b x) (test_cost B x)"
  unfolding test_cost_def by (rule debit_sim, rule invoke_sim, erule rel_funD, rule refl)

lemma exit_cost:
  "meter_rel n 0 p q \<Longrightarrow> meter_rel n 1 p (debit 1 q)"
  by (rule meter_mono[OF debit_sim[where b=1] order_refl], assumption, simp)

lemma while_rule:
  assumes budget: "1 + ((1+(i+a)) + (((1+(j+d))+0)+0)) \<le> step_rate"
  shows "eval_rel 1 (rel_fun (rel_fun (=) (eval_rel i (meter_rel n a)))
    (eval_rel 1 (rel_fun (rel_fun (=) (eval_rel j (meter_rel n d)))
      (eval_rel 1 (rel_fun (=) (eval_rel 1 (meter_rel n 1)))))))
    ram_while (atom_cost while_cost)"
  unfolding while_cost_def
  apply (intro atom_rule rel_funI)
  apply hypsubst
  apply (rule exit_cost, rule meter_while[OF _ _ budget])
  by (rule test_rule, assumption)+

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

lemma meter_rec:
  fixes F :: "('a \<Rightarrow> ('w::len2,'b) ram_prog) \<Rightarrow> 'a \<Rightarrow> ('w,'b) ram_prog"
  assumes mono: "\<And>x. M.mono_body (\<lambda>r. F (\<lambda>a. ram_call (r a)) x)"
    and body: "\<And>k. k \<le> max_snat LENGTH('w) \<Longrightarrow> rel_fun (rel_fun (=) (eval_rel 1 (meter_rel k 0)))
       (eval_rel i (rel_fun (=) (eval_rel j (meter_rel k a)))) F G"
    and budget: "1 + rec_extra i j a \<le> step_rate"
    and limit: "n \<le> max_snat LENGTH('w)"
  shows "meter_rel n (rec_extra i j a) (ram_rec F x) (descend n G x)"
  using limit
proof (induction n arbitrary: x)
  case 0 show ?case by (simp add: meter_rel_def)
next
  case (Suc n)
  have pred: "n \<le> max_snat LENGTH('w)" using Suc.prems by simp
  have cb: "rel_fun (=) (eval_rel 1 (meter_rel (Suc n) 0))
     (\<lambda>a. ram_call (ram_rec F a)) (\<lambda>a. atom_cost (debit 1 (descend n G a)))"
    by (intro rel_funI atom_rule, hypsubst, rule meter_call[OF Suc.IH[OF pred] budget])
  show ?case
    apply (subst ram_rec_eq[OF mono])
    apply (subst descend.simps)
    apply (simp only: suspend_ram_eq)
    apply (rule debit_sim, rule invoke_sim)
    apply (rule apply_rule[where x=x and R="(=)"])
    apply (rule rel_funD[OF body[OF Suc.prems]])
    apply (rule cb)
    by (rule const_rule)
qed

definition rec_cost ::
    "(('w::len2,'a,'b) callback \<Rightarrow> ('w,'a,'b) callback measured) \<Rightarrow> ('w,'a,'b) callback" where
  "rec_cost F x = atom_cost (suspend_ram (\<lambda>_. descend (max_snat LENGTH('w)) F x))"

definition close_rec where
  "close_rec G = charge_eval (1+fst G) (atom_cost (rec_cost (snd G)))"

lemma rec_rule:
  fixes F :: "('a \<Rightarrow> ('w::len2,'b) ram_prog) \<Rightarrow> 'a \<Rightarrow> ('w,'b) ram_prog"
  assumes mono: "\<And>x. M.mono_body (\<lambda>r. F (\<lambda>a. ram_call (r a)) x)"
    and body: "\<And>k. k \<le> max_snat LENGTH('w) \<Longrightarrow> eval_rel l (rel_fun (rel_fun (=) (eval_rel 1 (meter_rel k 0)))
       (eval_rel i (rel_fun (=) (eval_rel j (meter_rel k a))))) F G"
    and budget: "1 + rec_extra i j a \<le> step_rate"
    and limit: "n \<le> max_snat LENGTH('w)"
  shows "eval_rel (1+l+1) (rel_fun (=) (eval_rel 1
      (meter_rel n (rec_extra i j a))))
    (ram_rec F) (close_rec G)"
proof -
  have cost: "fst G \<le> l" using body[OF order_refl] unfolding eval_rel_def by blast
  have R: "rel_fun (rel_fun (=) (eval_rel 1 (meter_rel n 0)))
       (eval_rel i (rel_fun (=) (eval_rel j (meter_rel n a)))) F (snd G)" if "n \<le> max_snat LENGTH('w)" for n
    using body[OF that] unfolding eval_rel_def by blast
  have step: "rel_fun (=) (eval_rel 1 (meter_rel n (rec_extra i j a)))
       (ram_rec F) (rec_cost (snd G))"
    unfolding rec_cost_def suspend_ram_eq
    by (intro rel_funI atom_rule, hypsubst,
        rule meter_mono[OF meter_rec[OF mono R budget order_refl] limit order_refl])
  show ?thesis using step cost by (simp add: close_rec_def charge_eval_def atom_cost_def eval_rel_def)
qed

end
