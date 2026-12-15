section \<open>Accounting for pure evaluation and control on the word RAM\<close>
theory Costed_Eval
  imports RAM_Arrays RAM_Arithmetic
begin

text \<open>An expression evaluates to a cost and a value. Forming a literal,
  referring to a variable and closing a lambda cost one each. An
  application evaluates both operands and pays one for entering the
  function, in addition to the cost of evaluating the body. The cost
  component is instrumentation. The program never inspects it.

  A lambda costs one whatever it captures, and a tuple is one value
  however many components it has. Like the LLVM semantics, the model
  keeps neither in memory and has no stack of activation records. The
  program text is fixed, so the work of storing them is at most a
  constant of the program per step. The model does not count it.\<close>

type_synonym 'a measured = "nat \<times> 'a"

definition atom_cost :: "'a \<Rightarrow> 'a measured" where "atom_cost x = (1,x)"

definition charge_eval :: "nat \<Rightarrow> 'a measured \<Rightarrow> 'a measured" where
  "charge_eval a x = (a + fst x, snd x)"

definition apply_cost :: "('a \<Rightarrow> 'b measured) measured \<Rightarrow> 'a measured \<Rightarrow> 'b measured" where
  "apply_cost f x = charge_eval (1 + fst f + fst x) (snd f (snd x))"

definition eval_rel :: "nat \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'b measured \<Rightarrow> bool" where
  "eval_rel n R a b \<longleftrightarrow> fst b \<le> n \<and> R a (snd b)"

lemma atom_rule: "R x y \<Longrightarrow> eval_rel 1 R x (atom_cost y)"
  by (simp add: eval_rel_def atom_cost_def)

lemma const_rule: "eval_rel 1 (=) x (atom_cost x)"
  by (rule atom_rule, rule refl)

lemma lambda_rule:
  "(\<And>x y. R x y \<Longrightarrow> eval_rel d S (f x) (g y)) \<Longrightarrow>
    eval_rel 1 (rel_fun R (eval_rel d S)) f (atom_cost g)"
  by (rule atom_rule, rule rel_funI)

lemma apply_rule:
  assumes f: "eval_rel i (rel_fun R (eval_rel d S)) f g" and x: "eval_rel j R x y"
  shows "eval_rel (1 + i + j + d) S (f x) (apply_cost g y)"
proof -
  have ev: "eval_rel d S (f x) (snd g (snd y))"
    using f x unfolding eval_rel_def rel_fun_def by blast
  show ?thesis using f x ev unfolding eval_rel_def apply_cost_def charge_eval_def
    by (simp only: fst_conv snd_conv simp_thms) arith
qed

definition split_cost where
  "split_cost f = atom_cost (\<lambda>(a,b). apply_cost (f a) (atom_cost b))"

text \<open>The time of forming an action and that of executing it are separate. Execution uses
  the same word registers, data and memory. Each instruction that the LLVM semantics charges
  pays for at most \<open>step_rate\<close> steps of the word program. The translation checks this
  constant against each loop and recursive body and the residual cost of the entry point.\<close>

definition step_rate :: nat where "step_rate = 262144"

text \<open>An arithmetic or array operation is first simulated by a word program that takes one
  step per charge. \<open>meter_rel\<close> bounds the steps of its metered version by those charges.\<close>

definition meter_rel :: "nat \<Rightarrow> nat \<Rightarrow> ('w::len2,'a) ram_prog \<Rightarrow> ('w,'a) ram_prog \<Rightarrow> bool" where
  "meter_rel n d p q \<longleftrightarrow> (\<forall>s x t s'. run p s = SUCC x t s' \<longrightarrow> t<n \<longrightarrow>
     (\<exists>u. run q s = SUCC x u s' \<and> u \<le> step_rate * t + d))"

lemma meterI:
  assumes "\<And>s x t s'. run p s = SUCC x t s' \<Longrightarrow> t<n \<Longrightarrow>
    \<exists>u. run q s = SUCC x u s' \<and> u \<le> step_rate * t + d"
  shows "meter_rel n d p q"
  using assms unfolding meter_rel_def by blast

lemma meterD:
  assumes "meter_rel n d p q" "run p s = SUCC x t s'" "t<n"
  obtains u where "run q s = SUCC x u s'" "u \<le> step_rate * t + d"
  using assms unfolding meter_rel_def by blast

definition debit :: "nat \<Rightarrow> ('w::len2,'a) ram_prog \<Rightarrow> ('w,'a) ram_prog" where
  "debit d p = Monad.bind (Monad.consume d) (\<lambda>_. p)"

definition invoke :: "('w::len2,'a) ram_prog measured \<Rightarrow> ('w,'a) ram_prog" where
  "invoke x = debit (fst x) (snd x)"

lemma run_debit:
  "run (debit d p) s = addcost d (run p s)"
  by (simp add: debit_def run_bind Monad.consume_def)

definition return_cost where
  "return_cost x = atom_cost (debit 1 (Monad.return x))"

definition bind_cost where
  "bind_cost p = atom_cost (\<lambda>f. atom_cost
    (debit 1 (Monad.bind p (\<lambda>x. debit 1 (invoke (f x))))))"

definition call_cost where "call_cost p = atom_cost (ram_call p)"

definition branch_cost where
  "branch_cost c = atom_cost (\<lambda>p. atom_cost (\<lambda>q. atom_cost (ram_if c p q)))"

end
