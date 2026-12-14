section \<open>Accounting for pure evaluation and control on the word RAM\<close>
theory Costed_Eval
  imports "Mikan_RAM_State.RAM_Arrays" "Mikan_RAM_State.RAM_Arithmetic"
begin

text \<open>An expression evaluates to a cost and a value. Forming a literal,
  referring to a variable and closing a lambda cost one each. An
  application evaluates both operands and pays one for entering the
  function, in addition to the cost of evaluating the body. The cost
  component is instrumentation. The program never inspects it.\<close>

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

lemma pair_rule:
  "eval_rel 1 (rel_fun (=) (eval_rel 1 (rel_fun (=) (eval_rel 1 (=)))))
     Pair (atom_cost (\<lambda>a. atom_cost (\<lambda>b. atom_cost (a,b))))"
  by (auto simp: rel_fun_def eval_rel_def atom_cost_def)

definition split_cost where
  "split_cost f = atom_cost (\<lambda>(a,b). apply_cost (f a) (atom_cost b))"

lemma split_rule:
  "eval_rel 1 (rel_fun (rel_fun (=) (eval_rel i (rel_fun (=) (eval_rel j R))))
     (eval_rel 1 (rel_fun (=) (eval_rel (1+i+1+j) R)))) case_prod (atom_cost split_cost)"
  apply (intro atom_rule rel_funI)
  unfolding split_cost_def
  apply (intro atom_rule rel_funI)
  subgoal for f g p q
  proof -
    assume f: "rel_fun (=) (eval_rel i (rel_fun (=) (eval_rel j R))) f g" and e: "p=q"
    show ?thesis unfolding e
      by (cases q, simp only: prod.case, rule apply_rule[OF rel_funD[OF f refl] const_rule])
  qed
  done

text \<open>The time of forming an action and that of executing it are
  separate. Execution uses the same word registers, data and memory.
  In the comparison below each charge in the first semantics can pay
  a constant number of steps. The additive allowance covers straight
  line work before the first charge or after the last one. The index n
  permits induction on the depth of recursive calls.\<close>

text \<open>The translation below checks this constant against each
  loop and recursive body and the residual cost of the entry point.\<close>
definition step_rate :: nat where "step_rate = 262144"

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

lemma meter_mono:
  assumes r: "meter_rel n d p q" and k: "k\<le>n" and d: "d\<le>e"
  shows "meter_rel k e p q"
proof (rule meterI)
  fix s x t s' assume step: "run p s = SUCC x t s'" and t: "t<k"
  obtain u where eq: "run q s = SUCC x u s'" and le: "u \<le> step_rate*t+d"
    by (rule meterD[OF r step less_le_trans[OF t k]])
  show "\<exists>u. run q s = SUCC x u s' \<and> u \<le> step_rate*t+e" using eq le d by auto
qed

definition debit :: "nat \<Rightarrow> ('w::len2,'a) ram_prog \<Rightarrow> ('w,'a) ram_prog" where
  "debit d p = Monad.bind (Monad.consume d) (\<lambda>_. p)"

definition invoke :: "('w::len2,'a) ram_prog measured \<Rightarrow> ('w,'a) ram_prog" where
  "invoke x = debit (fst x) (snd x)"

lemma run_debit:
  "run (debit d p) s = addcost d (run p s)"
  by (simp add: debit_def run_bind Monad.consume_def)

lemma debit_sim:
  assumes "meter_rel n a p q"
  shows "meter_rel n (b+a) p (debit b q)"
proof (rule meterI)
  fix s x t s' assume r: "run p s = SUCC x t s'" and t: "t<n"
  obtain u where eq: "run q s = SUCC x u s'" and le: "u \<le> step_rate*t+a"
    by (rule meterD[OF assms r t])
  show "\<exists>u. run (debit b q) s = SUCC x u s' \<and> u \<le> step_rate*t+(b+a)"
    by (simp add: run_debit eq) (use le in arith)
qed

lemma invoke_sim:
  "eval_rel i (meter_rel n d) p q \<Longrightarrow> meter_rel n (i+d) p (invoke q)"
  unfolding eval_rel_def invoke_def
  by (elim conjE, rule meter_mono[OF debit_sim order_refl], assumption, simp)

lemma meter_bind:
  assumes p: "meter_rel n a p q" and f: "\<And>x. meter_rel n b (f x) (g x)"
  shows "meter_rel n (a+b) (Monad.bind p f) (Monad.bind q g)"
proof (rule meterI)
  fix s x t s'
  assume ok: "run (Monad.bind p f) s = SUCC x t s'" and t: "t<n"
  obtain v l r h where L: "run p s = SUCC v l h" and U: "run (f v) h = SUCC x r s'" and T: "t=l+r"
    by (rule bind_succE[OF ok]) blast
  have small: "l<n" "r<n" using t T by arith+
  obtain i where i: "run q s = SUCC v i h" "i \<le> step_rate*l+a" by (rule meterD[OF p L small(1)])
  obtain j where j: "run (g v) h = SUCC x j s'" "j \<le> step_rate*r+b" by (rule meterD[OF f U small(2)])
  have bill: "i+j \<le> step_rate*t+(a+b)" using i(2) j(2) unfolding T distrib_left by arith
  show "\<exists>u. run (Monad.bind q g) s = SUCC x u s' \<and> u \<le> step_rate*t+(a+b)"
    by (rule exI[where x="i+j"]) (simp add: run_bind i j bill)
qed

definition return_cost where
  "return_cost x = atom_cost (debit 1 (Monad.return x))"

definition bind_cost where
  "bind_cost p = atom_cost (\<lambda>f. atom_cost
    (debit 1 (Monad.bind p (\<lambda>x. debit 1 (invoke (f x))))))"

lemma return_rule:
  "eval_rel 1 (rel_fun (=) (eval_rel 1 (meter_rel n 1))) Monad.return (atom_cost return_cost)"
  by (simp add: atom_cost_def return_cost_def eval_rel_def rel_fun_def meter_rel_def run_debit run_simps)

lemma bind_rule:
  "eval_rel 1 (rel_fun (meter_rel n a) (eval_rel 1
     (rel_fun (rel_fun (=) (eval_rel i (meter_rel n b)))
       (eval_rel 1 (meter_rel n (1+(a+(1+(i+b)))))))))
     Monad.bind (atom_cost bind_cost)"
  unfolding bind_cost_def
  apply (intro atom_rule rel_funI)
  apply (rule debit_sim, rule meter_bind, assumption)
  by (rule debit_sim, rule invoke_sim, erule rel_funD, rule refl)

lemma run_ram_call:
  "run (ram_call p) s = addcost 1 (run p s)"
  by (simp add: ram_call_def run_bind Monad.consume_def)

lemma callE:
  assumes "run (ram_call p) s = SUCC x t s'"
  obtains u where "run p s = SUCC x u s'" "t=1+u"
  using assms unfolding run_ram_call by (cases "run p s") auto

lemma meter_call:
  assumes r: "meter_rel n a p q" and lim: "b+a \<le> step_rate"
  shows "meter_rel (Suc n) 0 (ram_call p) (debit b q)"
proof (rule meterI)
  fix s x t s'
  assume ok: "run (ram_call p) s = SUCC x t s'" and bound: "t<Suc n"
  obtain v where p: "run p s = SUCC x v s'" and t: "t=1+v" by (rule callE[OF ok])
  have v: "v<n" using bound t by simp
  obtain u where eq: "run q s = SUCC x u s'" and le: "u \<le> step_rate*v+a" by (rule meterD[OF r p v])
  have bill: "b+u \<le> step_rate*t + 0" using le lim unfolding t distrib_left mult_1_right by arith
  show "\<exists>u. run (debit b q) s = SUCC x u s' \<and> u \<le> step_rate*t + 0"
    by (rule exI[where x="b+u"]) (simp only: bill run_debit eq addcost.simps simp_thms)
qed

lemma meter_step:
  assumes r: "meter_rel n a p q"
  shows "meter_rel n a (ram_call p) (ram_call q)"
proof (rule meterI)
  fix s x t s'
  assume ok: "run (ram_call p) s = SUCC x t s'" and bound: "t<n"
  obtain v where p: "run p s = SUCC x v s'" and t: "t=1+v" by (rule callE[OF ok])
  have v: "v<n" using bound t by simp
  obtain u where eq: "run q s = SUCC x u s'" and le: "u \<le> step_rate*v+a" by (rule meterD[OF r p v])
  have rate: "1 \<le> step_rate" by (simp add: step_rate_def)
  have bill: "1+u \<le> step_rate*t + a" using le rate unfolding t distrib_left mult_1_right by arith
  show "\<exists>u. run (ram_call q) s = SUCC x u s' \<and> u \<le> step_rate*t + a"
    by (rule exI[where x="1+u"]) (simp only: bill run_ram_call eq addcost.simps simp_thms)
qed

lemma meter_if:
  assumes thenp: "meter_rel n a p q" and elsep: "meter_rel n b f g"
  shows "meter_rel n (a+b) (ram_if c p f) (ram_if c q g)"
proof -
  have r: "meter_rel n (a+b) (if c\<noteq>0 then p else f) (if c\<noteq>0 then q else g)"
    by (cases "c\<noteq>0") (simp_all add: meter_mono[OF thenp order_refl] meter_mono[OF elsep order_refl])
  show ?thesis using meter_step[OF r] unfolding ram_if_def ram_call_def .
qed

definition call_cost where "call_cost p = atom_cost (ram_call p)"

definition branch_cost where
  "branch_cost c = atom_cost (\<lambda>p. atom_cost (\<lambda>q. atom_cost (ram_if c p q)))"

lemma call_rule:
  "eval_rel 1 (rel_fun (meter_rel n a) (eval_rel 1 (meter_rel n a))) ram_call (atom_cost call_cost)"
  unfolding call_cost_def by (intro atom_rule rel_funI meter_step)

lemma branch_rule:
  "eval_rel 1 (rel_fun (=) (eval_rel 1 (rel_fun (meter_rel n a)
    (eval_rel 1 (rel_fun (meter_rel n b) (eval_rel 1 (meter_rel n (a+b))))))))
    ram_if (atom_cost branch_cost)"
  unfolding branch_cost_def
  by (intro atom_rule rel_funI; hypsubst, rule meter_if, assumption+)

end
