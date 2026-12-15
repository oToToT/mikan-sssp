section \<open>From a timed LLVM run to a run of the metered word program\<close>
theory Word_Sim
  imports Meter_Arrays
begin

text \<open>One relation connects the two semantics. Whenever the LLVM program p succeeds from a
  memory that the cells s materialize, with fewer than n charged instructions and room for
  the blocks it allocates, the word program q succeeds from s. The results are related by
  R, the final cells materialize the final LLVM memory, the allocation frontier grows by
  at most the charges, and q takes at most \<open>step_rate\<close> steps per charge plus d.
  The bound n permits induction on the depth of recursive calls, since every call is
  charged.\<close>

definition word_sim ::
    "nat \<Rightarrow> nat \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a llM \<Rightarrow> ('w::len2,'b) ram_prog \<Rightarrow> bool" where
  "word_sim n d R p q \<longleftrightarrow> (\<forall>h x c h' s.
    run p h = SUCC x c h' \<longrightarrow> wfR2 c \<longrightarrow> charges c < n \<longrightarrow> materializes h s \<longrightarrow> room_for s c \<longrightarrow>
    (\<exists>y u s'. run q s = SUCC y u s' \<and> R x y \<and> materializes h' s' \<and>
       unat (high_water s') \<le> unat (high_water s) + charges c \<and> u \<le> step_rate * charges c + d))"

lemma word_simI:
  assumes "\<And>h x c h' s. run p h = SUCC x c h' \<Longrightarrow> wfR2 c \<Longrightarrow> charges c < n \<Longrightarrow>
      materializes h s \<Longrightarrow> room_for s c \<Longrightarrow>
    \<exists>y u s'. run q s = SUCC y u s' \<and> R x y \<and> materializes h' s' \<and>
       unat (high_water s') \<le> unat (high_water s) + charges c \<and> u \<le> step_rate * charges c + d"
  shows "word_sim n d R p q"
  using assms unfolding word_sim_def by blast

lemma word_simD:
  assumes "word_sim n d R p q" "run p h = SUCC x c h'" "wfR2 c" "charges c < n"
    "materializes h s" "room_for s c"
  obtains y u s' where "run q s = SUCC y u s'" "R x y" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water s) + charges c" "u \<le> step_rate * charges c + d"
  using assms unfolding word_sim_def by blast

lemma word_sim_mono:
  fixes q :: "('w::len2,'v) ram_prog"
  assumes r: "word_sim n a R p q" and k: "k \<le> n" and d: "a \<le> b"
  shows "word_sim k b R p q"
proof (rule word_simI)
  fix h x c h' and s :: "'w flat_store"
  assume run: "run p h = SUCC x c h'" and wf: "wfR2 c" and lim: "charges c < k"
    and st: "materializes h s" and room: "room_for s c"
  obtain y u s' where out: "run q s = SUCC y u s'" "R x y" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water s) + charges c" "u \<le> step_rate * charges c + a"
    by (rule word_simD[OF r run wf less_le_trans[OF lim k] st room])
  show "\<exists>y u s'. run q s = SUCC y u s' \<and> R x y \<and> materializes h' s' \<and>
      unat (high_water s') \<le> unat (high_water s) + charges c \<and> u \<le> step_rate * charges c + b"
    using out d by auto
qed

text \<open>The primitive operations are simulated in two steps: by a word program that charges
  exactly the LLVM instructions, then by its metered version.\<close>

lemma word_sim_compose:
  fixes r :: "('w::len2,'v) ram_prog"
  assumes p: "ram_rel R p q" and q: "meter_rel n d q r"
  shows "word_sim n d R p r"
proof (rule word_simI)
  fix h x c h' and s :: "'w flat_store"
  assume run: "run p h = SUCC x c h'" and wf: "wfR2 c" and lim: "charges c < n"
    and st: "materializes h s" and room: "room_for s c"
  obtain y s' where mid: "run q s = SUCC y (charges c) s'" "R x y" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water s) + charges c"
    by (rule ram_run[OF p run wf st room])
  obtain u where out: "run r s = SUCC y u s'" "u \<le> step_rate * charges c + d"
    by (rule meterD[OF q mid(1) lim])
  show "\<exists>y u s'. run r s = SUCC y u s' \<and> R x y \<and> materializes h' s' \<and>
      unat (high_water s') \<le> unat (high_water s) + charges c \<and> u \<le> step_rate * charges c + d"
    using out mid by blast
qed

subsection \<open>Control\<close>

lemma word_sim_return: "R x y \<Longrightarrow> word_sim n 0 R (Monad.return x) (Monad.return y)"
  by (rule word_simI) (auto simp: run_simps)

lemma word_sim_debit:
  fixes q :: "('w::len2,'v) ram_prog"
  assumes r: "word_sim n a R p q"
  shows "word_sim n (b+a) R p (debit b q)"
proof (rule word_simI)
  fix h x c h' and s :: "'w flat_store"
  assume run: "run p h = SUCC x c h'" and wf: "wfR2 c" and lim: "charges c < n"
    and st: "materializes h s" and room: "room_for s c"
  obtain y u s' where out: "run q s = SUCC y u s'" "R x y" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water s) + charges c" "u \<le> step_rate * charges c + a"
    by (rule word_simD[OF r run wf lim st room])
  show "\<exists>y u s'. run (debit b q) s = SUCC y u s' \<and> R x y \<and> materializes h' s' \<and>
      unat (high_water s') \<le> unat (high_water s) + charges c \<and> u \<le> step_rate * charges c + (b+a)"
    using out by (simp add: run_debit)
qed

lemma word_sim_bind:
  fixes q :: "('w::len2,'v) ram_prog"
  assumes p: "word_sim n a R p q" and f: "\<And>x y. R x y \<Longrightarrow> word_sim n b S (f x) (g y)"
  shows "word_sim n (a+b) S (Monad.bind p f) (Monad.bind q g)"
proof (rule word_simI)
  fix h x c h' and s :: "'w flat_store"
  assume start: "run (Monad.bind p f) h = SUCC x c h'" and wf: "wfR2 c" and lim: "charges c < n"
    and st: "materializes h s" and room: "room_for s c"
  obtain v l j r where A: "run p h = SUCC v l j" and B: "run (f v) j = SUCC x r h'"
    and c: "c = l+r" by (rule bind_succE[OF start])
  note parts = wf_parts[OF wf[unfolded c]]
  have sum: "charges c = charges l + charges r"
    by (simp only: c sum_credits_add[OF parts])
  have left: "room_for s l" unfolding room_for_def
    by (rule rows_fit_mono[OF room[unfolded room_for_def]]) (simp add: sum)
  obtain y i t where t: "run q s = SUCC y i t" "R v y" "materializes j t"
    "unat (high_water t) \<le> unat (high_water s) + charges l" "i \<le> step_rate * charges l + a"
    by (rule word_simD[OF p A parts(1) _ st left]) (use lim sum in arith)
  have right: "room_for t r" unfolding room_for_def
    by (rule rows_fit_mono[OF room[unfolded room_for_def]]) (use t(4) sum in arith)
  obtain z k s' where out: "run (g y) t = SUCC z k s'" "S x z" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water t) + charges r" "k \<le> step_rate * charges r + b"
    by (rule word_simD[OF f[OF t(2)] B parts(2) _ t(3) right]) (use lim sum in arith)
  have top: "unat (high_water s') \<le> unat (high_water s) + charges c" using out(4) t(4) sum by arith
  have bill: "i+k \<le> step_rate * charges c + (a+b)"
    using t(5) out(5) unfolding sum distrib_left by arith
  show "\<exists>y u s''. run (Monad.bind q g) s = SUCC y u s'' \<and> S x y \<and> materializes h' s'' \<and>
      unat (high_water s'') \<le> unat (high_water s) + charges c \<and> u \<le> step_rate * charges c + (a+b)"
    by (rule exI[where x=z], rule exI[where x="i+k"], rule exI[where x=s'])
       (simp add: run_bind t(1) out(1-3) top bill)
qed

lemma consume_succE:
  assumes "run (Monad.bind (Monad.consume k) (\<lambda>_. p)) h = SUCC x c h'"
  obtains c' where "run p h = SUCC x c' h'" "c = k + c'"
  using assms by (cases "run p h") (auto simp: run_bind Monad.consume_def)

text \<open>One charged instruction in front of p pays for b steps in front of q, together with
  the slack of q beyond e.\<close>

lemma word_sim_tick:
  fixes q :: "('w::len2,'v) ram_prog"
  assumes r: "word_sim n a R p q" and lim: "b + a \<le> step_rate + e"
  shows "word_sim (Suc n) e R (Monad.bind (Monad.consume (cost name 1)) (\<lambda>_. p)) (debit b q)"
proof (rule word_simI)
  fix h x c h' and s :: "'w flat_store"
  assume run: "run (Monad.bind (Monad.consume (cost name 1)) (\<lambda>_. p)) h = SUCC x c h'"
    and wf: "wfR2 c" and bound: "charges c < Suc n" and st: "materializes h s" and room: "room_for s c"
  obtain c' where p: "run p h = SUCC x c' h'" and c: "c = cost name 1 + c'"
    by (rule consume_succE[OF run])
  note parts = wf_parts[OF wf[unfolded c]]
  have sum: "charges c = 1 + charges c'"
    by (simp only: c sum_credits_add[OF parts] sum_credits_single)
  have inner: "room_for s c'" unfolding room_for_def
    by (rule rows_fit_mono[OF room[unfolded room_for_def]]) (simp add: sum)
  obtain y u s' where out: "run q s = SUCC y u s'" "R x y" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water s) + charges c'" "u \<le> step_rate * charges c' + a"
    by (rule word_simD[OF r p parts(2) _ st inner]) (use bound sum in arith)
  have bill: "b + u \<le> step_rate * charges c + e"
    using out(5) lim unfolding sum distrib_left mult_1_right by arith
  show "\<exists>y u s'. run (debit b q) s = SUCC y u s' \<and> R x y \<and> materializes h' s' \<and>
      unat (high_water s') \<le> unat (high_water s) + charges c \<and> u \<le> step_rate * charges c + e"
    using out bill sum by (simp add: run_debit)
qed

lemma word_sim_call:
  assumes r: "word_sim n a R p q" and lim: "b + a \<le> step_rate"
  shows "word_sim (Suc n) 0 R (ll_call p) (debit b q)"
  unfolding ll_call_def by (rule word_sim_tick[OF r]) (use lim in simp)

lemma word_sim_step:
  assumes r: "word_sim n a R p q"
  shows "word_sim n a R (Monad.bind (Monad.consume (cost name 1)) (\<lambda>_. p)) (debit 1 q)"
proof -
  have "word_sim (Suc n) a R (Monad.bind (Monad.consume (cost name 1)) (\<lambda>_. p)) (debit 1 q)"
    by (rule word_sim_tick[OF r]) (simp add: step_rate_def)
  then show ?thesis by (rule word_sim_mono) simp_all
qed

lemma word_sim_if:
  assumes p: "word_sim n a R p q" and f: "word_sim n b R f g"
  shows "word_sim n (a+b) R (llc_if v p f) (ram_if v q g)"
proof -
  have r: "word_sim n (a+b) R (if v \<noteq> 0 then p else f) (if v \<noteq> 0 then q else g)"
    by (cases "v \<noteq> 0") (simp_all add: word_sim_mono[OF p order_refl] word_sim_mono[OF f order_refl])
  have "word_sim n (a+b) R (Monad.bind (Monad.consume (cost ''if'' 1)) (\<lambda>_. if v \<noteq> 0 then p else f))
      (debit 1 (if v \<noteq> 0 then q else g))"
    by (rule word_sim_step[OF r])
  then show ?thesis by (simp only: llc_if_def ram_if_def debit_def to_bool_eq)
qed

lemma word_sim_exit: "word_sim n 0 R p q \<Longrightarrow> word_sim n 1 R p (debit 1 q)"
  by (rule word_sim_mono[OF word_sim_debit[where b=1] order_refl]) simp_all

lemma word_sim_invoke:
  "eval_rel i (word_sim n d R) p q \<Longrightarrow> word_sim n (i+d) R p (invoke q)"
  unfolding eval_rel_def invoke_def
  by (elim conjE, rule word_sim_mono[OF word_sim_debit order_refl], assumption, simp)

lemma word_sim_while:
  assumes b: "\<And>x y. R x y \<Longrightarrow> word_sim N a (=) (b x) (B y)"
    and f: "\<And>x y. R x y \<Longrightarrow> word_sim N d R (f x) (F y)"
    and budget: "1 + (a + ((d+0)+0)) \<le> step_rate"
    and xy: "R x y"
  shows "word_sim N 0 R (llc_while b f x) (ram_while B F y)"
proof -
  have step: "word_sim n 0 R (llc_while b f x) (ram_while B F y)" if "n \<le> N" "R x y" for n x y
    using that
  proof (induction n arbitrary: x y)
    case 0 show ?case by (simp add: word_sim_def)
  next
    case (Suc n)
    have n: "n \<le> N" using Suc.prems by simp
    have body: "word_sim n (a + ((d+0)+0)) R
        (Monad.bind (b x) (\<lambda>v. llc_if v (Monad.bind (f x) (llc_while b f)) (Monad.return x)))
        (Monad.bind (B y) (\<lambda>v. ram_if v (Monad.bind (F y) (ram_while B F)) (Monad.return y)))"
      apply (rule word_sim_bind[OF word_sim_mono[OF b[OF Suc.prems(2)] n order_refl]])
      apply hypsubst
      apply (rule word_sim_if)
       apply (rule word_sim_bind[OF word_sim_mono[OF f[OF Suc.prems(2)] n order_refl]])
       apply (erule Suc.IH[OF n])
      by (rule word_sim_return, rule Suc.prems(2))
    show ?case
      apply (subst llc_while_unfold)
      apply (subst ram_while_eq)
      apply (subst call_as_debit)
      apply (rule word_sim_tick[OF body])
      using budget by simp
  qed
  show ?thesis by (rule step[OF order_refl xy])
qed

lemma word_sim_rec:
  fixes F :: "('a \<Rightarrow> 'b llM) \<Rightarrow> 'a \<Rightarrow> 'b llM"
  assumes mono: "\<And>x. M.mono_body (\<lambda>r. F (\<lambda>a. ll_call (r a)) x)"
    and body: "\<And>k. k \<le> max_snat LENGTH('w::len2) \<Longrightarrow>
       rel_fun (rel_fun R (eval_rel 1 (word_sim k 0 S)))
         (eval_rel i (rel_fun R (eval_rel j (word_sim k a S)))) F G"
    and budget: "1 + rec_extra i j a \<le> step_rate"
    and limit: "n \<le> max_snat LENGTH('w)"
    and xy: "R x y"
  shows "word_sim n (rec_extra i j a) S (REC' F x) (descend n G y :: ('w,_) ram_prog)"
  using limit xy
proof (induction n arbitrary: x y)
  case 0 show ?case by (simp add: word_sim_def)
next
  case (Suc n)
  have pred: "n \<le> max_snat LENGTH('w)" using Suc.prems by simp
  have cb: "rel_fun R (eval_rel 1 (word_sim (Suc n) 0 S))
     (\<lambda>a. ll_call (REC' F a)) (\<lambda>a. atom_cost (debit 1 (descend n G a :: ('w,_) ram_prog)))"
    by (intro rel_funI atom_rule word_sim_call[OF Suc.IH[OF pred] budget])
  show ?case
    apply (subst REC'_unfold[OF reflexive mono])
    apply (subst descend.simps)
    apply (simp only: suspend_ram_eq)
    apply (rule word_sim_debit, rule word_sim_invoke)
    apply (rule apply_rule[where x=x and R=R])
     apply (rule rel_funD[OF body[OF Suc.prems(1)]])
     apply (rule cb)
    by (rule atom_rule, rule Suc.prems(2))
qed

subsection \<open>Rules for the translation\<close>

text \<open>Each rule relates one LLVM constant to its metered counterpart. Lambda abstraction and
  application are \<open>lambda_rule\<close> and \<open>apply_rule\<close>.\<close>

lemma return_sim:
  "eval_rel 1 (rel_fun R (eval_rel 1 (word_sim n 1 R))) Monad.return (atom_cost return_cost)"
  unfolding return_cost_def by (intro atom_rule rel_funI word_sim_exit word_sim_return)

lemma bind_sim:
  "eval_rel 1 (rel_fun (word_sim n a R) (eval_rel 1
     (rel_fun (rel_fun R (eval_rel i (word_sim n b S)))
       (eval_rel 1 (word_sim n (1+(a+(1+(i+b)))) S)))))
     Monad.bind (atom_cost bind_cost)"
  unfolding bind_cost_def
  apply (intro atom_rule rel_funI)
  apply (rule word_sim_debit, rule word_sim_bind, assumption)
  by (rule word_sim_debit, rule word_sim_invoke, erule (1) rel_funD)

lemma call_sim:
  "eval_rel 1 (rel_fun (word_sim n a R) (eval_rel 1 (word_sim n a R))) ll_call (atom_cost call_cost)"
  unfolding call_cost_def ll_call_def call_as_debit
  by (intro atom_rule rel_funI word_sim_step)

lemma branch_sim:
  "eval_rel 1 (rel_fun (=) (eval_rel 1 (rel_fun (word_sim n a R)
    (eval_rel 1 (rel_fun (word_sim n b R) (eval_rel 1 (word_sim n (a+b) R)))))))
    llc_if (atom_cost branch_cost)"
  unfolding branch_cost_def
  by (intro atom_rule rel_funI; hypsubst, rule word_sim_if, assumption+)

lemma test_sim:
  "rel_fun R (eval_rel i (word_sim n a S)) b B \<Longrightarrow> R x y \<Longrightarrow>
     word_sim n (1 + (i+a)) S (b x) (test_cost B y)"
  unfolding test_cost_def by (rule word_sim_debit, rule word_sim_invoke, erule (1) rel_funD)

lemma while_sim:
  assumes budget: "1 + ((1+(i+a)) + (((1+(j+d))+0)+0)) \<le> step_rate"
  shows "eval_rel 1 (rel_fun (rel_fun R (eval_rel i (word_sim n a (=))))
    (eval_rel 1 (rel_fun (rel_fun R (eval_rel j (word_sim n d R)))
      (eval_rel 1 (rel_fun R (eval_rel 1 (word_sim n 1 R)))))))
    llc_while (atom_cost while_cost)"
  unfolding while_cost_def
  apply (intro atom_rule rel_funI)
  apply (rule word_sim_exit, rule word_sim_while[OF _ _ budget])
   apply (rule test_sim, assumption+)
  by (rule test_sim, assumption+)

lemma rec_sim:
  fixes F :: "('a \<Rightarrow> 'b llM) \<Rightarrow> 'a \<Rightarrow> 'b llM"
  assumes mono: "\<And>x. M.mono_body (\<lambda>r. F (\<lambda>a. ll_call (r a)) x)"
    and body: "\<And>k. k \<le> max_snat LENGTH('w::len2) \<Longrightarrow> eval_rel l (rel_fun (rel_fun R (eval_rel 1 (word_sim k 0 S)))
       (eval_rel i (rel_fun R (eval_rel j (word_sim k a S))))) F G"
    and budget: "1 + rec_extra i j a \<le> step_rate"
    and limit: "n \<le> max_snat LENGTH('w)"
  shows "eval_rel (1+l+1) (rel_fun R (eval_rel 1 (word_sim n (rec_extra i j a) S)))
    (REC' F) (close_rec G :: ('w,_,_) callback measured)"
proof -
  have cost: "fst G \<le> l" using body[OF order_refl] unfolding eval_rel_def by blast
  have R: "rel_fun (rel_fun R (eval_rel 1 (word_sim k 0 S)))
       (eval_rel i (rel_fun R (eval_rel j (word_sim k a S)))) F (snd G)"
    if "k \<le> max_snat LENGTH('w)" for k
    using body[OF that] unfolding eval_rel_def by blast
  have step: "rel_fun R (eval_rel 1 (word_sim n (rec_extra i j a) S))
       (REC' F) (rec_cost (snd G) :: ('w,_,_) callback)"
    unfolding rec_cost_def suspend_ram_eq
    by (intro rel_funI atom_rule,
        rule word_sim_mono[OF word_sim_rec[OF mono R budget order_refl] limit order_refl])
  show ?thesis using step cost by (simp add: close_rec_def charge_eval_def atom_cost_def eval_rel_def)
qed

lemma pair_sim:
  "eval_rel 1 (rel_fun A (eval_rel 1 (rel_fun B (eval_rel 1 (rel_prod A B)))))
     Pair (atom_cost (\<lambda>a. atom_cost (\<lambda>b. atom_cost (a,b))))"
  by (auto simp: rel_fun_def eval_rel_def atom_cost_def)

lemma split_sim:
  "eval_rel 1 (rel_fun (rel_fun A (eval_rel i (rel_fun B (eval_rel j R))))
     (eval_rel 1 (rel_fun (rel_prod A B) (eval_rel (1+i+1+j) R)))) case_prod (atom_cost split_cost)"
  unfolding split_cost_def
proof (intro atom_rule rel_funI)
  fix f g p q
  assume f: "rel_fun A (eval_rel i (rel_fun B (eval_rel j R))) f g" and pq: "rel_prod A B p q"
  obtain a b where p: "p = (a,b)" by (cases p)
  obtain c d where q: "q = (c,d)" by (cases q)
  have ac: "A a c" and bd: "B b d" using pq by (simp_all add: p q)
  show "eval_rel (1+i+1+j) R (case_prod f p) (case q of (a,b) \<Rightarrow> apply_cost (g a) (atom_cost b))"
    unfolding p q prod.case by (rule apply_rule[OF rel_funD[OF f ac] atom_rule[where R=B, OF bd]])
qed

lemma binary_sim:
  assumes "op_sim p (ram_binary f :: _ \<Rightarrow> _ \<Rightarrow> ('w::len2,_) ram_prog)"
  shows "eval_rel 1 (rel_fun (=) (eval_rel 1 (rel_fun (=) (eval_rel 1 (word_sim n 0 (=))))))
    p (lift2_cost (ram_binary f :: _ \<Rightarrow> _ \<Rightarrow> ('w,_) ram_prog))"
  unfolding lift2_cost_def lift1_cost_def
  by (intro atom_rule rel_funI, hypsubst, rule word_sim_compose[OF _ meter_refl])
     (rule rel_funD[OF rel_funD[OF assms]]; rule refl)

lemma read_sim:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'v::ram_fields \<Rightarrow> bool)"
    and f: "field_count TYPE('v) \<le> bank_count"
  shows "eval_rel 1 (rel_fun handle_rel (eval_rel 1 (rel_fun (=) (eval_rel 1 (word_sim n 0 R)))))
     (array_nth :: 'a ptr \<Rightarrow> 'w word \<Rightarrow> _) (lift2_cost measured_read)"
  unfolding lift2_cost_def lift1_cost_def
  by (intro atom_rule rel_funI, hypsubst,
      rule word_sim_compose[OF ram_nth_direct[OF codec] read_meter[OF f]])

lemma write_sim:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'v::ram_fields \<Rightarrow> bool)"
    and f: "field_count TYPE('v) \<le> bank_count" and sz: "fixed_size TYPE('v)"
  shows "eval_rel 1 (rel_fun handle_rel (eval_rel 1 (rel_fun (=) (eval_rel 1
     (rel_fun R (eval_rel 1 (word_sim n 0 handle_rel)))))))
     (array_upd :: 'a ptr \<Rightarrow> 'w word \<Rightarrow> _) (lift3_cost measured_write)"
  unfolding lift3_cost_def lift2_cost_def lift1_cost_def
  by (intro atom_rule rel_funI, hypsubst,
      rule word_sim_compose[OF ram_upd_direct[OF codec f] write_meter[OF f sz]])

lemma new_sim:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'v::ram_fields \<Rightarrow> bool)"
    and f: "field_count TYPE('v) \<le> bank_count"
  shows "eval_rel 1 (rel_fun (=) (eval_rel 1 (word_sim n 0 handle_rel)))
     (narray_new TYPE('a) :: 'w word \<Rightarrow> _) (lift1_cost (measured_new TYPE('v)))"
  unfolding lift1_cost_def
  by (intro atom_rule rel_funI, hypsubst,
      rule word_sim_compose[OF ram_new_direct[OF codec f] new_meter[OF f]])

lemma newo_sim:
  assumes codec: "word_codec TYPE('w::len2) (R::'a::llvm_rep \<Rightarrow> 'v::ram_fields \<Rightarrow> bool)"
    and f: "field_count TYPE('v) \<le> bank_count"
  shows "eval_rel 1 (rel_fun (=) (eval_rel 1 (word_sim n 0 handle_rel)))
     (narrayo_new TYPE('a) :: 'w word \<Rightarrow> _) (lift1_cost (measured_new TYPE('v)))"
  unfolding narrayo_new_def by (rule new_sim[OF codec f])

lemma release_sim:
  "eval_rel 1 (rel_fun handle_rel (eval_rel 1 (word_sim n 0 (=))))
    (narray_free :: 'a::llvm_rep ptr \<Rightarrow> _) (lift1_cost (ram_release :: 'w::len2 handle_words \<Rightarrow> _))"
  unfolding lift1_cost_def
  by (intro atom_rule rel_funI, rule word_sim_compose[OF ram_free_direct meter_refl], assumption)

ML_val \<open>if null (Thm_Deps.all_oracles @{thms return_sim bind_sim call_sim branch_sim
    while_sim rec_sim pair_sim split_sim binary_sim read_sim write_sim new_sim newo_sim
    release_sim})
  then () else error "Oracle in the simulation rules"\<close>

end
