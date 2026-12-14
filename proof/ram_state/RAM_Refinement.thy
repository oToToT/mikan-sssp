section \<open>Transfer from the timed LLVM semantics to word-addressed memory\<close>
theory RAM_Refinement
  imports Single_Memory
begin

type_synonym ('w,'v) ram_prog = "('v,unit,nat,'w flat_store,unit) M"

abbreviation charges :: "cost \<Rightarrow> nat" where
  "charges c \<equiv> Sum_any (the_acost c)"

definition room_for :: "'w::len2 flat_store \<Rightarrow> cost \<Rightarrow> bool" where
  "room_for s c \<longleftrightarrow> rows_fit TYPE('w) (unat (high_water s) + charges c)"

definition ram_rel ::
  "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a llM \<Rightarrow> ('w::len2,'b) ram_prog \<Rightarrow> bool" where
  "ram_rel R p q \<longleftrightarrow> (\<forall>h x c h' s.
    run p h = SUCC x c h' \<longrightarrow> wfR2 c \<longrightarrow> materializes h s \<longrightarrow> room_for s c \<longrightarrow>
    (\<exists>y s'. run q s = SUCC y (charges c) s' \<and>
       R x y \<and> materializes h' s' \<and> unat (high_water s') \<le> unat (high_water s) + charges c))"

lemma ram_relI:
  assumes sim: "\<And>h x c h' s. run p h = SUCC x c h' \<Longrightarrow> wfR2 c \<Longrightarrow> materializes h s \<Longrightarrow> room_for s c \<Longrightarrow>
         \<exists>y s'. run q s = SUCC y (charges c) s' \<and>
           R x y \<and> materializes h' s' \<and> unat (high_water s') \<le> unat (high_water s) + charges c"
  shows "ram_rel R p q"
  using assms unfolding ram_rel_def by blast

lemma ram_run:
  assumes "ram_rel R p q" "run p h = SUCC x c h'" "wfR2 c" "materializes h s" "room_for s c"
  obtains y s' where "run q s = SUCC y (charges c) s'" "R x y" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water s) + charges c"
  using assms unfolding ram_rel_def by blast

lemma charges_zero [simp]: "charges 0 = 0"
  by (simp add: zero_acost_def)

lemma wf_parts:
  assumes ab: "wfR2 (a+b::cost)"
  shows "wfR2 a" "wfR2 b"
  by (rule spent_sum_le(1)[OF _ ab], cases a, cases b,
       auto simp: less_eq_acost_def plus_acost_alt)+

lemma bind_succE:
  assumes "run (Monad.bind p f) h = SUCC x c h'"
  obtains u a g b where "run p h = SUCC u a g" "run (f u) g = SUCC x b h'" "c = a+b"
proof (cases "run p h")
  case (SUCC u a g)
  show thesis using assms SUCC that
    by (cases "run (f u) g") (auto simp: run_bind)
qed (use assms in \<open>auto simp: run_bind\<close>)

lemma ram_return:
  "rel_fun R (ram_rel R) Monad.return Monad.return"
  unfolding ram_rel_def rel_fun_def by (auto simp: run_simps)

lemma ram_bind_direct:
  fixes q :: "('w::len2,'b) ram_prog" and g :: "'b \<Rightarrow> ('w,'d) ram_prog"
  assumes p: "ram_rel R p q" and f: "rel_fun R (ram_rel S) f g"
  shows "ram_rel S (Monad.bind p f) (Monad.bind q g)"
proof (rule ram_relI)
  fix h x c h' and s :: "'w flat_store"
  assume start: "run (Monad.bind p f) h = SUCC x c h'"
    and wf: "wfR2 c" and s: "materializes h s" and room: "room_for s c"
  obtain u a j b where A: "run p h = SUCC u a j" and B: "run (f u) j = SUCC x b h'"
    and c: "c=a+b" by (rule bind_succE[OF start])
  note parts = wf_parts[OF wf[unfolded c]]
  have sum: "charges c = charges a + charges b"
    by (simp only: c sum_credits_add[OF parts])
  have left: "room_for s a" unfolding room_for_def
    by (rule rows_fit_mono[OF room[unfolded room_for_def]]) (simp add: sum)
  obtain v t where t: "run q s = SUCC v (charges a) t" "R u v" "materializes j t"
    "unat (high_water t) \<le> unat (high_water s) + charges a"
    by (rule ram_run[OF p A parts(1) s left])
  have right: "room_for t b" unfolding room_for_def
    by (rule rows_fit_mono[OF room[unfolded room_for_def]]) (use t(4) sum in arith)
  obtain y s' where out: "run (g v) t = SUCC y (charges b) s'" "S x y" "materializes h' s'"
    "unat (high_water s') \<le> unat (high_water t) + charges b"
    by (rule ram_run[OF rel_funD[OF f t(2)] B parts(2) t(3) right])
  have top: "unat (high_water s') \<le> unat (high_water s) + charges c" using out(4) t(4) sum by arith
  show "\<exists>y s'. run (Monad.bind q g) s = SUCC y (charges c) s' \<and> S x y \<and> materializes h' s' \<and>
           unat (high_water s') \<le> unat (high_water s) + charges c"
    by (rule exI[where x=y], rule exI[where x=s']) (simp add: run_bind t out top sum[symmetric])
qed

lemma ram_bind:
  "rel_fun (ram_rel R) (rel_fun (rel_fun R (ram_rel S)) (ram_rel S)) Monad.bind Monad.bind"
  by (rule rel_funI, rule rel_funI, rule ram_bind_direct; assumption)

definition ram_call :: "('w::len2,'a) ram_prog \<Rightarrow> ('w,'a) ram_prog" where
  "ram_call p = Monad.bind (Monad.consume 1) (\<lambda>_. p)"

definition ram_if :: "1 word \<Rightarrow> ('w::len2,'a) ram_prog \<Rightarrow> ('w,'a) ram_prog \<Rightarrow> ('w,'a) ram_prog" where
  "ram_if b p q = Monad.bind (Monad.consume 1) (\<lambda>_. if b \<noteq> 0 then p else q)"

definition ram_rec ::
  "(('a \<Rightarrow> ('w::len2,'b) ram_prog) \<Rightarrow> 'a \<Rightarrow> ('w,'b) ram_prog) \<Rightarrow> 'a \<Rightarrow> ('w,'b) ram_prog" where
  "ram_rec F = REC (\<lambda>rec. F (\<lambda>x. ram_call (rec x)))"

definition ram_while ::
  "('a \<Rightarrow> ('w::len2,1 word) ram_prog) \<Rightarrow> ('a \<Rightarrow> ('w,'a) ram_prog) \<Rightarrow> 'a \<Rightarrow> ('w,'a) ram_prog" where
  "ram_while b f x = ram_call (ram_rec (\<lambda>loop u.
    Monad.bind (b u) (\<lambda>v. ram_if v (Monad.bind (f u) loop) (Monad.return u))) x)"

lemma ram_call_mono [partial_function_mono]:
  "M_mono f \<Longrightarrow> M_mono (\<lambda>x. ram_call (f x))"
  unfolding ram_call_def by pf_mono_prover

lemma ram_if_mono [partial_function_mono]:
  "M_mono f \<Longrightarrow> M_mono g \<Longrightarrow> M_mono (\<lambda>x. ram_if b (f x) (g x))"
  unfolding ram_if_def by pf_mono_prover

lemma ram_tick:
  "ram_rel (=) (ll_consume (cost name n)) (Monad.consume n)"
  by (auto simp: ram_rel_def Monad.consume_def sum_credits_single)

lemma ram_call_transfer:
  "rel_fun (ram_rel R) (ram_rel R) ll_call ram_call"
  by (rule rel_funI, unfold ll_call_def ram_call_def, rule ram_bind_direct[OF ram_tick])
     (simp add: rel_fun_def)

lemma ram_if_transfer:
  "rel_fun (=) (rel_fun (ram_rel R) (rel_fun (ram_rel R) (ram_rel R))) llc_if ram_if"
  by (intro rel_funI, unfold llc_if_def ram_if_def, rule ram_bind_direct[OF ram_tick])
     (auto simp: rel_fun_def)

lemma ram_rec_plain:
  fixes F :: "('a \<Rightarrow> 'b llM) \<Rightarrow> 'a \<Rightarrow> 'b llM" and G :: "('c \<Rightarrow> ('w::len2,'d) ram_prog) \<Rightarrow> 'c \<Rightarrow> ('w,'d) ram_prog"
  assumes f: "\<And>x. M.mono_body (\<lambda>p. F p x)"
    and g: "\<And>y. M.mono_body (\<lambda>q. G q y)"
    and step: "rel_fun (rel_fun R (ram_rel S)) (rel_fun R (ram_rel S)) F G"
  shows "rel_fun R (ram_rel S) (REC F) (REC G)"
proof -
  let ?P = "\<lambda>x h (r::('b,unit,cost,llvm_memory,err) mres). \<forall>y. R x y \<longrightarrow> (\<forall>u c h' s.
    r = SUCC u c h' \<longrightarrow> wfR2 c \<longrightarrow> materializes h s \<longrightarrow> room_for s c \<longrightarrow>
    (\<exists>v s'. run (REC G y) s = SUCC v (charges c) s' \<and> S u v \<and>
      materializes h' s' \<and> unat (high_water s') \<le> unat (high_water s) + charges c))"
  have all: "?P x h (run (REC F x) h)" for x h
  proof (rule REC_partial_rule[OF reflexive f, where PQ="?P"])
    show "?P a t NTERM" for a t by simp
    fix k :: "'a \<Rightarrow> 'b llM" and a :: 'a and t
    assume ih: "\<And>x h. ?P x h (run (k x) h)"
    have rel: "rel_fun R (ram_rel S) k (REC G)" using ih unfolding rel_fun_def ram_rel_def by blast
    have step': "rel_fun R (ram_rel S) (F k) (REC G)"
      by (subst REC_unfold[OF reflexive g], rule rel_funD[OF step], rule rel)
    then show "?P a t (run (F k a) t)" unfolding rel_fun_def ram_rel_def by blast
  qed
  show ?thesis using all unfolding rel_fun_def ram_rel_def by blast
qed

lemma ram_rec_transfer:
  assumes f: "\<And>x. M.mono_body (\<lambda>p. F (\<lambda>a. ll_call (p a)) x)"
    and g: "\<And>y. M.mono_body (\<lambda>q. G (\<lambda>b. ram_call (q b)) y)"
    and step: "rel_fun (rel_fun R (ram_rel S)) (rel_fun R (ram_rel S)) F G"
  shows "rel_fun R (ram_rel S) (REC' F) (ram_rec G)"
  unfolding REC'_def ram_rec_def
  apply (rule ram_rec_plain[OF f g])
  apply (rule rel_funI, rule rel_funD[OF step])
  by (rule rel_funI, rule rel_funD[OF ram_call_transfer], erule (1) rel_funD)

lemma ram_while_transfer:
  "rel_fun (rel_fun R (ram_rel (=))) (rel_fun (rel_fun R (ram_rel R))
      (rel_fun R (ram_rel R))) llc_while ram_while"
  apply (rule rel_funI, rule rel_funI, rule rel_funI)
  unfolding llc_while_def ram_while_def
  apply (rule rel_funD[OF ram_call_transfer])
  apply (rule rel_funD[OF ram_rec_transfer[where R=R]])
  subgoal by pf_mono_prover
  subgoal by pf_mono_prover
  apply (rule rel_funI, rule rel_funI)
  apply (rule ram_bind_direct[where R="(=)"])
  subgoal by (erule (1) rel_funD)
  apply (rule rel_funI)
  apply (rule rel_funD[OF rel_funD[OF rel_funD[OF ram_if_transfer]]])
  subgoal by assumption
  subgoal by (rule ram_bind_direct[where R=R], erule (1) rel_funD, assumption)
  subgoal by (rule rel_funD[OF ram_return], assumption)
  by assumption

lemma ram_while_mono [partial_function_mono]:
  assumes "\<And>x. M_mono (\<lambda>f. b f x)" "\<And>x. M_mono (\<lambda>f. c f x)"
  shows "M_mono (\<lambda>D. ram_while (b D) (c D) s)"
  using assms unfolding ram_while_def ram_rec_def by pf_mono_prover

end
