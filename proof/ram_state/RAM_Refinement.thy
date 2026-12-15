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

end
