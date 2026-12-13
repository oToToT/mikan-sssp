section \<open>From counted programs to NREST\<close>
theory Sim
  imports "Mikan_RAM.Tick" "Mikan_Shared.NREST_Loops"
begin

text \<open>The relation \<open>simr R K p q\<close> bounds the NREST cost of \<open>q\<close> by
  the number of steps in \<open>p\<close> times the instruction costs \<open>K\<close>.
  The result must be related to the value of \<open>p\<close> by \<open>R\<close>.\<close>

lemma costmult_add_left: "((a::nat) + b) *m (c :: ('x, nat) acost) = a *m c + b *m c"
  by (cases c) (simp add: costmult_def plus_acost_alt ring_distribs)

lemma costmult_mono_left: "(a::nat) \<le> b \<Longrightarrow> a *m (c :: ('x, nat) acost) \<le> b *m c"
  by (cases c) (simp add: costmult_def less_eq_acost_def mult_right_mono)

lemma costmult_mono_right: "(c :: ('x, nat) acost) \<le> d \<Longrightarrow> a *m c \<le> a *m d"
  by (cases c; cases d) (simp add: costmult_def less_eq_acost_def mult_left_mono)

lemma costmult_zero_left [simp]: "(0::nat) *m (c :: ('x, nat) acost) = 0"
  by (cases c) (simp add: costmult_def zero_acost_def)

lemma spec_weaken:
  assumes "q \<le> SPECT (emb P (lift_acost C))" "C \<le> D"
  shows "q \<le> SPECT (emb P (lift_acost D))"
  using assms(1) by (rule order_trans) (auto simp: le_fun_def emb'_def intro: lift_acost_mono[OF assms(2)])

definition simr :: "('b \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> (char list, nat) acost \<Rightarrow> 'a tick \<Rightarrow> ('b, ecost) nrest \<Rightarrow> bool" where
  "simr R K p q \<longleftrightarrow> q \<le> SPECT (emb (\<lambda>r. R r (tval p)) (lift_acost (ttime p *m K)))"

lemma simrI:
  assumes "q \<le> SPECT (emb (\<lambda>r. R r (tval p)) (lift_acost C))" "C \<le> ttime p *m K"
  shows "simr R K p q"
  unfolding simr_def by (rule spec_weaken[OF assms])

lemma simr_mono: "simr R K p q \<Longrightarrow> K \<le> K' \<Longrightarrow> simr R K' p q"
  unfolding simr_def by (erule spec_weaken) (rule costmult_mono_right)

lemma simr_rel: "simr R K p q \<Longrightarrow> (\<And>r. R r (tval p) \<Longrightarrow> R' r (tval p)) \<Longrightarrow> simr R' K p q"
  unfolding simr_def by (erule order_trans) (auto simp: le_fun_def emb'_def)

lemma simr_bind:
  assumes m: "simr R K p q" and f: "\<And>y. R y (tval p) \<Longrightarrow> simr S K (f (tval p)) (g y)"
  shows "simr S K (tbind p f) (bindT q g)"
proof -
  have m': "q \<le> SPECT (emb' (\<lambda>r. R r (tval p)) (\<lambda>_. lift_acost (ttime p *m K)))" using m by (simp add: simr_def)
  have "bindT q g \<le> SPECT (emb (\<lambda>r. S r (tval (f (tval p))))
      (lift_acost (ttime p *m K) + lift_acost (ttime (f (tval p)) *m K)))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF m'])
    subgoal for y
      apply (rule gwp_use_spec[OF f[of y, unfolded simr_def]])
      by (auto simp: emb'_def)
    done
  then show ?thesis
    unfolding simr_def by (simp add: costmult_add_left lift_acost_propagate)
qed

lemma simr_step:
  assumes "q \<le> SPECT (emb (\<lambda>r. R r x) (lift_acost C))" "C \<le> n *m K"
  shows "simr R K (step n x) q"
  by (rule simrI) (use assms in simp_all)

lemma simr_ret: "R y x \<Longrightarrow> simr R K (tret x) (RETURNT y)"
  unfolding simr_def RETURNT_alt by (auto simp: le_fun_def emb'_def lift_acost_zero)

text \<open>Sepref needs these registered to bind constant arguments, and a rule for the constant 0.\<close>

sepref_register mop_array_upd mop_array_nth

lemma hn_sint_0'[sepref_fr_rules]:
  "hn_refine \<box> (return 0::_ llM) \<box> (sint_assn' TYPE('a::len)) (RETURNTecost$PR_CONST (sint_const TYPE('a) 0))"
  unfolding APP_def
  apply sepref_to_hoare unfolding sint_rel_def sint.rel_def in_br_conv by vcg

text \<open>The frame rule frees arrays with a bare \<open>narray_free\<close>; inline it so code generation accepts it.\<close>

declare narray_free_def [llvm_inline]

subsection \<open>Folds and while loops\<close>

lemma sum_list_const_acost: "sum_list (map (\<lambda>_. c) xs) = length xs *m (c :: ('x, nat) acost)"
  by (induction xs) (simp_all add: costmult_add_left[of 1, simplified] add.commute)

lemma costmult_assoc: "(a::nat) *m (b *m (c :: ('x, nat) acost)) = (a * b) *m c"
  by (cases c) (simp add: costmult_def mult.assoc)

lemma linear_cost:
  assumes "(X :: ('x, nat) acost) \<le> a *m K" "E \<le> b *m K"
  shows "n *m X + E \<le> (a * n + b) *m K"
proof -
  have "n *m X \<le> (a * n) *m K" using costmult_mono_right[OF assms(1), of n] by (simp add: costmult_assoc mult.commute)
  then show ?thesis using assms(2) unfolding costmult_add_left
    by (cases X; cases E; cases K) (auto simp: less_eq_acost_def plus_acost_alt costmult_def intro: add_mono)
qed

lemma acost_add_mono_nat: "(A :: ('x, nat) acost) \<le> B \<Longrightarrow> C \<le> D \<Longrightarrow> A + C \<le> B + D"
  by (cases A; cases B; cases C; cases D) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma acost_le_trans_nat [trans]: "(A :: ('x, nat) acost) \<le> B \<Longrightarrow> B \<le> C \<Longrightarrow> A \<le> C"
  by (cases A; cases B; cases C) (auto simp: less_eq_acost_def intro: order_trans)

lemma acost_eq_le_trans [trans]: "(A :: ('x, nat) acost) = B \<Longrightarrow> B \<le> C \<Longrightarrow> A \<le> C"
  and acost_le_eq_trans [trans]: "(A :: ('x, nat) acost) \<le> B \<Longrightarrow> B = C \<Longrightarrow> A \<le> C"
  by simp_all

subsection \<open>Folds\<close>

text \<open>A fold over a list that the body reads by index: \<open>g i\<close> computes \<open>f (xs ! i)\<close> on a state
  related by \<open>R\<close>; \<open>P\<close> is an invariant of the machine state.\<close>

lemma tfoldl_simr:
  assumes len: "length xs < max_snat LENGTH('l::len2)"
    and init: "R t0 s0" "P 0 t0" and wf: "wfR2 B"
    and body: "\<And>i t. i < length xs \<Longrightarrow> R t (fold f (take i xs) s0) \<Longrightarrow> P i t \<Longrightarrow>
       g i t \<le> SPECT (emb (\<lambda>t'. R t' (f (xs ! i) (fold f (take i xs) s0)) \<and> P (Suc i) t') (lift_acost B))"
    and cost: "B + for_it_cost \<le> c *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (\<lambda>t s. R t s \<and> P (length xs) t) K (tfoldl c f xs s0) (wfor TYPE('l) 0 (length xs) g t0)"
proof (rule simrI)
  define I where "I = (\<lambda>i t. R t (fold f (take i xs) s0) \<and> P i t)"
  have L: "wfor TYPE('l) 0 (length xs) g t0
      \<le> SPECT (emb (I (length xs)) (lift_acost (sum_list (map (\<lambda>i. B + for_it_cost) [0..<length xs]) + for_exit_cost)))"
  proof (rule wfor_rule)
    show "0 \<le> length xs" "length xs < max_snat LENGTH('l)" using len by simp_all
    show "I 0 t0" using init by (simp add: I_def)
    show "wfR2 B" by (rule wf)
  next
    fix i t assume i: "0 \<le> i" "i < length xs" and inv: "I i t"
    show "g i t \<le> SPECT (emb (I (Suc i)) (lift_acost B))"
      using body[OF i(2)] inv i(2) by (simp add: I_def take_Suc_conv_app_nth)
  qed
  show "wfor TYPE('l) 0 (length xs) g t0 \<le> SPECT (emb (\<lambda>t. R t (tval (tfoldl c f xs s0)) \<and> P (length xs) t)
      (lift_acost (sum_list (map (\<lambda>i. B + for_it_cost) [0..<length xs]) + for_exit_cost)))"
    using L by (rule order_trans) (auto simp: I_def le_fun_def emb'_def tfoldl_parts)
  show "sum_list (map (\<lambda>i. B + for_it_cost) [0..<length xs]) + for_exit_cost \<le> ttime (tfoldl c f xs s0) *m K"
    using linear_cost[OF cost, of "length xs"] unfolding sum_list_const_acost tfoldl_parts by (simp add: mult.commute)
qed

subsection \<open>While loops\<close>

context
  fixes c :: nat and b :: "'a \<Rightarrow> bool" and f :: "'a \<Rightarrow> 'a tick"
begin

private definition "gw = (\<lambda>p. (tval (f (fst p)), fst (snd p) + c + ttime (f (fst p)), max (snd (snd p)) (tmag (f (fst p)))))"
private definition "shift t m = (\<lambda>(s', t', m'). (s', t + t', max m m'))"

private lemma run_shift:
  "map_option (shift t m) (while_option (\<lambda>p. b (fst p)) gw (s, 0, 0)) = while_option (\<lambda>p. b (fst p)) gw (s, t, m)"
proof -
  have "map_option (shift t m) (while_option (\<lambda>p. b (fst p)) gw (s, 0, 0))
      = while_option (\<lambda>p. b (fst p)) gw (shift t m (s, 0, 0))"
    by (rule while_option_commute_invariant[where P = "\<lambda>_. True"])
       (auto simp: gw_def shift_def split: prod.splits)
  then show ?thesis by (simp add: shift_def)
qed

lemma twhile_unfold:
  assumes run: "while_option b (\<lambda>s. tval (f s)) s \<noteq> None"
  shows "b s \<Longrightarrow> tval (twhile c b f s) = tval (twhile c b f (tval (f s)))"
    "b s \<Longrightarrow> ttime (twhile c b f s) = c + ttime (f s) + ttime (twhile c b f (tval (f s)))"
    "\<not> b s \<Longrightarrow> tval (twhile c b f s) = s" "\<not> b s \<Longrightarrow> ttime (twhile c b f s) = c"
proof -
  have proj: "map_option fst (while_option (\<lambda>p. b (fst p)) gw (s0, 0, 0)) = while_option b (\<lambda>s. tval (f s)) s0" for s0
  proof -
    have "map_option fst (while_option (\<lambda>p. b (fst p)) gw (s0, 0::nat, 0::nat))
        = while_option b (\<lambda>s. tval (f s)) (fst (s0, 0::nat, 0::nat))"
      by (rule while_option_commute_invariant[where P = "\<lambda>_. True"]) (simp_all add: gw_def)
    then show ?thesis by simp
  qed
  obtain p where p: "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0) = Some p"
    using run proj[of s] by (cases "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0)") auto
  have tw: "twhile c b f s0 = (case while_option (\<lambda>p. b (fst p)) gw (s0, 0, 0) of
      Some p \<Rightarrow> Tick (fst p) (fst (snd p) + c) (snd (snd p)) | None \<Rightarrow> Tick s0 0 0)" for s0
    by (simp add: twhile_def gw_def)
  {
    assume bs: "b s"
    have "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0) = while_option (\<lambda>p. b (fst p)) gw (gw (s, 0, 0))"
      using bs by (subst while_option_unfold) simp
    also have "gw (s, 0, 0) = (tval (f s), c + ttime (f s), tmag (f s))" by (simp add: gw_def)
    also have "while_option (\<lambda>p. b (fst p)) gw (tval (f s), c + ttime (f s), tmag (f s))
        = map_option (shift (c + ttime (f s)) (tmag (f s))) (while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0))"
      by (rule run_shift[symmetric])
    finally have u: "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0)
        = map_option (shift (c + ttime (f s)) (tmag (f s))) (while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0))" .
    have "while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0) \<noteq> None"
    proof
      assume "while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0) = None"
      then show False using u p by simp
    qed
    then obtain q where q: "while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0) = Some q" by blast
    show "tval (twhile c b f s) = tval (twhile c b f (tval (f s)))"
      "ttime (twhile c b f s) = c + ttime (f s) + ttime (twhile c b f (tval (f s)))"
      using u q by (simp_all add: tw shift_def split: prod.splits)
  }
  {
    assume nb: "\<not> b s"
    have "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0) = Some (s, 0, 0)" using nb by (subst while_option_unfold) simp
    then show "tval (twhile c b f s) = s" "ttime (twhile c b f s) = c" by (simp_all add: tw)
  }
qed

lemma twhile_run_next: "while_option b (\<lambda>s. tval (f s)) s \<noteq> None \<Longrightarrow> b s \<Longrightarrow> while_option b (\<lambda>s. tval (f s)) (tval (f s)) \<noteq> None"
  by (subst (asm) while_option_unfold) simp

end

text \<open>A while loop: the machine state \<open>t\<close> stands for \<open>\<alpha> t\<close>; \<open>W\<close> is an invariant of the machine
  state. The counted loop must terminate from \<open>\<alpha> t0\<close>.\<close>

lemma twhile_simr:
  fixes \<alpha> :: "'t \<Rightarrow> 'a"
  assumes run: "while_option b (\<lambda>s. tval (f s)) (\<alpha> t0) \<noteq> None" and W0: "W t0" and wfK: "wfR2 K"
    and cond: "\<And>t. W t \<Longrightarrow> cq t \<le> SPECT [b (\<alpha> t) \<mapsto> lift_acost Cc]"
    and body: "\<And>t. W t \<Longrightarrow> b (\<alpha> t) \<Longrightarrow> simr (\<lambda>t' s'. s' = \<alpha> t' \<and> W t') K (f (\<alpha> t)) (fq t)"
    and cost: "Cc + cost ''if'' 1 + cost ''call'' 1 \<le> c *m K"
  shows "simr (\<lambda>t s. s = \<alpha> t \<and> W t) K (twhile c b f (\<alpha> t0)) (monadic_WHILEIT (\<lambda>_. True) cq fq t0)"
proof (rule simrI)
  define rem where "rem = (\<lambda>s. ttime (twhile c b f s) - c)"
  define I where "I = (\<lambda>t. W t \<and> while_option b (\<lambda>s. tval (f s)) (\<alpha> t) \<noteq> None
      \<and> tval (twhile c b f (\<alpha> t)) = tval (twhile c b f (\<alpha> t0)))"
  define E where "E = (\<lambda>t. rem (\<alpha> t) *m K)"
  have ge: "c \<le> ttime (twhile c b f s)" if "while_option b (\<lambda>s. tval (f s)) s \<noteq> None" for s
    using twhile_unfold(2,4)[OF that] by (cases "b s") simp_all
  have L: "monadic_WHILEIT (\<lambda>_. True) cq fq t0
      \<le> SPECT (emb (\<lambda>t. I t \<and> \<not> b (\<alpha> t)) (lift_acost (E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule while_rule)
    show "I t0" using W0 run by (simp add: I_def)
    show "wfR2 (E t)" for t using wfK unfolding E_def wfR2_def costmult_def
      by (auto elim: finite_subset[rotated])
    show "cq t \<le> SPECT [b (\<alpha> t) \<mapsto> lift_acost Cc]" if "I t" for t using cond that by (simp add: I_def)
  next
    fix t assume It: "I t" and bt: "b (\<alpha> t)"
    have Wt: "W t" and rt: "while_option b (\<lambda>s. tval (f s)) (\<alpha> t) \<noteq> None"
      and vt: "tval (twhile c b f (\<alpha> t)) = tval (twhile c b f (\<alpha> t0))" using It by (simp_all add: I_def)
    note U = twhile_unfold[OF rt]
    have rn: "while_option b (\<lambda>s. tval (f s)) (tval (f (\<alpha> t))) \<noteq> None" by (rule twhile_run_next[OF rt bt])
    have remt: "rem (\<alpha> t) = c + ttime (f (\<alpha> t)) + rem (tval (f (\<alpha> t)))"
      using U(2)[OF bt] ge[OF rn] by (simp add: rem_def)
    have B: "fq t \<le> SPECT (emb (\<lambda>t'. tval (f (\<alpha> t)) = \<alpha> t' \<and> W t') (lift_acost (ttime (f (\<alpha> t)) *m K)))"
      using body[OF Wt bt] by (simp add: simr_def)
    show "fq t \<le> SPECT (emb (\<lambda>t'. I t' \<and> E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t)
        (lift_acost (ttime (f (\<alpha> t)) *m K)))"
      using B
    proof (rule order_trans)
      have "E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t"
        if "tval (f (\<alpha> t)) = \<alpha> t'" for t'
      proof -
        have "E t = c *m K + (ttime (f (\<alpha> t)) *m K + E t')" using that by (simp add: E_def remt costmult_add_left add_ac)
        moreover have "E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1)
            = (Cc + cost ''if'' 1 + cost ''call'' 1) + (ttime (f (\<alpha> t)) *m K + E t')" by (simp add: add_ac)
        ultimately show ?thesis using acost_add_mono_nat[OF cost acost_le_refl] by simp
      qed
      moreover have "I t'" if "tval (f (\<alpha> t)) = \<alpha> t'" "W t'" for t'
        using that rn U(1)[OF bt] vt by (simp add: I_def)
      ultimately show "SPECT (emb (\<lambda>t'. tval (f (\<alpha> t)) = \<alpha> t' \<and> W t') (lift_acost (ttime (f (\<alpha> t)) *m K)))
          \<le> SPECT (emb (\<lambda>t'. I t' \<and> E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t)
            (lift_acost (ttime (f (\<alpha> t)) *m K)))"
        by (auto simp: le_fun_def emb'_def)
    qed
  qed
  show "monadic_WHILEIT (\<lambda>_. True) cq fq t0 \<le> SPECT (emb (\<lambda>t. tval (twhile c b f (\<alpha> t0)) = \<alpha> t \<and> W t)
      (lift_acost (E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
    using L by (rule order_trans) (auto simp: I_def le_fun_def emb'_def twhile_unfold(3))
  have "ttime (twhile c b f (\<alpha> t0)) = rem (\<alpha> t0) + c" using ge[OF run] by (simp add: rem_def)
  then have "ttime (twhile c b f (\<alpha> t0)) *m K = E t0 + c *m K" by (simp add: E_def costmult_add_left)
  then show "E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1) \<le> ttime (twhile c b f (\<alpha> t0)) *m K"
    using acost_add_mono_nat[OF acost_le_refl cost, of "E t0"] by simp
qed

subsection \<open>Array allocation and initialization\<close>

text \<open>A list of known length is an array. \<open>tmap\<close> allocates its result and fills it; the
  allocation and the exit are paid by the \<open>n + 1\<close> extra steps of \<open>tmap_eq\<close>.\<close>

lemma array_new_spec: "mop_array_new A d n \<le> SPECT (emb (\<lambda>r. r = replicate n d) (lift_acost (cost'_narray_new n)))"
  unfolding mop_array_new_def mop_list_init_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def)

definition nmap :: "'l::len2 itself \<Rightarrow> ('b \<Rightarrow> 'c \<Rightarrow> assn) \<Rightarrow> 'b \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> ('b, ecost) nrest)
    \<Rightarrow> ('b list, ecost) nrest" where
  "nmap T A d n g = doN {
     out \<leftarrow> mop_array_new A d n;
     wfor T 0 n (\<lambda>i out. doN { y \<leftarrow> g i; mop_array_upd out i y }) out }"

lemma map_take_update:
  assumes "i < length xs"
  shows "(map f (take i xs) @ replicate (length xs - i) d)[i := f (xs ! i)]
      = map f (take (Suc i) xs) @ replicate (length xs - Suc i) d"
proof -
  have e: "length xs - i = Suc (length xs - Suc i)" using assms by (simp add: Suc_diff_Suc)
  have r: "replicate (length xs - i) d = d # replicate (length xs - Suc i) d" unfolding e by simp
  show ?thesis using assms unfolding r by (simp add: take_Suc_conv_app_nth list_update_append)
qed

lemma spec_bind:
  fixes A C :: "(char list, nat) acost"
  assumes m: "m \<le> SPECT (emb P (lift_acost A))" and f: "\<And>x. P x \<Longrightarrow> f x \<le> SPECT (emb Q (lift_acost C))"
  shows "bindT m f \<le> SPECT (emb Q (lift_acost (A + C)))"
proof -
  have m': "m \<le> SPECT (emb' P (\<lambda>_. lift_acost A))" using m by simp
  have "bindT m f \<le> SPECT (emb Q (lift_acost A + lift_acost C))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF m'])
    subgoal for x
      apply (rule gwp_use_spec[OF f[of x]])
      by (auto simp: emb'_def)
    done
  then show ?thesis by (simp add: lift_acost_propagate)
qed

lemma array_upd_spec: "i < length xs \<Longrightarrow> mop_array_upd xs i x \<le> SPECT (emb (\<lambda>r. r = xs[i := x]) (lift_acost mop_array_upd_cost))"
  unfolding mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def)

lemma acost_swap3: "(N :: ('x, nat) acost) + (S + E) = S + (N + E)"
  by (simp add: add_ac)

lemma tmap_sim:
  assumes len: "n = length xs" "n < max_snat LENGTH('l::len2)"
    and body: "\<And>i. i < n \<Longrightarrow> g i \<le> SPECT (emb (\<lambda>y. y = f (xs ! i)) (lift_acost B))" and wfB: "wfR2 B"
    and cost: "B + mop_array_upd_cost + for_it_cost \<le> c *m K" "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m K"
  shows "simr (=) K (tmap c f xs) (nmap TYPE('l) A d n g)"
proof (rule simrI)
  define I where "I = (\<lambda>i out. out = map f (take i xs) @ replicate (n - i) d)"
  have L: "wfor TYPE('l) 0 n (\<lambda>i out. doN { y \<leftarrow> g i; mop_array_upd out i y }) (replicate n d)
      \<le> SPECT (emb (I n) (lift_acost (sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost)))"
  proof (rule wfor_rule)
    show "0 \<le> n" "n < max_snat LENGTH('l)" using len by simp_all
    show "I 0 (replicate n d)" by (simp add: I_def)
    show "wfR2 (B + mop_array_upd_cost)" using wfB by simp
  next
    fix i out assume i: "0 \<le> i" "i < n" and inv: "I i out"
    have lo: "i < length out" using i inv len by (simp add: I_def)
    have nxt: "I (Suc i) (out[i := f (xs ! i)])" using inv i len by (simp add: I_def map_take_update)
    show "doN { y \<leftarrow> g i; mop_array_upd out i y } \<le> SPECT (emb (I (Suc i)) (lift_acost (B + mop_array_upd_cost)))"
      by (rule spec_bind[OF body[OF i(2)]]) (use lo nxt in \<open>auto intro: order_trans[OF array_upd_spec] simp: le_fun_def emb'_def\<close>)
  qed
  have t: "tval (tmap c f xs) = map f xs" "ttime (tmap c f xs) = (c + 1) * n + 1"
    using len by (simp_all add: tmap_eq)
  show "nmap TYPE('l) A d n g \<le> SPECT (emb (\<lambda>r. r = tval (tmap c f xs))
      (lift_acost (cost'_narray_new n + (sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost))))"
    unfolding nmap_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF array_new_spec])
    subgoal for out
      apply hypsubst
      apply (rule gwp_use_spec[OF L])
      subgoal for r
        apply (rule emb_leI)
        subgoal using len by (simp add: I_def t(1))
        unfolding add_0_left lift_acost_propagate[of "cost'_narray_new n" "sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost"]
        by (rule acost_le_refl)
      done
    done
  have e1: "sum_list (map (\<lambda>i. B + mop_array_upd_cost + for_it_cost) [0..<n]) = n *m (B + mop_array_upd_cost + for_it_cost)"
    by (simp only: sum_list_const_acost length_upt diff_zero)
  have e2: "(c + 1) * n + 1 = c * n + (n + 1)" by simp
  have e3: "cost'_narray_new n + (n *m (B + mop_array_upd_cost + for_it_cost) + for_exit_cost)
      = n *m (B + mop_array_upd_cost + for_it_cost) + (cost'_narray_new n + for_exit_cost)"
    by (rule acost_swap3)
  show "cost'_narray_new n + (sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost)
      \<le> ttime (tmap c f xs) *m K"
    unfolding t(2) e1 e2 e3 by (rule linear_cost[OF cost])
qed

subsection \<open>Combinators that are folds or maps\<close>

text \<open>A relation to a counted program sees only its value and its time, so a combinator may be
  replaced by any other with the same two.\<close>

lemma simr_cong: "tval p = tval p' \<Longrightarrow> ttime p = ttime p' \<Longrightarrow> simr R K p q \<longleftrightarrow> simr R K p' q"
  by (simp add: simr_def)

end
