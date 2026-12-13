section \<open>Paying for all probes up to the first decision\<close>
theory Batch_Loop
  imports Batch_Pair
begin

text \<open>A retry doubles the budget up to the current mass. The analysis knows
  the threshold q at which the comparison succeeds. The program sees
  only the retry bit. The reserve covers two probes per round, including
  a last round which can overshoot q by a factor of two.\<close>

type_synonym batch_state = "bool option option \<times> nat \<times> nat \<times> wstate"

definition batch_reserve :: "nat \<Rightarrow> batch_state \<Rightarrow> nat" where
  "batch_reserve q s = (if fst s = None then
      (if fst (snd s) < q then 8*q-2*fst (snd s) else 2*fst (snd s)) else 0)"

lemma reserve_retry:
  fixes a b q T :: nat
  assumes ab: "a \<le> b" and small: "b < q" and cap: "q \<le> T"
  defines "j \<equiv> min (b+b) T"
  shows "a \<le> j" "j \<le> T" "j \<le> 2*q"
    "2*b + (if j < q then 8*q-2*j else 2*j) \<le> 8*q-2*b"
proof -
  have jb: "b \<le> j" and hi: "j \<le> b+b" unfolding j_def using small cap by simp_all
  show "a \<le> j" "j \<le> 2*q" using ab jb hi small by arith+
  show "j \<le> T" unfolding j_def by simp
  show "2*b + (if j < q then 8*q-2*j else 2*j) \<le> 8*q-2*b"
  proof (cases "j < q")
    case True
    then have eq: "j = b+b" using cap unfolding j_def by (simp add: min_def split: if_splits)
    have sum: "8*q-2*j+2*j = 8*q" by (use True in arith)
    have target: "2*b + (8*q-2*j) + 2*b = 8*q" using sum unfolding eq by (simp add: algebra_simps)
    show ?thesis unfolding if_P[OF True] by (subst le_diff_conv2, use small in arith) (simp only: target order_refl)
  next
    case False
    show ?thesis unfolding if_not_P[OF False] by (subst le_diff_conv2, use small in arith) (use hi small in arith)
  qed
qed

lemma reserve_cost:
  fixes b x y t p :: nat
  assumes "0 < b" "2*b + y \<le> x" "t \<le> p * (2*b)"
  shows "int (t+3) + int (1::nat) + int ((p+2)*y) \<le> int ((p+2)*x)"
proof -
  have "(p+2) * (2*b+y) \<le> (p+2)*x" by (rule mult_le_mono2[OF assms(2)])
  then show ?thesis using assms(1,3) unfolding distrib_left distrib_right by arith
qed

context batch_pair
begin

abbreviation "start_mass \<equiv> sum ((!) mass) seeds"
abbreviation "pool_mass \<equiv> sum ((!) mass) U"
abbreviation "balance \<equiv> batch_reserve charge"
abbreviation "loop_price \<equiv> pair_price + 2"
abbreviation "loop_bound \<equiv> loop_price * (8*charge) + 1"
abbreviation "scratch (s :: batch_state) \<equiv> snd (snd (snd s))"
abbreviation "live (s :: batch_state) \<equiv> fst s = None"

lemma mass_interval: "0 < start_mass" "start_mass \<le> charge" "charge \<le> pool_mass"
proof -
  show "0 < start_mass" using O.lo by (cases start_mass) auto
  show "start_mass \<le> charge" "charge \<le> pool_mass"
    by (rule needed_between[OF O.mass_bounds(1) I.mass_bounds(1) O.mass_bounds(2) I.mass_bounds(2)])+
qed

definition probe_round :: "nat \<Rightarrow> nat \<Rightarrow> batch_state \<Rightarrow> batch_state tick" where
  "probe_round den T s = do {
     d \<leftarrow> rpair den (fst (snd s)) (scratch s);
     j \<leftarrow> step 3 (min (fst (snd s) + fst (snd s)) T);
     tret (fst d,j,fst (snd s),snd d) }"

abbreviation "advance \<equiv> probe_round (4*G*n) pool_mass"
abbreviation "initial_state (ws :: wstate) \<equiv> (None,start_mass,0::nat,ws) :: batch_state"
abbreviation "counted_loop ws \<equiv> twhile 1 live advance (initial_state ws)"

definition loop_inv :: "nat \<Rightarrow> batch_state \<Rightarrow> bool" where
  "loop_inv t s \<longleftrightarrow> pair_ok (scratch s) \<and> stamp (scratch s) + balance s \<le> t + 8*charge \<and>
     (if live s then start_mass \<le> fst (snd s) \<and> fst (snd s) \<le> pool_mass \<and> fst (snd s) \<le> 2*charge
      else fst s = Some win \<and> charge \<le> fst (snd (snd s)) \<and> fst (snd (snd s)) \<le> pool_mass \<and>
           fst (snd (snd s)) \<le> 2*charge)"

lemma initial_balance: "balance (initial_state ws) \<le> 8*charge"
  using mass_interval(2) unfolding batch_reserve_def fst_conv snd_conv by (simp split: if_splits; arith)

lemma loop_start: "pair_ok ws \<Longrightarrow> loop_inv (stamp ws) (initial_state ws)"
  using initial_balance[of ws] mass_interval(2,3)
  unfolding loop_inv_def fst_conv snd_conv by (simp; arith)

lemma live_limits:
  assumes "loop_inv t s" "live s"
  shows "pair_ok (scratch s)" "stamp (scratch s) \<le> t + 8*charge"
    "start_mass \<le> fst (snd s)" "fst (snd s) \<le> pool_mass" "fst (snd s) \<le> 2*charge"
  using assms(1) unfolding loop_inv_def if_P[OF assms(2)] by (elim conjE; (assumption | arith))+

lemma advance_progress:
  assumes inv: "loop_inv t s" and go: "live s"
  shows "loop_inv t (tval (advance s))" "2*fst (snd s) + balance (tval (advance s)) \<le> balance s"
proof -
  let ?b = "fst (snd s)" and ?w = "scratch s"
  let ?j = "min (?b+?b) pool_mass" and ?d = "tval (trial ?b ?w)"
  note a = live_limits[OF inv go]
  note d = pair_spec[OF a(1,3)]
  have pos: "0 < ?b" using mass_interval(1) a(3) by arith
  have val: "tval (advance s) = (fst ?d,?j,?b,snd ?d)" unfolding probe_round_def tick_simps by simp
  have h: "2*?b + balance (tval (advance s)) \<le> balance s"
    unfolding val batch_reserve_def fst_conv snd_conv d(1) go
    using reserve_retry(4)[OF a(3) _ mass_interval(3)] by (cases "?b < charge") simp_all
  show "2*?b + balance (tval (advance s)) \<le> balance s" by fact
  have st: "stamp (scratch s) + balance s \<le> t + 8*charge" using inv unfolding loop_inv_def by blast
  have z: "stamp (scratch (tval (advance s))) + balance (tval (advance s)) \<le> t + 8*charge"
    using st h pos unfolding val snd_conv d(3) by arith
  show "loop_inv t (tval (advance s))" unfolding loop_inv_def
    apply (intro conjI z)
    subgoal unfolding val snd_conv by (rule d(2))
    unfolding val fst_conv snd_conv d(1)
    apply (cases "charge \<le> ?b")
    subgoal by (simp only: if_True option.distinct if_False a(4,5) eq_refl simp_thms)
    subgoal premises p using reserve_retry(1-3)[OF a(3) not_le_imp_less[OF p] mass_interval(3)]
      by (simp only: if_not_P[OF p] if_True simp_thms)
    done
qed

end

context batch_pair
begin

lemma round_wf:
  assumes inv: "loop_inv t s" and go: "live s"
  shows "loop_inv t (tval (advance s)) \<and> balance (tval (advance s)) < balance s \<and>
    int (ttime (advance s)) + int (1::nat) + int (loop_price * balance (tval (advance s)))
      \<le> int (loop_price * balance s)"
proof -
  note a = live_limits[OF inv go]
  note h = advance_progress[OF inv go]
  have pos: "0 < fst (snd s)" using mass_interval(1) a(3) by arith
  have time: "ttime (advance s) = ttime (trial (fst (snd s)) (scratch s)) + 3"
    unfolding probe_round_def tick_simps by simp
  show ?thesis unfolding time
    by (intro conjI h(1) reserve_cost[OF pos h(2) pair_spec(4)[OF a(1,3)]]) (use h(2) pos in arith)
qed

lemma loop_run:
  assumes ok: "pair_ok ws"
  shows "while_option live (\<lambda>s. tval (advance s)) (initial_state ws) \<noteq> None"
proof -
  let ?P = "loop_inv (stamp ws)"
  let ?f = "\<lambda>s. tval (advance s)"
  have wf: "wf {(y,x). (?P x \<and> live x) \<and> y = ?f x}"
    by (rule wf_subset[OF wf_measure[of balance]]) (auto dest: round_wf)
  obtain z where "while_option live ?f (initial_state ws) = Some z"
    using wf_while_option_Some[OF wf, of "initial_state ws"] loop_start[OF ok] round_wf by blast
  then show ?thesis by simp
qed

theorem loop_spec:
  assumes ok: "pair_ok ws"
  defines "s \<equiv> tval (counted_loop ws)"
  shows "fst s = Some win" "charge \<le> fst (snd (snd s))" "fst (snd (snd s)) \<le> pool_mass"
    "fst (snd (snd s)) \<le> 2*charge" "pair_ok (scratch s)" "stamp (scratch s) \<le> stamp ws + 8*charge"
    "ttime (counted_loop ws) \<le> loop_bound"
proof -
  note h = twhile_rule[where f=advance and b=live and c=1 and \<mu>=balance
    and \<Phi>="\<lambda>s. int (loop_price * balance s)", OF loop_start[OF ok] round_wf]
  have end_inv: "loop_inv (stamp ws) s" "\<not> live s" using h(1,2) unfolding s_def by simp_all
  show "fst s = Some win" "charge \<le> fst (snd (snd s))" "fst (snd (snd s)) \<le> pool_mass"
    "fst (snd (snd s)) \<le> 2*charge" "pair_ok (scratch s)" "stamp (scratch s) \<le> stamp ws + 8*charge"
    using end_inv(1) unfolding loop_inv_def if_not_P[OF end_inv(2)] by (elim conjE; (assumption | arith))+
  have "loop_price * balance (initial_state ws) \<le> loop_price * (8*charge)"
    by (rule mult_le_mono2[OF initial_balance])
  then show "ttime (counted_loop ws) \<le> loop_bound" using h(3) by arith
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name batch_pair.probe_round};
  val _ = if null (Thm_Deps.all_oracles @{thms batch_pair.loop_spec batch_pair.loop_run})
    then () else error "Unexpected oracle in the batch budget loop";
\<close>

context batch_pair
begin

definition loop_fits where
  "loop_fits t X \<longleftrightarrow> A.scan_fits (t+8*pool_mass) pool_mass X \<and>
    B.scan_fits (Suc (t+8*pool_mass)) pool_mass X"

lemma round_fits:
  assumes fit: "loop_fits t X" and st: "u \<le> t + 8*charge" and bud: "b \<le> pool_mass"
  shows "A.scan_fits u b X" "B.scan_fits (Suc u) b X" "b \<le> X"
proof -
  have u: "u \<le> t+8*pool_mass" using st mass_interval(3) by arith
  have a: "A.scan_fits (t+8*pool_mass) pool_mass X" using fit unfolding loop_fits_def by blast
  have d: "B.scan_fits (Suc (t+8*pool_mass)) pool_mass X" using fit unfolding loop_fits_def by blast
  show "A.scan_fits u b X" using u bud a unfolding A.scan_fits_def A.R.sconst_def
    by (elim conjE; intro conjI; (assumption | arith))
  show "B.scan_fits (Suc u) b X" using u bud d unfolding B.scan_fits_def B.R.sconst_def
    by (elim conjE; intro conjI; (assumption | arith))
  show "b \<le> X" using A.scan_limits(2)[OF a] bud by arith
qed

end
end
