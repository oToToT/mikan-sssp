section \<open>Recovering traces after the paired decision\<close>
theory Batch_Replay
  imports Batch_Instance
begin

text \<open>Replay both searches once. A light cut needs only the successful
  budget. When both directions are heavy the next step uses all layers
  through twice the diameter parameter, so use the full remainder.\<close>

type_synonym seed_record = "batch_indicator \<times> helem list"
type_synonym seed_result = "bool option option \<times> seed_record \<times> seed_record \<times> wstate"

context batch_pair
begin

definition rreplay :: "nat \<Rightarrow> nat \<Rightarrow> wstate \<Rightarrow> (seed_record \<times> seed_record \<times> wstate) tick" where
  "rreplay den b ws = do {
     a \<leftarrow> rbatch_probe N r ltb st1 to1 eid1 cst mass reader_mass bt D M L G n den src_id b ua ws;
     d \<leftarrow> rbatch_probe N r ltb st2 to2 eid2 cst mass reader_mass bt D M L G n den src_id b ua (snd (snd a));
     tret ((fst a,fst (snd a)), (fst d,fst (snd d)), snd (snd d)) }"

definition rrecover :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wstate \<Rightarrow> seed_result tick" where
  "rrecover den T a ws = do {
     s \<leftarrow> twhile 1 live (probe_round den T) (None,a,0,ws);
     h \<leftarrow> step 1 (if fst s = Some None then T else fst (snd (snd s)));
     traces \<leftarrow> rreplay den h (scratch s);
     tret (fst s,traces) }"

abbreviation "replay b ws \<equiv> rreplay (4*G*n) b ws"
abbreviation "recover ws \<equiv> rrecover (4*G*n) pool_mass start_mass ws"
abbreviation "last_state ws \<equiv> tval (counted_loop ws)"
abbreviation "retry_mass ws \<equiv> if win = None then pool_mass else fst (snd (snd (last_state ws)))"
abbreviation "saved ws \<equiv> replay (retry_mass ws) (scratch (last_state ws))"

lemma replay_spec:
  assumes st: "pair_ok ws" and b: "start_mass \<le> b"
  defines "z \<equiv> tval (replay b ws)"
  shows "fst (fst z) = (if O.end_mass \<le> b then Some O.answer else None)"
    "fst (fst (snd z)) = (if I.end_mass \<le> b then Some I.answer else None)"
    "pair_ok (snd (snd z))" "stamp (snd (snd z)) = stamp ws+2"
    "ttime (replay b ws) \<le> pair_price * (2*b)"
proof -
  note a = first_probe[OF st, where b=b]
  note d = second_probe[OF a(2), where b=b]
  show "fst (fst z) = (if O.end_mass \<le> b then Some O.answer else None)"
    "fst (fst (snd z)) = (if I.end_mass \<le> b then Some I.answer else None)"
    "pair_ok (snd (snd z))" "stamp (snd (snd z)) = stamp ws+2"
    unfolding z_def rreplay_def tick_simps fst_conv snd_conv d(3) a(3)
    by (rule a(1), rule d(1), rule d(2), simp)
  show "ttime (replay b ws) \<le> pair_price * (2*b)"
    using pair_spec(4)[OF st b] unfolding rpair_def rreplay_def tick_simps by arith
qed

end


context batch_pair
begin

lemma retry_limits:
  assumes st: "pair_ok ws"
  shows "start_mass \<le> retry_mass ws" "charge \<le> retry_mass ws" "retry_mass ws \<le> pool_mass"
    "win \<noteq> None \<Longrightarrow> retry_mass ws \<le> 2*charge"
  using loop_spec(2-4)[OF st] mass_interval(2,3)
  by (simp only: split: if_splits; arith)+

theorem recover_spec:
  assumes ok: "pair_ok ws"
  shows "tval (recover ws) = (Some win,tval (saved ws))"
    "pair_ok (snd (snd (snd (tval (recover ws)))))"
    "stamp (snd (snd (snd (tval (recover ws))))) \<le> stamp ws + 8*charge + 2"
    "ttime (recover ws) \<le> loop_bound + 1 + pair_price * (2 * retry_mass ws)"
proof -
  note h = loop_spec[OF ok]
  note p = replay_spec[OF h(5) retry_limits(1)[OF ok]]
  have z: "tval (recover ws) = (Some win,tval (saved ws))"
    unfolding rrecover_def tick_simps h(1) option.inject by (rule refl)
  show "tval (recover ws) = (Some win,tval (saved ws))" by fact
  show "pair_ok (snd (snd (snd (tval (recover ws)))))" unfolding z snd_conv by (rule p(3))
  show "stamp (snd (snd (snd (tval (recover ws))))) \<le> stamp ws + 8*charge + 2"
    unfolding z snd_conv p(4) by (rule add_le_mono1[OF h(6)])
  show "ttime (recover ws) \<le> loop_bound + 1 + pair_price * (2 * retry_mass ws)"
    unfolding rrecover_def tick_simps h(1) option.inject add_0_right
    by (subst add.assoc[of loop_bound 1], rule add_le_mono[OF h(7) add_le_mono[OF order_refl p(5)]])
qed

end

context batch_instance
begin

lemma replay_paid:
  assumes ok: "P.pair_ok ws"
  shows "P.retry_mass ws \<le> 2 * search_payment"
proof (cases "P.win = None")
  case True
  have no: "search_outcome = None" using result unfolding True option.case .
  show ?thesis unfolding True no option.case budget_inputs(2) by simp
next
  case False
  show ?thesis by (rule order_trans[OF P.retry_limits(4)[OF ok False] mult_le_mono2[OF payment_limit]])
qed

theorem recovery_paid:
  assumes ok: "P.pair_ok ws"
  shows "ttime (P.recover ws) \<le> P.loop_price * (12 * search_payment) + 2"
proof -
  have lim: "P.pair_price * (2 * P.retry_mass ws) \<le> P.loop_price * (2 * (2 * search_payment))"
    by (intro mult_le_mono mult_le_mono2 replay_paid[OF ok] order_refl) simp
  have eq: "P.loop_price * (8 * search_payment) + 1 + 1 + P.loop_price * (2 * (2 * search_payment))
       = P.loop_price * (12 * search_payment) + 2" by algebra
  show ?thesis by (rule order_trans[OF P.recover_spec(4)[OF ok]], subst eq[symmetric])
    (intro add_le_mono loop_payment lim order_refl)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name batch_pair.rrecover};
  val _ = if null (Thm_Deps.all_oracles @{thms batch_pair.recover_spec batch_instance.recovery_paid})
    then () else error "Unexpected oracle in the cost of replay";
\<close>
end
