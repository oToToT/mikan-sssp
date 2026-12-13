section \<open>A counted trial in both directions\<close>
theory Batch_Pair
  imports Batch_Doubling Batch_Install
begin

text \<open>A trial needs only the decision. Drop both traces after the
  comparison. To extract a light cut one can repeat its winning search
  once at the successful budget. A heavy ending needs the full balls.\<close>

locale batch_pair =
  seed_pair E c U seeds D "(!) mass" M L G n e +
  K: nat_keys r k w ltb
  for E c U seeds D mass M L G n e r k w ltb +
  fixes N :: nat and st1 to1 eid1 st2 to2 eid2 :: "nat list" and cst :: "int list"
    and src_id :: nat and ua :: "bool list" and reader_mass bt :: "nat list"
  assumes forward: "batch_source N st1 to1 eid1 cst U mass src_id D E c seeds True"
    and reverse: "batch_source N st2 to2 eid2 cst U mass src_id D E c seeds False"
    and cap_w: "2*D < 2^w" and mark: "U = {v. v<N \<and> ua!v}"
    and read: "reader_mass!src_id = 0" "\<And>v. v \<in> U \<Longrightarrow> reader_mass!v = mass!v"
    and table: "\<And>x. x \<le> M \<Longrightarrow> bt!x = bits x"
    and debit: "\<And>b. sum ((!) mass) seeds \<le> b \<Longrightarrow> mass!src_id+b+1 \<le> 4*b"
begin

sublocale A: batch_probe N st1 to1 eid1 cst U mass src_id D t E c seeds True M L G n e r k w ltb ua reader_mass bt for t
  by (rule batch_probe.intro[OF forward O.seed_grid_axioms K.nat_keys_axioms]) (unfold_locales; rule cap_w mark read table; assumption?)
sublocale B: batch_probe N st2 to2 eid2 cst U mass src_id D t E c seeds False M L G n e r k w ltb ua reader_mass bt for t
  by (rule batch_probe.intro[OF reverse I.seed_grid_axioms K.nat_keys_axioms]) (unfold_locales; rule cap_w mark read table; assumption?)

definition pair_ok :: "wstate \<Rightarrow> bool" where
  "pair_ok ws = (case ws of (lab,seen,q,t) \<Rightarrow> length lab = N \<and> length seen = N \<and>
    (\<forall>v<N. seen!v < t) \<and> K.rq_inv q \<and> K.recs (fst (snd q)) = {#} \<and> fst q = 0)"

abbreviation "stamp (ws::wstate) \<equiv> snd (snd (snd ws))"
abbreviation "pair_price \<equiv> 4*(179+15*k+7*K.hc)+5"

definition rpair :: "nat \<Rightarrow> nat \<Rightarrow> wstate \<Rightarrow> (bool option option \<times> wstate) tick" where
  "rpair den b ws = do {
     a \<leftarrow> rbatch_probe N r ltb st1 to1 eid1 cst mass reader_mass bt D M L G n den src_id b ua ws;
     d \<leftarrow> rbatch_probe N r ltb st2 to2 eid2 cst mass reader_mass bt D M L G n den src_id b ua (snd (snd a));
     v \<leftarrow> step 9 (batch_vote (fst a) (fst d));
     tret (v,snd (snd d)) }"

abbreviation "trial b ws \<equiv> rpair (4*G*n) b ws"

lemma first_probe:
  assumes ok: "pair_ok ws"
  shows "fst (tval (A.probe b ws)) = (if O.end_mass \<le> b then Some O.answer else None)"
    "pair_ok (snd (snd (tval (A.probe b ws))))"
    "stamp (snd (snd (tval (A.probe b ws)))) = Suc (stamp ws)"
    "ttime (A.probe b ws) \<le> (179+15*k+7*K.hc)*(mass!src_id+b+1)"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have W: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "K.rq_inv q" "K.recs (fst (snd q)) = {#}" "fst q = 0" using ok by (simp_all add: pair_ok_def ws)
  note h = A.probe_spec[where b=b, OF W]
  show "fst (tval (A.probe b ws)) = (if O.end_mass \<le> b then Some O.answer else None)" unfolding ws by (rule h(1))
  show "pair_ok (snd (snd (tval (A.probe b ws))))"
    "stamp (snd (snd (tval (A.probe b ws)))) = Suc (stamp ws)"
    unfolding ws pair_ok_def using h(3) by (auto split: prod.splits)
  show "ttime (A.probe b ws) \<le> (179+15*k+7*K.hc)*(mass!src_id+b+1)"
    unfolding ws by (rule order_trans[OF h(2)]) (simp add: add_ac)
qed

lemma second_probe:
  assumes ok: "pair_ok ws"
  shows "fst (tval (B.probe b ws)) = (if I.end_mass \<le> b then Some I.answer else None)"
    "pair_ok (snd (snd (tval (B.probe b ws))))"
    "stamp (snd (snd (tval (B.probe b ws)))) = Suc (stamp ws)"
    "ttime (B.probe b ws) \<le> (179+15*k+7*K.hc)*(mass!src_id+b+1)"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have W: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "K.rq_inv q" "K.recs (fst (snd q)) = {#}" "fst q = 0" using ok by (simp_all add: pair_ok_def ws)
  note h = B.probe_spec[where b=b, OF W]
  show "fst (tval (B.probe b ws)) = (if I.end_mass \<le> b then Some I.answer else None)" unfolding ws by (rule h(1))
  show "pair_ok (snd (snd (tval (B.probe b ws))))"
    "stamp (snd (snd (tval (B.probe b ws)))) = Suc (stamp ws)"
    unfolding ws pair_ok_def using h(3) by (auto split: prod.splits)
  show "ttime (B.probe b ws) \<le> (179+15*k+7*K.hc)*(mass!src_id+b+1)"
    unfolding ws by (rule order_trans[OF h(2)]) (simp add: add_ac)
qed

end


context batch_pair
begin

theorem pair_spec:
  assumes ok: "pair_ok ws" and b: "sum ((!) mass) seeds \<le> b"
  shows "fst (tval (trial b ws)) = (if charge \<le> b then Some win else None)"
    "pair_ok (snd (tval (trial b ws)))"
    "stamp (snd (tval (trial b ws))) = stamp ws + 2"
    "ttime (trial b ws) \<le> pair_price * (2*b)"
proof -
  note a = first_probe[OF ok, where b=b]
  note d = second_probe[OF a(2), where b=b]
  show "fst (tval (trial b ws)) = (if charge \<le> b then Some win else None)"
    unfolding rpair_def tick_simps fst_conv a(1) d(1) by (rule batch_vote_at)
  show "pair_ok (snd (tval (trial b ws)))"
    unfolding rpair_def tick_simps snd_conv by (rule d(2))
  show "stamp (snd (tval (trial b ws))) = stamp ws + 2"
    unfolding rpair_def tick_simps snd_conv d(3) a(3) by simp
  have pos: "0 < b" using O.lo b by (cases "sum ((!) mass) seeds") auto
  have lim: "(179+15*k+7*K.hc)*(mass!src_id+b+1) \<le> (179+15*k+7*K.hc)*(4*b)"
    by (rule mult_le_mono2[OF debit[OF b]])
  have eq: "pair_price * (2*b) = 2*((179+15*k+7*K.hc)*(4*b)) + 10*b" by algebra
  show "ttime (trial b ws) \<le> pair_price * (2*b)" unfolding rpair_def tick_simps eq
    using order_trans[OF a(4) lim] order_trans[OF d(4) lim] pos by arith
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name batch_pair.rpair};
  val _ = if null (Thm_Deps.all_oracles @{thms batch_pair.pair_spec})
    then () else error "Unexpected oracle in the paired search";
\<close>
end
