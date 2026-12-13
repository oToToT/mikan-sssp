section \<open>A counted seeded search and block decision\<close>
theory Batch_Probe
  imports Batch_Rank
begin

type_synonym batch_indicator = "(band_choice \<times> nat) option"
type_synonym batch_scan = "batch_indicator \<times> helem list \<times> wstate"

definition rbatch_probe :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wstate \<Rightarrow> batch_scan tick" where
  "rbatch_probe N r ltb st to eid cst mass reader_mass bt D M L G n den src_id b ua ws =
    (case ws of (lab,seen,q,t) \<Rightarrow> do {
       cap \<leftarrow> step 1 (int (2*D));
       debit \<leftarrow> step 1 (mass!src_id);
       lim \<leftarrow> step 1 (debit+b);
       raw \<leftarrow> search_ram.rsearch st to eid cst (\<lambda>v. v<N \<and> ua!v) mass src_id cap t r ltb lim lab seen q;
       twice \<leftarrow> step 1 (2*M);
       H \<leftarrow> step 1 (twice+1);
       rank \<leftarrow> rreader.tbatch_rank reader_mass (fst (snd (snd (snd raw)))) bt L M G n D den H
                 (snd (snd (snd (snd raw))));
       epoch \<leftarrow> step 1 (Suc t);
       tret (rank, fst (snd (snd (snd raw))), fst raw, fst (snd raw), fst (snd (snd raw)), epoch) })"

locale batch_probe =
  batch_source N st to eid cst U mass src_id D t E c seeds out +
  F: seed_grid E c U seeds out D "(!) mass" M L G n e +
  RK: nat_keys r k w ltb
  for N st to eid cst U mass src_id D t E c seeds out M L G n e r k w ltb +
  fixes ua :: "bool list" and reader_mass bt :: "nat list"
  assumes cap_w: "2*D < 2^w"
    and mark: "U = {v. v<N \<and> ua!v}"
    and read: "reader_mass!src_id = 0" "\<And>v. v \<in> U \<Longrightarrow> reader_mass!v = mass!v"
    and table: "\<And>x. x \<le> M \<Longrightarrow> bt!x = bits x"
begin

sublocale R: search_ram N st to eid cst "\<lambda>v. v \<in> U" mass src_id "int (2*D)" t r k w ltb
  by unfold_locales (simp only: nat_int cap_w, rule degrees, assumption)

abbreviation "limit b \<equiv> mass!src_id + b"
abbreviation "probe b ws \<equiv> rbatch_probe N r ltb st to eid cst mass reader_mass bt D M L G n (4*G*n) src_id b ua ws"
abbreviation "raw b lab seen q \<equiv> R.rsearch (limit b) lab seen q"
abbreviation "decision b \<equiv> if F.end_mass \<le> b then Some F.answer else None"
abbreviation "test ps stop_at \<equiv> rreader.tbatch_rank reader_mass ps bt L M G n D (4*G*n) (2*M+1) stop_at"

lemma marked: "(\<lambda>v. v<N \<and> ua!v) = (\<lambda>v. v \<in> U)" unfolding mark by simp

lemma settled_bound:
  assumes post: "Q.ball_post (limit b) ps stop_at"
  shows "length ps \<le> limit b" "vol_pts reader_mass ps \<le> limit b"
    "set (map snd ps) \<subseteq> {..<N}"
proof -
  show "length ps \<le> limit b" by (rule Q.ball_post_length[OF post]) (use degrees in fastforce)
  have facts: "x < N" "Q.\<delta> x = enat (nat d)" if "(d,x) \<in> set ps" for d x
    using post that unfolding Q.ball_post_def by auto
  show "set (map snd ps) \<subseteq> {..<N}" using facts(1) by auto
  have le: "reader_mass!x \<le> mass!x" if dx: "(d,x) \<in> set ps" for d x
  proof -
    obtain p where p: "is_arc_walk Q.A src_id p x" using Q.\<delta>_attained[OF facts(2)[OF dx]] by blast
    have "x = src_id \<or> x \<in> U" using source_front[OF p] A.ball_sub[of "nat (walk_weight p)"] by blast
    then show ?thesis using read by auto
  qed
  have "vol_pts reader_mass ps \<le> vol_pts mass ps"
    unfolding vol_pts_def by (rule sum_list_mono) (use le in auto)
  also have "\<dots> \<le> limit b" using post unfolding Q.ball_post_def vol_pts_def by blast
  finally show "vol_pts reader_mass ps \<le> limit b" .
qed

end


context batch_probe
begin

abbreviation "scan_cost b \<equiv> (53+15*k+7*RK.hc+126) * (limit b+1)"

lemma raw_post:
  assumes state: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    and run: "tval (raw b lab seen q) = (la,se,qq,ps,stop_at)"
  shows "tval (test ps stop_at) = decision b"
    "length ps \<le> limit b" "vol_pts reader_mass ps \<le> limit b" "set (map snd ps) \<subseteq> {..<N}"
    "length la = N" "length se = N" "\<forall>v<N. se!v < Suc t"
    "RK.rq_inv qq" "RK.recs (fst (snd qq)) = {#}" "fst qq = 0"
    "ttime (raw b lab seen q) + ttime (test ps stop_at) + 6 \<le> scan_cost b"
    "\<And>j. j \<le> 2*D \<Longrightarrow> volume (A.ball j) \<le> b \<Longrightarrow> prefix_ball ps j = Set.insert src_id (A.ball j)"
proof -
  note P = R.rsearch_spec[where b="limit b", OF state, unfolded run fst_conv snd_conv]
  show "tval (test ps stop_at) = decision b"
    by (rule ranked_trace[OF F.seed_grid_axioms P(1,2) read table])
  note recs = settled_bound[OF P(1)]
  show "length ps \<le> limit b" "vol_pts reader_mass ps \<le> limit b" "set (map snd ps) \<subseteq> {..<N}" by (rule recs)+
  show "length la = N" "length se = N" "\<forall>v<N. se!v < Suc t"
    "RK.rq_inv qq" "RK.recs (fst (snd qq)) = {#}" "fst qq = 0" using P(3-8) by (simp_all add: le_imp_less_Suc)
  interpret J: rreader reader_mass ps bt L M G n D "4*G*n" 0 by unfold_locales (rule table)
  have cost: "ttime (raw b lab seen q) \<le> (53+15*k+7*RK.hc) * (limit b+1)"
    by (rule search_bound) (use P(9) in \<open>simp add: R.CA_def R.CB_def R.CD_def algebra_simps\<close>)
  show "ttime (raw b lab seen q) + ttime (test ps stop_at) + 6 \<le> scan_cost b"
    using cost J.tbatch_rank_time[of "2*M+1" stop_at] recs(1) by (simp only: distrib_left distrib_right mult_1_right; arith)
  show "prefix_ball ps j = Set.insert src_id (A.ball j)" if "j \<le> 2*D" "volume (A.ball j) \<le> b" for j
    by (rule read_complete(1)[OF P(1) that(1) _ read]) (rule complete_iff_budget[OF P(1,2) that(1), THEN iffD2, OF that(2)])
qed

end

context batch_probe
begin

theorem probe_spec:
  fixes b :: nat
  assumes state: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
  defines "p \<equiv> probe b (lab,seen,q,t)"
  shows "fst (tval p) = decision b" "ttime p \<le> scan_cost b"
    "case snd (snd (tval p)) of (la,se,qq,u) \<Rightarrow> length la = N \<and> length se = N \<and> u = Suc t \<and>
      (\<forall>v<N. se!v < u) \<and> RK.rq_inv qq \<and> RK.recs (fst (snd qq)) = {#} \<and> fst qq = 0"
    "\<And>j. j \<le> 2*D \<Longrightarrow> volume (A.ball j) \<le> b \<Longrightarrow>
      prefix_ball (fst (snd (tval p))) j = Set.insert src_id (A.ball j)"
proof -
  obtain la se qq ps stop_at where run: "tval (raw b lab seen q) = (la,se,qq,ps,stop_at)"
    by (cases "tval (raw b lab seen q)") auto
  note P = raw_post[OF state run]
  have v: "tval p = (decision b,ps,la,se,qq,Suc t)"
    unfolding p_def rbatch_probe_def marked tick_simps prod.case run fst_conv snd_conv P(1) by (rule refl)
  show "fst (tval p) = decision b" by (simp only: v fst_conv)
  show "ttime p \<le> scan_cost b" unfolding p_def rbatch_probe_def marked tick_simps prod.case run fst_conv snd_conv
    using P(11) by arith
  show "case snd (snd (tval p)) of (la,se,qq,u) \<Rightarrow> length la = N \<and> length se = N \<and> u = Suc t \<and>
      (\<forall>v<N. se!v < u) \<and> RK.rq_inv qq \<and> RK.recs (fst (snd qq)) = {#} \<and> fst qq = 0"
    by (simp only: v snd_conv prod.case; intro conjI P(5-10) refl)
  show "prefix_ball (fst (snd (tval p))) j = Set.insert src_id (A.ball j)"
    if "j \<le> 2*D" "volume (A.ball j) \<le> b" for j
    unfolding v fst_conv snd_conv by (rule P(12)[OF that])
qed

end

context batch_probe
begin

definition scan_fits where
  "scan_fits b B \<longleftrightarrow> R.sconst B \<and> limit b \<le> B \<and> Suc t \<le> B \<and> 2*M+1 \<le> B \<and>
     n \<le> B \<and> 4*G*Suc n \<le> B \<and> D * (4*G*Suc n) \<le> B \<and> 24*L \<le> B"

lemma scan_limits:
  assumes fit: "scan_fits b B"
  shows "R.sconst B" "limit b \<le> B" "Suc t \<le> B" "2*M+1 \<le> B" "24*L \<le> B"
    "2*D \<le> B" "mass!src_id \<le> B" "2*M \<le> B"
  using fit unfolding scan_fits_def R.sconst_def by (simp only: nat_int; arith)+

lemma trace_fits:
  assumes fit: "scan_fits b B" and p: "length ps \<le> limit b" "vol_pts reader_mass ps \<le> limit b"
  shows "rreader.rconst reader_mass ps M G n D 0 B"
proof -
  interpret J: rreader reader_mass ps bt L M G n D "4*G*n" 0 by unfold_locales (rule table)
  show ?thesis unfolding J.rconst_def using p fit unfolding scan_fits_def by arith
qed

lemma probe_mag:
  assumes state: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    and init: "mag lab \<le> B" "mag seen \<le> B" "mag q \<le> B" and fit: "scan_fits b B"
  shows "tmag (probe b (lab,seen,q,t)) \<le> B"
proof -
  obtain la se qq ps stop_at where run: "tval (raw b lab seen q) = (la,se,qq,ps,stop_at)"
    by (cases "tval (raw b lab seen q)") auto
  note P = raw_post[OF state run]
  note f = scan_limits[OF fit]
  note R = R.rsearch_mag[OF state init f(1,2)]
  interpret J: rreader reader_mass ps bt L M G n D "4*G*n" 0 by unfold_locales (rule table)
  note rank = J.tbatch_rank_mag[OF trace_fits[OF fit P(2,3)], of "2*M+1" stop_at]
  have cells: "mag la \<le> B" "mag se \<le> B" "mag qq \<le> B" "mag ps \<le> B"
    using R(2)[unfolded run] by simp_all
  have result: "mag (tval (test ps stop_at)) \<le> B"
    using rank by (cases "tval (J.rchoose (2*M+1))") (simp_all add: J.tbatch_rank_def max.bounded_iff)
  show ?thesis
    unfolding rbatch_probe_def marked prod.case
    apply (intro tbind_magI step_magI tret_magI)
    apply (unfold tick_simps run fst_conv snd_conv)
    using R(1) cells f rank result by (simp_all add: max.bounded_iff)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name rbatch_probe};
  val _ = if null (Thm_Deps.all_oracles @{thms batch_probe.probe_spec batch_probe.probe_mag})
    then () else error "Unexpected oracle in the seeded probe";
\<close>

end
