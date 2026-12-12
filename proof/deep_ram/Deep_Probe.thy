section \<open>Searching one direction at a restart center\<close>
theory Deep_Probe
  imports Deep_Center "Mikan_RAM.Trial_Mag"
begin

context band_ram
begin

text \<open>The region is marked before the search. The caller passes the
  grid spacing \<open>delta\<close> and uses the band search with \<open>D = 4*delta\<close>.
  Keep the settled records so a later cut can use the same search.\<close>

definition rdeep_probe ::
  "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wstate \<Rightarrow> (bool \<times> helem list \<times> wstate) tick" where
  "rdeep_probe out delta T s ua ws = (case ws of (lab,seen,q,t) \<Rightarrow> do {
     cap \<leftarrow> step 1 (int (2*D));
     z \<leftarrow> search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v)
            mass s cap t r ltb T lab seen q;
     light \<leftarrow> tdeep_light mass (fst (snd (snd (snd z)))) delta T;
     epoch \<leftarrow> step 1 (Suc t);
     tret (light, fst (snd (snd (snd z))), fst z, fst (snd z), fst (snd (snd z)), epoch) })"

lemma rdeep_probe_spec:
  fixes out :: bool
  assumes grid: "D = 4*delta" and P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and W: "ws_ok ws"
  defines "z \<equiv> rdeep_probe out delta T s ua ws"
    and "answer \<equiv> tval (rdeep_probe out delta T s ua ws)"
  shows "fst answer = (4 * prefix_weight mass (points out P s) (7*delta) \<le> T)"
    "ws_ok (snd (snd answer))" "ep (snd (snd answer)) = Suc (ep ws)"
    "ttime z \<le> (SC + 6) * (T + 1) + 2"
    "\<And>u. u \<le> 2*D \<Longrightarrow>
      prefix_ball (fst (snd answer)) u = prefix_ball (points out P s) u \<and>
      prefix_weight mass (fst (snd answer)) u = prefix_weight mass (points out P s) u"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    using W by (simp_all add: ws ws_ok_def)
  note S = full_search[where out=out, OF P w0]
  note test = deep_center_search[where out=out, OF grid P w0]
  show "fst answer = (4 * prefix_weight mass (points out P s) (7*delta) \<le> T)"
    unfolding answer_def ws rdeep_probe_def prod.case tick_simps fst_conv snd_conv
    by (rule trans[OF test(1)]) (simp only: P(4))
  show "ws_ok (snd (snd answer))"
    unfolding answer_def ws rdeep_probe_def prod.case tick_simps fst_conv snd_conv ws_ok_def
    using S(5-10) by (simp add: le_imp_less_Suc)
  show "ep (snd (snd answer)) = Suc (ep ws)" by (simp add: answer_def ws rdeep_probe_def)
  show "ttime z \<le> (SC + 6) * (T + 1) + 2"
    unfolding z_def ws rdeep_probe_def prod.case tick_simps using test(2) by linarith
  show "prefix_ball (fst (snd answer)) u = prefix_ball (points out P s) u \<and>
      prefix_weight mass (fst (snd answer)) u = prefix_weight mass (points out P s) u"
    if "u \<le> 2*D" for u
    unfolding answer_def ws rdeep_probe_def prod.case tick_simps fst_conv snd_conv by (rule S(1)[OF that])
qed

text \<open>Only the search and the prefix cursor run here. Their arithmetic
  does not involve products with the number of shells on the cut grid.\<close>

definition probe_const where
  "probe_const B \<longleftrightarrow> Suc RK.K \<le> B \<and> 2^w \<le> B \<and> N \<le> B \<and>
     (\<forall>out. length (to out) \<le> B) \<and> 2*D + mag cst \<le> B \<and> Tm \<le> B"

lemma deep_probe_fits:
  assumes C: "probe_const B" and grid: "D = 4*delta" and P: "P \<subseteq> V" "T = G.vol P"
  shows "T \<le> B" "2*D \<le> B" "7*delta \<le> B"
proof -
  have "Tm \<le> B" using C by (simp add: probe_const_def)
  then show "T \<le> B" unfolding P(2)
    by (rule order.trans[OF order.trans[OF G.vol_mono[OF P(1) subset_refl] Tm]])
  show cap: "2*D \<le> B" using C by (auto simp: probe_const_def)
  have "7*delta \<le> 2*D" unfolding grid by simp
  then show "7*delta \<le> B" by (rule order.trans[OF _ cap])
qed

lemma rdeep_probe_mag:
  assumes grid: "D = 4*delta" and P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and W: "ws_ok ws" and C: "probe_const B" "wmag B ws" "Suc (ep ws) \<le> B"
  shows "tmag (rdeep_probe out delta T s ua ws) \<le> B"
    "mag (tval (rdeep_probe out delta T s ua ws)) \<le> B"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    using W by (simp_all add: ws ws_ok_def)
  have mags: "mag lab \<le> B" "mag seen \<le> B" "mag q \<le> B" "Suc t \<le> B"
    using C(2,3) by (simp_all add: ws wmag_def)
  note lim = deep_probe_fits[OF C(1) grid P(1,4)]
  have ok: "(\<lambda>v. v < N \<and> ua ! v) = (\<lambda>v. v \<in> P)" using P(3) by (auto simp: marked_def)
  interpret S: search_ram N "st out" "to out" "eid out" cst "\<lambda>v. v < N \<and> ua ! v"
      mass s "int (2*D)" t r k w ltb
    unfolding ok by (rule ram_search[OF P(1,2)])
  have sc: "S.sconst B" using C(1) mags(4) unfolding S.sconst_def probe_const_def nat_int by simp
  note result = S.rsearch_mag[OF w0 mags(1-3) sc lim(1)]
  let ?z = "tval (S.rsearch T lab seen q)"
  let ?ps = "fst (snd (snd (snd ?z)))"
  note A = side_search[OF P(1) subset_refl P(2-4) w0, of out T]
  note scan = tdeep_light_mag[OF order.trans[OF A(10) lim(1)] order.trans[OF A(13) lim(1)] lim(3,1)]
  have cap: "mag (int (2*D)) \<le> B" by (simp only: mag_int_def abs_of_nat nat_int lim(2))
  have stamp: "mag (Suc t) \<le> B" by (simp only: mag_nat_def mags(4))
  have flag: "mag (tval (tdeep_light mass ?ps delta T)) \<le> B" by simp
  have data: "mag (fst ?z) \<le> B" "mag (fst (snd ?z)) \<le> B"
      "mag (fst (snd (snd ?z))) \<le> B" "mag ?ps \<le> B"
    by (intro mag_fst_le mag_snd_le result(2))+
  show "mag (tval (rdeep_probe out delta T s ua ws)) \<le> B"
    unfolding ws rdeep_probe_def prod.case tick_simps
    by (intro pair_magI data flag stamp)
  show "tmag (rdeep_probe out delta T s ua ws) \<le> B"
    unfolding ws rdeep_probe_def prod.case
    apply (intro tbind_magI step_magI tret_magI)
    apply (unfold tick_simps)
    by (intro pair_magI data flag stamp scan result(1) cap)+
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name band_ram.rdeep_probe};
  val _ = if null (Thm_Deps.all_oracles @{thms band_ram.rdeep_probe_spec band_ram.rdeep_probe_mag})
    then () else error "Unexpected oracle in a restart search";
\<close>

end
