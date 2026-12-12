section \<open>Records at a proposed center\<close>
theory Deep_Records
  imports Deep_Grid
begin

context band_ram
begin

lemma rdeep_probe_records:
  fixes out :: bool and delta :: nat
  assumes P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and W: "ws_ok ws"
  defines "ps \<equiv> fst (snd (tval (rdeep_probe out delta T s ua ws)))"
  shows "distinct (map snd ps)" "\<forall>v\<in>set (map snd ps). v < N"
    "length ps \<le> T" "vol_pts mass ps \<le> T" "set (map snd ps) \<subseteq> P"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    using W by (simp_all add: ws ws_ok_def)
  note S = full_search[where out=out, OF P w0]
  note A = side_search[OF P(1) subset_refl P(2-4) w0, of out T]
  show "distinct (map snd ps)" "\<forall>v\<in>set (map snd ps). v < N"
    "length ps \<le> T" "vol_pts mass ps \<le> T" "set (map snd ps) \<subseteq> P"
    unfolding ps_def ws rdeep_probe_def prod.case tick_simps fst_conv snd_conv
    by (intro S(2-4) A(12,13))+
qed

end

context band_word_ram
begin

text \<open>For the shell scans, replacing \<open>d div 64\<close> by \<open>d div 32\<close>
  increases the grid spacing to at most twice the old value plus one.
  The existing bound also covers the grid denominator itself.\<close>

lemma deep_grid_const:
  assumes d: "2 \<le> d" "d \<le> 4*N" and C: "BC B"
  shows "band_ram.bconst bL N to cl (d div 32) d bb r k w Tm (4*B)"
proof -
  interpret Old: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF d])
  interpret R: band_ram V ms bL N st to eid cl edges c "d div 32" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule deep_ram_at[OF d order_refl]) simp
  have old: "Old.bconst B" using C d by (simp add: BC_def)
  let ?g = "4 * Old.B.bG * Suc Old.B.bN"
  have rem: "d mod 64 < 64" by simp
  have grid: "d div 32 \<le> 2 * (d div 64) + 1"
    using rem div_mult_mod_eq[of d 64] div_times_less_eq_dividend[of d 32] by linarith
  have mult: "(d div 32) * ?g \<le> (2 * (d div 64) + 1) * ?g"
    by (rule mult_le_mono1[OF grid])
  have den: "?g \<le> B" "(d div 64) * ?g + Old.B.lw \<le> B"
    using old unfolding Old.bconst_def by blast+
  have small: "d \<le> B" by (rule Old.bconst_facts(4)[OF old])
  have cap: "2 * (d div 32) \<le> d" using div_times_less_eq_dividend[of d 32] by linarith
  have width: "R.B.lw \<le> d div 32" unfolding R.B.lw_def by simp
  have prod: "(d div 32) * ?g + R.B.lw \<le> 4*B"
    using mult[unfolded distrib_right mult.assoc] den width cap small by linarith
  have up: "x \<le> B \<Longrightarrow> x \<le> 4*B" for x :: nat by linarith
  have sz: "\<forall>out. length (to out) \<le> 4*B" using old unfolding Old.bconst_def by (blast intro: up)
  show ?thesis unfolding R.bconst_def
    using old[unfolded Old.bconst_def] cap small
    by (intro conjI prod sz; (assumption | linarith))
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.rdeep_probe_records band_word_ram.deep_grid_const})
  then () else error "Unexpected oracle in the record bounds"
\<close>

end
