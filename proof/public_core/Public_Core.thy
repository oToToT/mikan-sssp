section \<open>Time for all steps on the reachable component\<close>
theory Public_Core
  imports "Mikan_Public_Algorithm.Public_Algorithm_W" "Mikan_Public_Input.Public_Input"
begin
hide_const (open) Correctness.cost

definition Kcore :: "(char list,nat) acost" where
  "Kcore = Kcompact + (3 *m Kcr + (3 *m Kpub_weight +
     (3 *m Kpub_vol + (Kpub_arcs + 5 *m Kpub_cert))))"

lemma core_parts:
  "Kcompact \<le> Kcore" "3 *m Kcr \<le> Kcore" "3 *m Kpub_weight \<le> Kcore"
  "3 *m Kpub_vol \<le> Kcore" "Kpub_arcs \<le> Kcore" "5 *m Kpub_cert \<le> Kcore"
  unfolding Kcore_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kcore: "wfR2 Kcore"
  unfolding Kcore_def by (simp add: wfR2_Kcompact wfR2_Kcr wfR2_Kpub_weight wfR2_Kpub_vol
    wfR2_Kpub_arcs wfR2_Kpub_cert wfR2_costmult)

lemma public_room:
  fixes N n M m Y v e Z :: nat
  assumes "N \<le> n" "M \<le> m" "v \<le> N + 2 * M" "e + 8 * (n + m + Y + 8) < Z"
  shows "v < Z" "Y < Z"
  using assms unfolding distrib_left by linarith+

locale public_graph = unbounded_compaction n A s ns for n A s ns +
  fixes TY :: "'l::len2 itself"
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l)"
begin

sublocale M: scale_machine rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
    "Suc (mag A)" TY by (rule public_machine[OF fit])

abbreviation "rM \<equiv> length C"
abbreviation "assembly \<equiv> (tails C,targets C,weights C,P.input_row True,P.input_row False,rraw)"
abbreviation "cert \<equiv> tcert rN rH P.H.input"

lemma dimensions:
  "rN+1 < max_snat LENGTH('l)" "2 * rM + 1 < max_snat LENGTH('l)"
  "rM < max_snat LENGTH('l)" "P.volume < max_snat LENGTH('l)" "mag A < max_snat LENGTH('l)"
proof -
  have m: "rM \<le> length A" using compact_arc_count by simp
  note room = fit[unfolded public_max_def]
  show "rN+1 < max_snat LENGTH('l)" using M.fits(6) by arith
  show "2 * rM + 1 < max_snat LENGTH('l)" using M.fits(2)[unfolded length_map] by arith
  show "rM < max_snat LENGTH('l)" by (rule M.fits(5)[unfolded length_map])
  show "P.volume < max_snat LENGTH('l)" "mag A < max_snat LENGTH('l)"
    by (rule public_room[OF compact_vertex_count m vol_le[unfolded rvol] room])+
qed

lemma cert_exact:
  "length P.H.input = rM"
  "\<exists>sn. tval cert = (P.H.G.saved,sn,P.representatives)"
  "ttime cert \<le> 2*rN + 3*rH + 11*rM + 4"
proof -
  note E = tarcs_csr_exact[OF P.H.rows full_rows(2)[symmetric]]
  show size: "length P.H.input = rM" using E(3) unfolding E(1) .
  have ends: "\<forall>(u,v,z)\<in>set P.H.input. u<rN \<and> v<rN" using P.H.G.arcs by blast
  note t = tcert[OF ends P.npos, of rH]
  have scan: "row_certificate rH rH P.H.input = (fst (row_certificate rH rH P.H.input),rT)" by simp
  have sv: "fst (tval cert) = P.H.G.saved" unfolding P.H.G.saved_def t(1)
    by (rule row_certificate_exact(2)[OF order_refl scan])
  have eq: "snd (snd (tval cert)) = P.representatives"
    by (rule nth_equalityI) (use t(2,3) in auto)
  show "\<exists>sn. tval cert = (P.H.G.saved,sn,P.representatives)"
    by (rule exI[of _ "fst (snd (tval cert))"]) (simp only: sv[symmetric] eq[symmetric] prod.collapse)
  show "ttime cert \<le> 2*rN + 3*rH + 11*rM + 4" by (rule t(4)[unfolded size])
qed

lemma rows_exact:
  "tval (tpub_rows_full C rN) = assembly"
  "ttime (tpub_rows_full C rN) \<le> 10*rN + 34*rM + 20"
proof -
  have ends: "\<And>i. i < length (tails C) \<Longrightarrow> tails C ! i < rN"
    "\<And>i. i < length (targets C) \<Longrightarrow> targets C ! i < rN" using compact_ends by auto
  note f = trows[OF ends(1), simplified, of "targets C"]
  note b = trows[OF ends(2), simplified, of "tails C"]
  have e: "tval (trows rN (tails C) (targets C)) = P.input_row True"
          "tval (trows rN (targets C) (tails C)) = P.input_row False"
    by (simp_all add: f(1) b(1) row_heads_def row_offsets_def row_ids_def)
  show "tval (tpub_rows_full C rN) = assembly"
    unfolding tpub_rows_full_exact(1) e by simp
  show "ttime (tpub_rows_full C rN) \<le> 10*rN + 34*rM + 20"
    unfolding tpub_rows_full_exact(2) e tpub_proj_exact(2)
    using f(2) b(2) by (simp add: tmap_eq full_rows(1); linarith)
qed

lemma certificate_bound:
  "wpub_certificate TYPE('l) rN rM (rst True) (rto True) rraw \<le>
    SPECT (emb (\<lambda>r. r=(P.H.G.saved,P.representatives)) (lift_acost ((8*rN + 15*rM + 11) *m Kcore)))"
proof -
  have ends: "\<forall>(u,v,z)\<in>set P.H.input. u<rN \<and> v<rN" using P.H.G.arcs by blast
  obtain sn where es: "tval cert = (P.H.G.saved,sn,P.representatives)" using cert_exact(2) by blast
  note exact = tarcs_csr_exact[OF P.H.rows full_rows(2)[symmetric]]
  note A = simr_mono[OF wpub_arcs_simr[OF P.H.rows full_rows(2)[symmetric] M.fits(4) dimensions(3)]
    core_parts(5), unfolded simr_def exact(1,2)]
  note B = spec_weaken[OF level_bits[OF M.fits(4,8)]
    costmult_mono_right[OF acost_le_trans_nat[OF compact_parts(2) core_parts(1)]]]
  note ADD = spec_weaken[OF compact_add costmult_mono_right[OF core_parts(1)]]
  note C = simr_mono[OF wpub_cert_simr[OF cert_exact(1)[symmetric] dimensions(3) M.scale_shifts(4) P.npos ends]
    core_parts(6), unfolded simr_def es]
  show ?thesis unfolding wpub_certificate_def mop_free_def nres_bind_left_identity
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF B], hypsubst)
     apply (rule spec_assertK, simp add: M.scale_shifts(3))
     apply (rule spec_bindK[OF ADD], hypsubst, simp only: Suc_eq_plus1[symmetric])
     apply (rule spec_bindK[OF C], hypsubst, simp only: prod.case)
     apply (rule spec_retK[where n=0], rule refl)
    using bits_le[of rN] cert_exact(3) by arith
qed

lemma consume_bound:
  "wpub_consume TYPE('l) rN rM rW P.H.G.saved
     (rN,rM,P.volume,P.source_rows,weights C,tails C,targets C) rraw P.representatives \<le>
    SPECT (emb M.compact_answer (lift_acost (compact_cost rN rM P.volume rW P.round_count *m Kcore)))"
  unfolding wpub_consume_def prod.case mop_free_def nres_bind_left_identity
    f_nres_bind_right_identity nres_bind_right_identity
  by (rule spec_weaken[OF M.compact_bound[unfolded original_weights length_map]
      costmult_mono_right[OF core_parts(1)]])

abbreviation "core_cost \<equiv> compact_cost rN rM P.volume rW P.round_count + 23*rN + 52*rM + 35"

theorem core_bound:
  "wpub_core TYPE('l) rN rM C \<le>
    SPECT (emb (\<lambda>z. \<exists>r. grid_core_answer C rN edgeweight = Some r \<and> wpub_finish_rel rN z r)
     (lift_acost (core_cost *m Kcore)))"
proof -
  have rows: "simr (=) (3 *m Kcr) (tpub_rows_full C rN) (wpub_rows_ready TYPE('l) rN rM C)"
    by (rule wpub_rows_ready_simr[OF dimensions(1) refl dimensions(2)]) (use compact_ends in auto)
  have w: "simr (=) (3 *m Kpub_weight) (tweight C) (wpub_weight TYPE('l) rM (weights C))"
  proof (rule wpub_weight_simr[OF refl dimensions(3)])
    fix z assume "z\<in>set (weights C)"
    then have "mag (-z) \<le> mag A" using compact_mag(1)[unfolded mag_list_le] by auto
    then show "-z \<in> sints LENGTH('l)" by (rule scale_mag_fits[OF _ dimensions(5)])
  qed
  let ?V = "tvol rN (rst True) (rst False)"
  have a: "map (wpub_mass (rst True) (rst False)) [0..<rN] = P.masses"
    unfolding P.masses_def by (rule map_cong[OF refl]) (simp add: wpub_mass_def deg_def out_edges_def)
  have e: "tval ?V = (P.masses,P.volume)"
    by (simp only: tpub_vol_array a P.mass_sum)
  note V = wpub_vol_simr[where sf="rst True" and sb="rst False",
    OF M.fits(4) P.csr(2) P.csr(2) P.csr(1) P.csr(1), unfolded e snd_conv, OF dimensions(4)]
  note R = simr_mono[OF rows core_parts(2), unfolded simr_def rows_exact(1)]
  note W = simr_mono[OF w core_parts(3), unfolded simr_def tweight_eq tick_simps]
  note U = simr_mono[OF V core_parts(4), unfolded simr_def tpub_vol_time e]
  show ?thesis unfolding wpub_core_def core_as_rows
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF R], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF W], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF certificate_bound], hypsubst, simp only: prod.case)
     apply (rule consume_bound[unfolded M.compact_answer_def[abs_def]])
    using rows_exact(2) by arith
qed

lemmas core_llvm = llvm_costed_refinement[OF
  wpub_core_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] core_bound]

end

end
