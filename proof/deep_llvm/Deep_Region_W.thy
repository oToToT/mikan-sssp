section \<open>Machine cost of a collapsed band subtree\<close>
theory Deep_Region_W
  imports Deep_Setup_W "Mikan_Deep_RAM.Deep_Region"
begin

context band_word_ram
begin

definition leaf_limit where
  "leaf_limit Q vs = (2*Q+200) * ((7*2^25) * bandL * region_mass (set vs)) + 4"

lemma deep_leaf_limit:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)"
    and b: "6 \<le> bandb" and off: "\<not> deep_enabled (set vs)" and ne: "vs \<noteq> []"
    and A: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> incoming" "call_inv edges c (set vs) incoming"
      "region_mass (set vs) + incoming < f" "bws_ok W"
  shows "ttime (rband f vs incoming W) \<le> leaf_limit Q vs"
proof -
  let ?t = "deep_calls c f (set vs) incoming"
  have leaf: "?t = Call (set vs) (min incoming (4*card (set vs))) []"
    by (cases f) (simp_all add: Let_def off)
  have cost: "real (2*Q+200) * deep_call_work c ?t + 4 = real (leaf_limit Q vs)"
    unfolding leaf_limit_def deep_call_work_def leaf
    by (simp only: call.sel off refl not_True_eq_False if_False of_nat_add of_nat_mult of_nat_numeral; simp)
  have bound: "real (ttime (rband f vs incoming W)) \<le> real (leaf_limit Q vs)"
    by (rule order_trans[OF _ deep_leaf_time[OF SQ b off ne A, of 0, unfolded cost]])
       (simp only: of_nat_le_iff; arith)
  then show ?thesis by (simp only: of_nat_le_iff)
qed

lemma wdeep_leaf_spec:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and b: "6 \<le> bandb" and off: "\<not> deep_enabled (set vs)" and ne: "vs \<noteq> []"
    and A: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> incoming" "call_inv edges c (set vs) incoming"
      "region_mass (set vs) + incoming < f" "bws_ok W" "bm B W" "tok B W (leaf_limit Q vs)"
      "wbws_rel RK.K wb_config_of W x"
  shows "wb_band TYPE('l) (vs,length vs,incoming,x) \<le> SPECT
    (emb (\<lambda>r. \<exists>W'. wb_band_rel RK.K wb_config_of vs r (solve_deep f (set vs) incoming,W') \<and>
          bws_ok W' \<and> bm B W' \<and> bep W' \<le> bep W + leaf_limit Q vs)
      (lift_acost (leaf_limit Q vs *m Kbband)))"
proof -
  note time = deep_leaf_limit[OF SQ b off ne A(1-6)]
  have tok: "tok B W (ttime (rband f vs incoming W))" using A(8) time by linarith
  note spec = wb_band_simr[OF SQ B wd bt ml A(1-7) tok A(9), unfolded simr_def]
  note mag = rband_mag[OF SQ B A(1-7) tok]
  note val = deep_leaf_value[OF SQ off A(1-6)]
  let ?out = "tval (rband f vs incoming W)"
  have ep: "bep (snd ?out) \<le> bep W + leaf_limit Q vs"
    by (rule order_trans[OF _ add_mono[OF order_refl time]]) (use mag in blast)
  show ?thesis
    apply (rule spec_postK[OF spec_moreK[OF spec time]])
    apply (rule exI[of _ "snd ?out"])
    apply (simp only: val(1)[symmetric] prod.collapse val(2) ep)
    using mag by blast
qed

lemmas wdeep_leaf_llvm =
  llvm_costed_refinement[OF wb_band_refine[to_hnr, unfolded APP_def PR_CONST_def] wdeep_leaf_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.wdeep_leaf_llvm})
  then () else error "Unexpected oracle in the refinement of a collapsed band subtree"
\<close>

end
