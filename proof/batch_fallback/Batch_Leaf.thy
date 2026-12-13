section \<open>Delegating a small region to the band solver\<close>
theory Batch_Leaf
  imports "Mikan_Batch_Clock.Clock_Split"
begin

context band_word_ram
begin

abbreviation "batches \<equiv> deep_regions sorted_list_of_set
    (trial_region N (st True) (to True) (eid True) cst) batch_enabled bsolve
    (batch_shape_at c) Bs.rows.combine"

sublocale J: deep_region_solver V masses bandL N "st True" "to True" "eid True"
  "st False" "to False" "eid False" cst edges c "band_shape_at c" batch_enabled "batch_shape_at c"
  by (rule deep_region_solver.intro[OF Bs.band_region_solver_axioms],
      rule deep_region_solver_axioms.intro, rule batch_shape_at_post[OF low])

lemma batches_answer:
  assumes X: "X \<subseteq> V" and d: "1 \<le> incoming" "call_inv edges c X incoming"
    and fuel: "region_mass X + incoming < f"
  shows "region_answer edges c X (sorted_list_of_set X) (batches f X incoming)"
  by (rule J.deep_region_answer[OF X d]) (simp only: recursion.vol_def[OF band_recursion] fuel)

lemma batches_root: "batches (Suc (volume+4*N)) V (4*N) = batch_solve c"
  by (simp only: cl)

lemma batches_leaf:
  assumes small: "\<not>batch_enabled X" and X: "X \<subseteq> V" and fuel: "0 < f"
  shows "batches f X incoming = bsolve f X incoming"
proof -
  have fin: "finite X" using X by (auto intro: finite_subset)
  show ?thesis
    by (cases f) (use small fuel fin in \<open>simp_all add: Let_def\<close>)
qed

lemma leaf_budget:
  assumes SQ: "SHw \<le> 1270 * Suc (floor_sqrt bandL)"
    and vs: "sorted_wrt (<) vs" "set vs \<subseteq> V" and small: "\<not>batch_enabled (set vs)"
    and inv: "1 \<le> incoming" "call_inv edges c (set vs) incoming"
    and fuel: "region_mass (set vs) + incoming < f" and W: "bws_ok W"
  defines "T \<equiv> rband f vs incoming W"
  shows "fst (tval T) = batches f (set vs) incoming"
    "bws_ok (snd (tval T))"
    "ttime T + 8 * region_mass (set vs) + 64 \<le> run_ticks f (set vs) incoming"
proof -
  let ?X = "set vs"
  note r = rband_spec[OF SQ vs inv fuel W, folded T_def]
  show "fst (tval T) = batches f ?X incoming" "bws_ok (snd (tval T))"
    using r batches_leaf[OF small vs(2), where f=f and incoming=incoming] fuel by auto
  have bound: "4096 * ntsum nwork (band_calls c f ?X incoming) + 256 \<le> run_ticks f ?X incoming"
  proof (cases "?X={}")
    case True then show ?thesis by (simp add: run_ticks_empty ntsum_empty)
  next
    case False then show ?thesis by (rule fallback_room[OF small vs(2) _ inv(2,1)])
  qed
  have num: "(2::nat) * 1270 + 200 = 2740" by simp
  show "ttime T + 8 * region_mass ?X + 64 \<le> run_ticks f ?X incoming"
    using conjunct2[OF conjunct2[OF r]] bound unfolding num by linarith
qed


abbreviation "leaf_ticks f X incoming \<equiv> run_ticks f X incoming - (8 * region_mass X + 64)"

lemma batch_fallback:
  assumes SQ: "SHw \<le> 1270 * Suc (floor_sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and vs: "sorted_wrt (<) vs" "set vs \<subseteq> V" and small: "\<not>batch_enabled (set vs)"
    and inv: "1 \<le> incoming" "call_inv edges c (set vs) incoming"
    and fuel: "region_mass (set vs) + incoming < f"
    and mem: "merge_memory RK.K wb_config_of B p x"
    and room: "merge_room B p (run_ticks f (set vs) incoming)"
  defines "q \<equiv> p + run_ticks f (set vs) incoming"
  shows "wb_band TYPE('l) (vs,length vs,incoming,x) \<le> SPECT
    (emb (\<lambda>r. fst r = vs \<and> merge_result RK.K wb_config_of B q (batches f (set vs) incoming) (snd r))
      (lift_acost (leaf_ticks f (set vs) incoming *m Kbband)))"
proof -
  obtain W where w0: "bws_ok W" "bm B W" "bep W \<le> p" "wbws_rel RK.K wb_config_of W x"
    using mem unfolding merge_memory_def by blast
  let ?run = "rband f vs incoming W"
  note T = leaf_budget[OF SQ vs small inv fuel w0(1)]
  have cost: "ttime ?run \<le> leaf_ticks f (set vs) incoming" using T(3) by linarith
  have tok: "tok B W (ttime ?run)" using room T(3) w0(3) by linarith
  note spec = wb_band_simr[OF SQ B wd bt ml vs inv fuel w0(1,2) tok w0(4), unfolded simr_def]
  note mag = rband_mag[OF SQ B vs inv fuel w0(1,2) tok]
  have ep: "bep (snd (tval ?run)) \<le> q" using T(3) w0(3) conjunct2[OF conjunct2[OF mag]] unfolding q_def by linarith
  show ?thesis
    apply (rule spec_postK[OF spec_moreK[OF spec cost]])
    unfolding wb_band_rel_def
    apply (rule conjI, blast)
    apply (rule finish_post[OF _ T(2) conjunct1[OF conjunct2[OF mag]] ep])
    by (simp only: T(1)[symmetric] prod.collapse)
qed

lemmas batch_fallback_llvm = llvm_costed_refinement[OF
    wb_band_refine[to_hnr, unfolded APP_def PR_CONST_def] batch_fallback]

end
end
