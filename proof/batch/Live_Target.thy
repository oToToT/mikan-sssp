section \<open>Replacing the seed prefix for each surviving target\<close>
theory Live_Target
  imports Seed_Call_W
begin

locale nested_word_ram = grid_word_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm TY H m
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm and TY :: "'l::len2 itself" and H m +
  assumes seed_grid: "4*Gr.Go*Suc Gr.J2 \<le> H" "D*(4*Gr.Go*Suc Gr.J2) \<le> H" "48*Gr.L \<le> H"
begin

abbreviation "exact_targets X A \<equiv> grid_targets X Gr.tn A"
abbreviation "target_search X Z U \<equiv> grid_search X Gr.en (Z \<inter> U) U"
abbreviation "take_target Z U \<equiv> G.vol Z < 2*G.vol (Z \<inter> U)"
abbreviation "branch_debit X Z U \<equiv> if take_target Z U then visit_debit U (target_search X Z U) else 0"
abbreviation "branch_price X Z U \<equiv> if take_target Z U then seed_rate * visit_debit U (target_search X Z U) + 56 else 2"
abbreviation "visit_price X Z U \<equiv> 4*G.vol Z + ((branch_price X Z U + 0)+1)"
abbreviation "enabled X \<equiv> 2^(2*Gr.tn) \<le> G.vol X"

lemma live_target:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and U: "U \<subseteq> A"
    and M: "enabled X" and Z: "Z \<in> set (exact_targets X A)" and go: "take_target Z U"
    and old: "length a = N" "\<And>v. v \<in> set a \<Longrightarrow> v<N"
    and ua: "U = {v. v < Suc (Suc N) \<and> ua!v}" "length ua = Suc (Suc N)"
    and data: "length buf = N" "j \<le> length buf" "distinct (take j buf)" "set (take j buf) = Z \<inter> U"
  shows "vseed_rows V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm U (seed_patch buf j a) j ua (G.vol X)"
proof -
  let ?extra = "seed_patch buf j a"
  have j: "j \<le> N" using data(1,2) by simp
  have take: "take j ?extra = take j buf" using data(2) by (simp add: seed_patch_def take_append)
  have sub: "U \<subseteq> V" using X A U by blast
  have big: "G.vol X < 2^(Gr.tn+1)*G.vol Z" using grid_target_compact[OF X inv A Z] by blast
  have T: "G.vol X \<le> Tm" by (rule order_trans[OF G.vol_mono[OF X subset_refl] Tm])
  show ?thesis
  proof (rule vseed_rows.intro[OF band_ram_axioms], standard)
    show "U \<subseteq> V" by (rule sub)
    show "set (take j ?extra) \<subseteq> U" unfolding take data(4) by blast
    show "0 < G.vol X" by (rule less_le_trans[OF _ M]) simp
    show "G.vol X \<le> Tm" "G.vol X < length btab" by (rule T, rule le_less_trans[OF T table])
    have t: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
    show "G.vol X < G.vol (set (take j ?extra)) * 2^(2^Suc Gr.en)"
      unfolding take data(4) by (rule seed_deficit[OF t big go])
    show "Gr.Go \<le> 8*G.vol (set (take j ?extra))"
      unfolding take data(4) by (rule Gr.seed_shells[OF M big go])
    show "length mass = N" by (rule mass_len)
    show "length ?extra = N" using j data(1,2) old(1) by (simp add: seed_patch_def)
    show "j \<le> N" by (rule j)
    show "length ua = Suc (Suc N)" by (rule ua(2))
    show "v < N" if "v \<in> set ?extra" for v
      using that old(2) set_drop_subset[of j a] sub region unfolding seed_patch_def set_append data(4) by blast
    show "distinct (take j ?extra)" unfolding take by (rule data(3))
    show "U = {v. v < Suc (Suc N) \<and> ua!v}" by (rule ua(1))
  qed
qed

lemma search_target:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and U: "U \<subseteq> A"
    and M: "enabled X" and Z: "Z \<in> set (exact_targets X A)" and go: "take_target Z U"
    and ua: "U = {v. v < Suc (Suc N) \<and> ua!v}" "length ua = Suc (Suc N)"
    and data: "length buf = N" "j \<le> length buf" "distinct (take j buf)" "set (take j buf) = Z \<inter> U"
    and mem: "ready_wide m t ws" "usable_rows rows"
    and fit: "t+8*branch_debit X Z U+2 < max_snat LENGTH('l)"
  shows "wfind_cut TYPE('l) (seed_cfg (G.vol X)) (G.vol U) (G.vol (Z \<inter> U)) ua buf j rows ws \<le>
    SPECT (emb (found_cut m (t+8*branch_debit X Z U+2) U (Z \<inter> U) (target_search X Z U))
      (lift_acost (branch_price X Z U *m Kseed_view)))"
proof -
  obtain a h where old: "rows = installed_rows a h" "length a = N" "h \<le> N" "\<And>v. v \<in> set a \<Longrightarrow> v<N"
    using mem(2) unfolding usable_rows_def by blast
  interpret J: vseed_rows V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm U "seed_patch buf j a" j ua "G.vol X"
    by (rule live_target[OF X inv A U M Z go old(2,4) ua data], assumption)
  have s: "J.seed_ids = Z \<inter> U" using data(2,4) by (simp add: seed_patch_def take_append)
  have q: "J.full = target_search X Z U" by (simp only: s L_band)
  have C: "J.vseed_const H m" unfolding J.vseed_const_def by (intro conjI bounds allI depth seed_grid)
  have bound: "t+8*visit_debit U J.full+2 < max_snat LENGTH('l)"
    using fit by (simp only: q if_P[OF go])
  note call = J.find_cut[OF mem(1) C old(2-4) data(2) refl word(1) bound, unfolded s L_band]
  show ?thesis unfolding old(1) if_P[OF go] L_band by (rule call, assumption)
qed

end
end
