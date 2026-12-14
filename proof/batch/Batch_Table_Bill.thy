section \<open>Charging the table to the exact and padded frontiers\<close>
theory Batch_Table_Bill
  imports Batch_Table_W
begin

context grid_word_ram
begin

definition division_rows where
  "division_rows X t A rs \<longleftrightarrow> valid_rows rs \<and> map set (exact_part rs) = grid_exact X t A \<and>
    pair_fields rs = grid_kids X t A"

lemma table_targets:
  assumes rs: "division_rows X t A rs"
  shows "map set (chosen_lists (G.vol X) (2^t) rs) = grid_targets X t A"
  using chosen_sets[of "G.vol X" "t" rs] rs unfolding division_rows_def grid_targets_def by simp

lemma exact_total:
  assumes rs: "division_rows X t A rs" and A: "A \<subseteq> V"
  shows "row_volume (exact_part rs) = G.vol A"
proof -
  have eq: "map set (exact_part rs) = grid_exact X t A" using rs unfolding division_rows_def by blast
  have "row_volume (exact_part rs) = sum_list (map G.vol (map set (exact_part rs)))" by (simp add: comp_def)
  also have "\<dots> = G.vol A" unfolding eq G.vol_def by (rule exact_partition_mass[OF G.finite_sub[OF A]])
  finally show ?thesis .
qed

lemma slot_count:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and rs: "division_rows X t A rs"
  shows "length rs \<le> 4*G.vol A + 1"
proof -
  have eq: "pair_fields rs = grid_kids X t A" using rs unfolding division_rows_def by blast
  have len: "length (grid_kids X t A) = length rs" unfolding eq[symmetric] by simp
  note card = cap_child_count[where depth_bits="t", OF X inv A,
    unfolded len]
  show ?thesis using card unfolding vacant_def by (cases "A={}"; simp; arith)
qed

lemma pad_total:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and rs: "division_rows X t A rs"
  shows "row_volume (pad_part rs) \<le> 2 * G.vol A"
proof -
  let ?tree = "cap_tree X t A"
  have AV: "A \<subseteq> V" using A X by blast
  have ai: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  interpret C: residual_division X G.vol "t" "cap_skin" E c
    "directed_balls.compact_at (walk_radius E c X) D" "cap_children"
    by (rule cap_residual_contract[OF X inv])
  have eq: "map fst (grid_kids X t A) = map fst (frontier ?tree)"
    using cap_flat_post[where X=X and depth_bits="t" and k="8*t", OF AV ai]
    unfolding C.divide_residual_def by blast
  have pairs: "pair_fields rs = grid_kids X t A" using rs unfolding division_rows_def by blast
  have "row_volume (pad_part rs) = sum_list (map G.vol (map fst (pair_fields rs)))" by (simp add: comp_def)
  also have "\<dots> = frontier_mass G.vol ?tree" unfolding pairs eq frontier_mass_def by simp
  also have "\<dots> \<le> 2 * G.vol A" using cap_residual_mass[where depth_bits="t", OF X inv A] by linarith
  finally show ?thesis .
qed

lemma table_units:
  assumes valid: "valid_rows rs"
  shows "table_limit rs \<le> 4*row_volume (exact_part rs) + 2*row_volume (pad_part rs) + 19*length rs + 2"
  using valid
proof (induction rs)
  case Nil then show ?case by simp
next
  case (Cons r0 rs)
  have cap: "length vs \<le> G.vol (set vs)" if "vs \<in> set (exact_part (r0#rs)) \<union> set (pad_part (r0#rs))" for vs
    by (rule thin_capacity[OF _ refl]) (use that Cons.prems in \<open>auto simp only: valid_rows_def\<close>)+
  note x = cap[of "fst r0"] and y = cap[of "fst (snd r0)"]
  have x': "length (fst r0) \<le> G.vol (set (fst r0))" by (rule x) simp
  have y': "length (fst (snd r0)) \<le> G.vol (set (fst (snd r0)))" by (rule y) simp
  have ok: "valid_rows rs" using Cons.prems unfolding valid_rows_def by auto
  show ?case unfolding list.map length_Cons sum_list.Cons comp_apply using Cons.IH[OF ok, unfolded comp_apply] x' y' by arith
qed

theorem table_payment:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and rs: "division_rows X t A rs"
  shows "table_limit rs \<le> 84*G.vol A+21"
proof -
  have ok: "valid_rows rs" using rs unfolding division_rows_def by blast
  note x = exact_total[OF rs subset_trans[OF A X]]
  show ?thesis using table_units[OF ok, unfolded x] pad_total[OF X inv A rs] slot_count[OF X inv A rs] by arith
qed

end

context grid_word_ram
begin

abbreviation "test_mass X t A \<equiv> sum_list (map G.vol (grid_targets X t A))"
abbreviation "target_rows X t rs \<equiv> chosen_lists (G.vol X) (2^t) rs"
abbreviation "filled_table X t rs \<equiv> exact_cells (length rs) (target_rows X t rs)"

lemma supplied_targets:
  assumes rs: "division_rows X t A rs"
  shows "exact_table (grid_targets X t A) (filled_table X t rs)"
    "selection (length rs) (target_rows X t rs) = (length (grid_targets X t A),test_mass X t A,filled_table X t rs)"
proof -
  note eq = table_targets[OF rs]
  show "exact_table (grid_targets X t A) (filled_table X t rs)" unfolding eq[symmetric]
    by (rule chosen_table) (use rs in \<open>simp add: division_rows_def\<close>)
  show "selection (length rs) (target_rows X t rs) = (length (grid_targets X t A),test_mass X t A,filled_table X t rs)"
    unfolding eq[symmetric] by (simp add: comp_def)
qed

theorem batch_table_credits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and rows: "rows_match rs rows" and rs: "division_rows X t A rs"
    and m: "length mass = N" and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)"
  shows "wtable TYPE('l) mass (G.vol X) (2^t) (length rs) rows \<le>
    SPECT (emb (\<lambda>x. x = (rows,length (grid_targets X t A),test_mass X t A,filled_table X t rs))
      (lift_acost ((84*G.vol A + 21) *m Kchoose)))"
proof -
  note AV = subset_trans[OF A X]
  have T: "G.vol A \<le> Tm" using G.vol_mono[OF AV subset_refl] Tm by arith
  have width: "8*G.vol A + 4 \<le> B" using bconst_T[OF C T] by (simp only: algebra_simps; linarith)
  have size: "2 * length rs < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    using slot_count[OF X inv A rs] width fit by arith+
  have total: "row_volume (exact_part rs) \<le> B" unfolding exact_total[OF rs AV] using width by arith
  have ok: "valid_rows rs" using rs unfolding division_rows_def by blast
  have pos: "0 < (2::nat)^t" by simp
  note call = table_bound[where M="G.vol X", OF rows ok m C fit size(2) pos size(1) total,
    unfolded supplied_targets(2)[OF rs]]
  show ?thesis by (rule spec_moreK[OF call table_payment[OF X inv A rs]])
qed

lemmas wtable_volume_llvm =
  llvm_costed_refinement[OF wtable_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] batch_table_credits]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms grid_word_ram.wtable_volume_llvm grid_word_ram.supplied_targets wfR2_Kchoose})
  then () else error "Unexpected oracle in the exact target table"
\<close>
end
