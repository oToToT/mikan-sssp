section \<open>Counting local rows before intersection\<close>
theory Split_Mass
  imports Clip_Set_W
begin

text \<open>A successful light cut contributes two rows. Its separator
  may be large, so its full mass is charged to the potential decrease.
  Empty rows still consume one slot.\<close>

context band_csr
begin

abbreviation "local_kids P \<equiv> node_kids (single_node P)"
abbreviation "local_outer_sets P \<equiv> map snd (node_outer (single_node P))"
abbreviation "local_pieces P A \<equiv> map (\<lambda>Z. Z \<inter> A) (local_outer_sets P)"

lemma local_containment:
  assumes "Z \<in> set (local_outer_sets P)"
  shows "Z \<subseteq> P"
proof -
  let ?tr = "deep_exact P (cap_plan P)"
  obtain i where i: "i < length (pieces cap_peel ?tr)" "Z=pieces cap_peel ?tr ! i"
    using assms unfolding single_node_def deep_band_node_def band_node.sel tagged_pieces_sets in_set_conv_nth by blast
  show ?thesis unfolding i(2) using pieces_sub[OF i(1)] by simp
qed

abbreviation "local_peel P \<equiv> B.peel_mass cap_peel P (cap_plan P)"
abbreviation "local_work P \<equiv> cap_allowance P (sorted_list_of_set P) P + local_peel P"

lemma sweep_length:
  "length (chain_rows (cap_sweep P ss R)) \<le> length ss"
  by (induction ss arbitrary: R) (auto intro: le_SucI split: if_splits band_trial.splits)

lemma chain_length:
  assumes P: "P \<subseteq> V" and R: "R \<subseteq> P" and ok: "valid_chain P R tr"
  shows "length (chain_kids P R tr) = length (chain_rows tr) + mid_z (chain_tag tr) + 1 \<and>
    length (pieces cap_peel (deep_exact R (chain_plan P R tr))) + 1 =
      2 * length (chain_kids P R tr)"
  using R ok
proof (induction tr arbitrary: R)
  case (Local_Stop X q)
  show ?case by (cases q) (simp_all add: Inner.thin_plan_def)
next
  case (Local_Cut s out A B Z tr)
  have sub: "R-A\<subseteq>P" using Local_Cut.prems(1) by blast
  have data: "s\<in>R" "cap_budget_trial P R R s = Band_Cut out A B Z" "valid_chain P (R-A) tr"
    using Local_Cut.prems(2) by simp_all
  note plan = chain_cut(2,3)[OF P Local_Cut.prems(1) data(1,2), where tr=tr]
  note rec = Local_Cut.IH[OF sub data(3)]
  show ?case unfolding plan
    by (cases out; insert rec; simp; arith)
qed

lemma local_row_count:
  assumes P: "P \<subseteq> V"
  shows "length (local_outer_sets P) \<le> 2*G.vol P+5 \<and>
    length (local_outer_sets P)+1 = 2 * length (local_kids P)"
proof -
  have fin: "finite P" using P region by (meson finite_lessThan finite_subset subset_trans)
  have size: "length (sorted_list_of_set P) \<le> G.vol P"
    by (rule thin_capacity[OF _ _ P]) (simp_all add: fin)
  note rows = order_trans[OF sweep_length[where R=P and P=P] size]
  note k = chain_length[OF P subset_refl collection_valid[OF P]]
  show ?thesis unfolding single_node_def cap_plan_def deep_band_node_def band_node.sel tagged_pieces_sets
    using k rows middle_counts(3)[of "cap_center P"] by arith
qed

lemma local_row_mass:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
  shows "sum_list (map G.vol (local_outer_sets P)) = G.vol P + local_peel P"
  unfolding single_node_def deep_band_node_def band_node.sel tagged_pieces_sets
  by (rule exact_local_mass[OF P conjunct1[OF cap_plan_post[OF P inv scale]]])

end

end
