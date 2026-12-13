section \<open>When a partial trace fixes the wide cut\<close>
theory Batch_Prefix
  imports Batch_Reader
begin

lemma batch_end_le:
  assumes ch: "capped_pick L T G s heavy n = Some z"
  shows "block_end G z \<le> 4*G*n"
proof -
  have "block_of z < n" by (rule batch_pick_parts[OF ch]) simp
  then show ?thesis unfolding block_end_def by (rule mult_le_mono2[OF Suc_leI])
qed

context rreader
begin

text \<open>Only completed radii have to agree with the full search.
  We apply locality twice, once from a full answer to the trace,
  and once from a putative early answer back to the full search.\<close>

lemma tbatch_rank_prefix:
  fixes s :: "nat \<Rightarrow> nat"
  assumes budget: "2^e * G^2 \<le> L" and G: "0 < G"
    and start: "T < s 0 * 2^(2^Suc e)"
    and same: "\<And>i. i \<le> 4*G*n \<Longrightarrow> \<not> inc_le stop_at (int (rad i)) \<Longrightarrow> wt i = s i"
    and ch: "capped_pick L T G s (\<lambda>z. T < 4*z) n = Some z"
  shows "tval (tbatch_rank (2*T+1) stop_at) =
    (if inc_le stop_at (int (rad (block_end G z))) then None else Some (z,s (block_end G z)))"
proof -
  let ?complete = "\<lambda>j. \<not> inc_le stop_at (int (rad j))"
  let ?read = "tval (rchoose (2*T+1))"
  have stable: "wt i = s i" if "j \<le> 4*G*n" "?complete j" "i \<le> j" for i j
  proof -
    have "?complete i" using inc_le_mono[of stop_at "int (rad i)" "int (rad j)"] rad_mono[OF that(3)] that(2) by (simp; blast)
    then show ?thesis by (rule same[OF order_trans[OF that(3,1)]])
  qed
  have read: "?read = capped_pick L T G wt (\<lambda>z. T < 4*z) n" if "?complete j" for j
  proof -
    have "wt 0 = s 0" by (rule stable[of 0 0]) (use that in \<open>auto simp: inc_le_def\<close>)
    then show ?thesis by (intro batch_choice[OF budget G]) (simp only: start)
  qed
  show ?thesis
  proof (cases "?complete (block_end G z)")
    case True
    note agree = stable[OF batch_end_le[OF ch] True]
    have found: "?read = Some z"
      unfolding read[OF True] by (rule batch_pick_local[OF ch]) (rule agree[unfolded block_end_def])
    show ?thesis unfolding tbatch_rank_value by (simp only: found option.case if_not_P[OF True] agree[OF order_refl])
  next
    case False
    have cut: "inc_le stop_at (int (rad (block_end G y)))" if r: "?read = Some y" for y
    proof (rule ccontr)
      assume complete: "?complete (block_end G y)"
      note h = r[unfolded read[OF complete]]
      have "capped_pick L T G s (\<lambda>z. T < 4*z) n = Some y"
        by (rule batch_pick_local[OF h]) (rule sym, rule stable[OF batch_end_le[OF h] complete, unfolded block_end_def])
      then have "y = z" using ch by simp
      then show False using False complete by simp
    qed
    show ?thesis unfolding tbatch_rank_value using False by (cases ?read) (simp_all add: cut)
  qed
qed

end

end
