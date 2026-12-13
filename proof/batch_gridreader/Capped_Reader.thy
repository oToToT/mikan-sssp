section \<open>Which blocks need a separate growth test?\<close>
theory Capped_Reader
  imports "Mikan_Batch_Capped.Capped_Local" "Mikan_Batch_Gridwords.Separate_Grids_W" "Mikan_Batch_LLVM.Batch_Reader_W"
begin

text \<open>The wide reader already checks the deficit condition. The seed
  mass also implies the doubling cap. In the proof of batch_cap_free it
  suffices to bound the product of depth and width. The earlier bound
  with the square of the width need not hold for the wider grid.\<close>

lemma grid_wide_cap:
  fixes s :: "nat \<Rightarrow> nat"
  assumes budget: "2^e * G \<le> L" and G: "0 < G"
    and mono: "\<And>i j. i \<le> j \<Longrightarrow> s i \<le> s j"
    and start: "T < s 0 * 2^(2^Suc e)"
  shows "capped_block L T G s k = dy_block L T G s k"
proof -
  let ?y = "s (4*G*Suc k)" and ?x = "s (4*G*k)"
  have ty: "T < ?y * 2^(2^Suc e)" by (rule less_le_trans[OF start mult_le_mono1[OF mono]]) simp
  have y: "0 < ?y" using ty by (cases ?y) simp_all
  have d: "bits (T div ?y) \<le> 2^Suc e"
    by (rule bits_le_of_less) (use ty y in \<open>simp add: div_less_iff_less_mult mult_ac\<close>)
  have scale: "deficit T ?y * G \<le> 2^Suc e * G"
    by (rule mult_le_mono1) (use d in \<open>simp add: deficit_def\<close>)
  also have "\<dots> \<le> 12*L" using budget by (simp only: power_Suc mult.assoc; arith)
  finally have "?x * (deficit T ?y * G) div (12*L) \<le> ?x * (12*L) div (12*L)"
    by (intro div_le_mono mult_le_mono2)
  also have "\<dots> \<le> ?x" by (cases "L=0") simp_all
  finally show ?thesis unfolding capped_block_def dy_block_def by arith
qed

context rreader
begin

lemma grid_wide_choice:
  assumes budget: "2^e * G \<le> L" and G: "0 < G" and start: "T < wt 0 * 2^(2^Suc e)"
  shows "tval (rchoose (2*T+1)) = capped_pick L T G wt (\<lambda>z. T < 4*z) n"
  unfolding rchoose_spec(1) guarded_choice_def capped_pick_def
  by (simp only: batch_heavy_test grid_wide_cap[where s="\<lambda>j. wt j", OF budget G wt_mono start])

lemma grid_wide_rank_prefix:
  fixes s :: "nat \<Rightarrow> nat"
  assumes budget: "2^e * G \<le> L" and G: "0 < G"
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
    then show ?thesis by (intro grid_wide_choice[OF budget G]) (simp only: start)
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

context separate_grids
begin

lemma wide_growth: "tau * G1 \<le> L"
proof -
  have "tau \<le> G1" using depth(1) by arith
  then have "tau * G1 \<le> G1 * G1" by (rule mult_le_mono1)
  then show ?thesis by (simp only: power2_eq_square[symmetric] balances)
qed

lemma wide_rank_spec:
  fixes s :: "nat \<Rightarrow> nat"
  assumes table: "\<And>t. t \<le> M \<Longrightarrow> bt!t = bits t"
    and start: "M < s 0 * 2^(2^Suc e)"
    and same: "\<And>i. i \<le> 4*G1*J1 \<Longrightarrow> \<not> inc_le stop_at (int (grid D (4*G1*J1) i)) \<Longrightarrow>
       prefix_weight mass ps (grid D (4*G1*J1) i) = s i"
    and ch: "capped_pick L M G1 s (\<lambda>z. M < 4*z) J1 = Some z"
  shows "tval (rreader.tbatch_rank mass ps bt L M G1 J1 D (4*G1*J1) (2*M+1) stop_at) =
    (if inc_le stop_at (int (grid D (4*G1*J1) (block_end G1 z))) then None else Some (z,s (block_end G1 z)))"
proof -
  interpret R: rreader mass ps bt L M G1 J1 D "4*G1*J1" "D div (4*J1)"
    by unfold_locales (rule table)
  show ?thesis unfolding grid_def
    by (rule R.grid_wide_rank_prefix[OF wide_growth _ start same[unfolded grid_def] ch]) simp
qed

end

text \<open>For the local grid, check the cap explicitly. A rejected
  block must contain a new record. This pays for moving the block
  cursor even when many shells are empty.\<close>

context rreader
begin

abbreviation "cap_index k \<equiv> 4*G*k"
abbreviation "cap_heavy k \<equiv> (T+7) div 8 \<le> wt (cap_index (Suc k))"
abbreviation "cap_accept k \<equiv> cap_heavy k \<or> capped_block L T G wt k"
abbreviation "cap_find k \<equiv> List.find (\<lambda>j. cap_accept j) [k..<n]"
abbreviation "cap_start k \<equiv> (k,ct (cap_index k),wt (cap_index k),False)"
abbreviation "cap_found k \<equiv> (k,ct (cap_index (Suc k)),wt (cap_index (Suc k)),True)"
abbreviation "cap_result k \<equiv> (case cap_find k of None \<Rightarrow> cap_start n | Some j \<Rightarrow> cap_found j)"

lemma cap_skip:
  assumes fail: "\<not> cap_accept k"
  shows "ct (cap_index k) < ct (cap_index (Suc k))"
proof -
  have "wt (cap_index k) < wt (cap_index (Suc k))"
    using fail unfolding capped_block_def dy_block_def by arith
  then show ?thesis by (rule grow_ct) simp
qed

lemma cap_choice_rule:
  "local_pick L T G wt n = (case cap_find 0 of None \<Rightarrow> None
     | Some k \<Rightarrow> if cap_heavy k then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (dy_shell L T wt) [4*G*k+G..<4*G*k+3*G]))"
proof (cases "cap_find 0")
  case None then show ?thesis by (simp add: capped_pick_def)
next
  case (Some k)
  have hit: "cap_accept k" using Some by (auto simp: find_Some_iff)
  show ?thesis
  proof (cases "cap_heavy k")
    case True
    then show ?thesis by (simp add: capped_pick_def Some True del: mult_Suc_right)
  next
    case False
    have dy: "dy_block L T G wt k" using hit False unfolding capped_block_def by blast
    have same: "List.find (band_cut_test L T G wt) [4*G*k+G..<4*G*k+3*G] =
        List.find (dy_shell L T wt) [4*G*k+G..<4*G*k+3*G]"
    proof (rule find_cong)
      fix i assume "i \<in> set [4*G*k+G..<4*G*k+3*G]"
      then have i: "4*G*k+G \<le> i" "i < 4*G*k+3*G" by simp_all
      show "band_cut_test L T G wt i = dy_shell L T wt i"
        by (rule light_block_cut[OF _ dy i]) (rule wt_mono)
    qed simp
    show ?thesis by (simp add: capped_pick_def Some same del: mult_Suc_right)
  qed
qed

end

end
