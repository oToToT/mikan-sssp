section \<open>Decisions on a partial trace\<close>
theory Nested_Prefix
  imports Nested_Seed
begin

lemma nested_pick_parts:
  assumes ch: "nested_pick L T G g s heavy n = Some z"
  obtains k where "List.find (\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block (2*L) T G s k) [0..<n] = Some k"
    "block_of z = k" "k < n"
    "(if heavy (s (4*G*Suc k)) then Some (Heavy_Block k) else
       map_option (Light_Cut k) (List.find (band_cut_test L T g s) [4*G*k+G..<4*G*k+3*G])) = Some z"
proof -
  let ?p = "\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block (2*L) T G s k"
  obtain k where fk: "List.find ?p [0..<n] = Some k"
    and rest: "(if heavy (s (4*G*Suc k)) then Some (Heavy_Block k)
      else map_option (Light_Cut k) (List.find (band_cut_test L T g s) [4*G*k+G..<4*G*k+3*G])) = Some z"
    using ch unfolding nested_pick_def by (cases "List.find ?p [0..<n]") auto
  have kn: "k < n" using fk by (auto simp: find_Some_iff)
  have bk: "block_of z = k" using rest by (auto simp: block_of_def split: if_splits)
  show ?thesis by (rule that[OF fk bk kn rest])
qed

lemma nested_end_le:
  assumes ch: "nested_pick L T G g s heavy n = Some z"
  shows "block_end G z \<le> 4*G*n"
proof -
  have "block_of z < n" by (rule nested_pick_parts[OF ch]) simp
  then show ?thesis unfolding block_end_def by (rule mult_le_mono2[OF Suc_leI])
qed

lemma nested_pick_local:
  assumes g: "g \<le> G" and ch: "nested_pick L T G g s heavy n = Some z"
    and same: "\<And>j. j \<le> block_end G z \<Longrightarrow> s' j = s j"
  shows "nested_pick L T G g s' heavy n = Some z"
proof -
  let ?p = "\<lambda>s k. heavy (s (4*G*Suc k)) \<or> capped_block (2*L) T G s k"
  obtain k where fk: "List.find (?p s) [0..<n] = Some k" and bk: "block_of z = k" and "k < n"
    and rest: "(if heavy (s (4*G*Suc k)) then Some (Heavy_Block k)
      else map_option (Light_Cut k) (List.find (band_cut_test L T g s) [4*G*k+G..<4*G*k+3*G])) = Some z"
    by (rule nested_pick_parts[OF ch])
  have eq: "s' j = s j" if "j \<le> 4*G*Suc k" for j using same that bk unfolding block_end_def by simp
  have blk: "?p s' j = ?p s j" if "0 \<le> j" "j \<le> k" for j
  proof -
    have "4*G*Suc j \<le> 4*G*Suc k" "4*G*j \<le> 4*G*Suc k"
      using that(2) mult_le_mono2[of "Suc j" "Suc k" "4*G"] mult_le_mono2[of j "Suc k" "4*G"] by simp_all
    then show ?thesis using eq by (simp add: capped_block_def dy_block_def)
  qed
  have fk': "List.find (?p s') [0..<n] = Some k" by (rule find_upt_local[OF fk blk])
  have top: "s' (4*G*Suc k) = s (4*G*Suc k)" by (rule eq) simp
  have middle: "List.find (band_cut_test L T g s') [4*G*k+G..<4*G*k+3*G]
      = List.find (band_cut_test L T g s) [4*G*k+G..<4*G*k+3*G]"
  proof (rule find_cong)
    fix j assume j: "j \<in> set [4*G*k+G..<4*G*k+3*G]"
    have "j+g \<le> 4*G*Suc k" "Suc j \<le> 4*G*Suc k" "j-g \<le> 4*G*Suc k" "j \<le> 4*G*Suc k"
      using j g by (simp only: set_upt atLeastLessThan_iff mult_Suc_right; arith)+
    then show "band_cut_test L T g s' j = band_cut_test L T g s j"
      using eq by (simp add: band_cut_test_def dy_shell_def)
  qed simp
  have bind: "Option.bind (Some k) f = f k" for f :: "nat \<Rightarrow> band_choice option" by simp
  show ?thesis unfolding nested_pick_def fk' bind top middle by (rule rest)
qed

context rreader
begin

definition nested_rank where
  "nested_rank g stop_at = (case nested_pick L T G g wt (\<lambda>x. T < 4*x) n of None \<Rightarrow> None
    | Some z \<Rightarrow> if inc_le stop_at (int (rad (block_end G z))) then None else Some (z,wt (block_end G z)))"

lemma nested_rank_prefix:
  fixes s :: "nat \<Rightarrow> nat"
  assumes g: "g \<le> G"
    and same: "\<And>i. i \<le> 4*G*n \<Longrightarrow> \<not> inc_le stop_at (int (rad i)) \<Longrightarrow> wt i = s i"
    and ch: "nested_pick L T G g s (\<lambda>z. T < 4*z) n = Some z"
  shows "nested_rank g stop_at =
    (if inc_le stop_at (int (rad (block_end G z))) then None else Some (z,s (block_end G z)))"
proof -
  let ?complete = "\<lambda>j. \<not> inc_le stop_at (int (rad j))"
  let ?read = "nested_pick L T G g wt (\<lambda>z. T < 4*z) n"
  have stable: "wt i = s i" if "j \<le> 4*G*n" "?complete j" "i \<le> j" for i j
  proof -
    have "?complete i" using inc_le_mono[of stop_at "int (rad i)" "int (rad j)"] rad_mono[OF that(3)] that(2) by (simp; blast)
    then show ?thesis by (rule same[OF order_trans[OF that(3,1)]])
  qed
  show ?thesis
  proof (cases "?complete (block_end G z)")
    case True
    note agree = stable[OF nested_end_le[OF ch] True]
    have found: "?read = Some z"
      by (rule nested_pick_local[OF g ch]) (rule agree)
    show ?thesis unfolding nested_rank_def by (simp only: found option.case if_not_P[OF True] agree[OF order_refl])
  next
    case False
    have cut: "inc_le stop_at (int (rad (block_end G y)))" if r: "?read = Some y" for y
    proof (rule ccontr)
      assume complete: "?complete (block_end G y)"
      note h = r
      have "nested_pick L T G g s (\<lambda>z. T < 4*z) n = Some y"
        by (rule nested_pick_local[OF g h]) (rule sym, rule stable[OF nested_end_le[OF h] complete])
      then have "y = z" using ch by simp
      then show False using False complete by simp
    qed
    show ?thesis unfolding nested_rank_def using False by (cases ?read) (simp_all add: cut)
  qed
qed

end

end
