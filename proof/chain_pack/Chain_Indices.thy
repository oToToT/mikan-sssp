section \<open>Child and core indices around the middle subtree\<close>
theory Chain_Indices
  imports Local_Split_W
begin

abbreviation "end_kids d zs \<equiv> map (\<lambda>z. (fst (snd (rcut z)),d)) zs"
abbreviation "around xs ys zs \<equiv> xs @ ys @ rev zs"
abbreviation "chain_children d ls ks rs \<equiv> around (end_kids d ls) ks (end_kids d rs)"
abbreviation "chain_pieces ls os rs \<equiv> around (wide_pairs ls) os (wide_pairs rs)"
abbreviation "child_table ks \<equiv> map (map_prod sorted_list_of_set id) ks"
abbreviation "core_table z os \<equiv> core_prefix 0 (Suc z) (map sorted_list_of_set os)"
abbreviation "cut_count ls z rs \<equiv> length ls + length rs + z"

lemma around_right:
  assumes i: "i < length zs" and len: "length (around xs ys zs) = m+1"
  shows "around xs ys zs ! (m-i) = zs ! i"
proof -
  have j: "i < length (around xs ys zs)" using i by simp
  show ?thesis using rev_nth[OF j, unfolded len] by (simp add: nth_append_left[OF i])
qed

lemma around_middle:
  assumes i: "i < length ys"
  shows "around xs ys zs ! (length xs+i) = ys!i"
  using i by (simp add: nth_append)

locale chain_sizes =
  fixes ls rs :: "rtrial list" and ks :: "(nat set \<times> nat) list" and os :: "nat set list" and z :: nat
  assumes kids: "length ks = z+1" and cores: "length os = 2*z+1"
begin

abbreviation "mixed_count \<equiv> cut_count ls z rs"
abbreviation "mixed_children d \<equiv> chain_children d ls ks rs"
abbreviation "mixed_values \<equiv> chain_pieces ls os rs"
abbreviation "kid_array d \<equiv> child_table (mixed_children d)"
abbreviation "core_array \<equiv> core_table mixed_count mixed_values"

lemma count_sizes:
  "length (mixed_children d) = mixed_count+1" "length mixed_values = 2 * mixed_count+1"
  "length (kid_array d) = mixed_count+1" "length core_array = 2 * mixed_count+1"
  by (simp_all add: kids cores distrib_left add_ac)

lemma outer_count: "2 * Suc mixed_count \<le> Suc (length (map sorted_list_of_set mixed_values))"
  by (simp only: length_map count_sizes, arith)

lemma chain_left_targets: "cut_targets True mixed_count d ls (kid_array d) core_array"
proof (unfold cut_targets_def, intro allI impI)
  fix i assume i: "i < length ls"
  have ix: "i < length (mixed_children d)" "2*i < length mixed_values" "2*i+1 < length mixed_values"
    "2*i+1 < length (map sorted_list_of_set mixed_values)" "i < Suc mixed_count"
    "i < length (end_kids d ls)" "2*i < length (wide_pairs ls)" "2*i+1 < length (wide_pairs ls)"
    using i by (simp only: length_map count_sizes wide_pairs_length; arith)+
  show "kid_array d ! pK True mixed_count i = (cut_lists ls ! (3*i+1),d) \<and>
       core_array ! pA True mixed_count i = (Suc (pK True mixed_count i),cut_lists ls ! (3*i)) \<and>
       core_array ! pZ True mixed_count i = (0,cut_lists ls ! (3*i+2))"
    by (simp only: pK_def pA_def pZ_def if_True core_even[OF outer_count ix(5)] core_odd[OF outer_count ix(4)]
       nth_map[OF ix(1)] nth_map[OF ix(2)] nth_map[OF ix(3)] nth_append_left[OF ix(6)]
       nth_append_left[OF ix(7)] nth_append_left[OF ix(8)] nth_map[OF i] wide_pairs_nth[OF i] cut_lists_nth[OF i]
       map_prod_simp id_apply simp_thms)
qed

lemma chain_right_targets: "cut_targets False mixed_count d rs (kid_array d) core_array"
proof (unfold cut_targets_def, intro allI impI)
  fix i assume i: "i < length rs"
  let ?k = "mixed_count - i"
  have ix: "?k < length (mixed_children d)" "2*?k < length mixed_values" "2*(?k-1)+1 < length mixed_values"
    "2*(?k-1)+1 < length (map sorted_list_of_set mixed_values)" "?k < Suc mixed_count"
    "i < length (end_kids d rs)" "2*i < length (wide_pairs rs)" "2*i+1 < length (wide_pairs rs)"
    using i by (simp only: length_map count_sizes wide_pairs_length; arith)+
  have k: "mixed_children d ! ?k = (fst (snd (rcut (rs!i))),d)"
    using around_right[OF ix(6) count_sizes(1)] by (simp only: nth_map[OF i])
  have a: "mixed_values ! (2*?k) = fst (rcut (rs!i))"
    using around_right[OF ix(7) count_sizes(2)] by (simp only: wide_pairs_nth[OF i] diff_mult_distrib2)
  have eq: "2 * ?k - 1 = 2*(?k-1)+1" "2 * mixed_count - (2*i+1) = 2*(?k-1)+1"
    using i by arith+
  have zz: "mixed_values ! (2*(?k-1)+1) = snd (snd (rcut (rs!i)))"
    using around_right[OF ix(8) count_sizes(2)] by (simp only: wide_pairs_nth[OF i] eq)
  show "kid_array d ! pK False mixed_count i = (cut_lists rs ! (3*i+1),d) \<and>
       core_array ! pA False mixed_count i = (Suc (pK False mixed_count i),cut_lists rs ! (3*i)) \<and>
       core_array ! pZ False mixed_count i = (0,cut_lists rs ! (3*i+2))"
    by (simp only: pK_def pA_def pZ_def if_False eq(1) core_even[OF outer_count ix(5)] core_odd[OF outer_count ix(4)]
       nth_map[OF ix(1)] nth_map[OF ix(2)] nth_map[OF ix(3)] k a zz cut_lists_nth[OF i] map_prod_simp id_apply simp_thms)
qed

lemma middle_child_pos:
  assumes i: "i < length ks"
  shows "kid_array d ! (length ls+i) = child_table ks ! i"
proof -
  have j: "length ls+i < length (mixed_children d)" using i by simp
  have a: "mixed_children d ! (length ls+i) = ks ! i" using i by (simp add: nth_append)
  show ?thesis by (simp only: nth_map[OF i] nth_map[OF j] a)
qed

lemma middle_core_pos:
  assumes i: "i < length os"
  shows "core_array ! (2*length ls+i) =
     (case core_table z os ! i of (t,v) \<Rightarrow> (if t=0 then 0 else length ls+t,v))"
proof -
  have n: "2*Suc z \<le> Suc (length (map sorted_list_of_set os))" by (simp add: cores)
  have a: "map sorted_list_of_set mixed_values ! (2*length ls+i) = map sorted_list_of_set os ! i"
    using around_middle[OF i, of "wide_pairs ls" "wide_pairs rs"] i
    by (simp add: nth_append)
  have j: "i < length (map sorted_list_of_set os)"
    "2*length ls+i < length (map sorted_list_of_set mixed_values)"
    using i by simp_all
  obtain k where k: "i = 2*k \<or> i = 2*k+1" by (rule that[of "i div 2"]) presburger
  then show ?thesis
  proof
    assume h: "i=2*k"
    have eq: "2*length ls+i = 2*(length ls+k)" unfolding h by arith
    have b: "k < Suc z" "length ls+k < Suc mixed_count" using i cores h by arith+
    show ?thesis using a
      by (simp only: h eq[unfolded h] core_even[OF n b(1)] core_even[OF outer_count b(2)] prod.case; simp)
  next
    assume h: "i=2*k+1"
    have eq: "2*length ls+i = 2*(length ls+k)+1" unfolding h by arith
    show ?thesis using a by (simp only: h eq[unfolded h] core_odd[OF n j(1)[unfolded h]]
       core_odd[OF outer_count j(2)[unfolded eq]] prod.case; simp)
  qed
qed

end

end
