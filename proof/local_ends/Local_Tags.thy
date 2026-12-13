section \<open>Sources of the pieces in the flat representation\<close>
theory Local_Tags
  imports "Mikan_Local_Plan.Local_Heavy_W" "Mikan_Local_Plan.Local_Side_W"
begin

text \<open>A cut tree with n cuts, regardless of its shape, has an
  alternating list of n+1 child references and n separator bands.
  The sets in a separator may be empty. A separator still occupies a
  slot and carries no source reference.\<close>

fun piece_tags :: "nat \<Rightarrow> nat \<Rightarrow> nat option list" where
  "piece_tags j 0 = [Some j]"
| "piece_tags j (Suc n) = Some j # None # piece_tags (Suc j) n"

lemma piece_tags_join:
  "piece_tags i (n+Suc m) = piece_tags i n @ None # piece_tags (i+Suc n) m"
  by (induction n arbitrary: i) simp_all

lemma piece_tags_shift:
  "map (map_option ((+) i)) (piece_tags j n) = piece_tags (i+j) n"
  by (induction n arbitrary: j) simp_all

lemma piece_tags_length [simp]: "length (piece_tags i n) = 2*n+1"
  by (induction n arbitrary: i) simp_all

lemma tagged_order:
  "\<exists>n. length (leaves tr) = Suc n \<and> map fst (tagged_pieces w tr) = piece_tags 0 n"
proof (induction tr)
  case (Leaf S) then show ?case by (intro exI[of _ 0]) simp
next
  case (Cut h r a b)
  obtain n m where l: "length (leaves a) = Suc n" "map fst (tagged_pieces w a) = piece_tags 0 n"
    and r: "length (leaves b) = Suc m" "map fst (tagged_pieces w b) = piece_tags 0 m"
    using Cut by blast
  have eq: "map fst (map (map_prod f id) xs) = map f (map fst xs)" for f xs
    by (simp add: comp_def map_prod_def case_prod_unfold)
  show ?case
    by (intro exI[of _ "n+Suc m"]) (simp only: leaves.simps length_append tagged_pieces.simps
      map_append list.map eq l r piece_tags_shift piece_tags_join, simp)
qed

lemma side_tag_order:
  "map fst (side_outs sd xs R) = piece_tags 0 (length xs)"
proof (induction sd xs R rule: side_outs.induct)
  case (1 sd R) then show ?case by simp
next
  case (2 x xs R)
  have S: "((+) (1::nat)) = Suc" by (rule ext) simp
  have eq: "map fst (map (\<lambda>(q,X). (map_option Suc q,X)) z) =
    map (map_option ((+) 1)) (map fst z)" for z
    by (simp only: S, simp add: comp_def case_prod_unfold)
  show ?case by (simp only: side_outs.simps list.map eq "2.IH" piece_tags_shift, simp)
next
  case (3 x xs R)
  have eq: "piece_tags 0 (Suc (length xs)) =
    piece_tags 0 (length xs) @ [None, Some (Suc (length xs))]"
    using piece_tags_join[of 0 "length xs" 0] by simp
  show ?case by (simp only: side_outs.simps map_append list.map "3.IH" length_Cons eq fst_conv)
qed

lemma tagged_side_eq:
  assumes "pieces w tr = side_pieces sd xs R"
  shows "tagged_pieces w tr = side_outs sd xs R"
proof -
  have snd: "map snd (tagged_pieces w tr) = map snd (side_outs sd xs R)"
    by (simp only: tagged_pieces_sets side_outs_pieces assms)
  obtain n where n: "map fst (tagged_pieces w tr) = piece_tags 0 n" using tagged_order by blast
  have len: "length (map fst (tagged_pieces w tr)) = length (map fst (side_outs sd xs R))"
    using arg_cong[OF snd, of length] by simp
  then have "n=length xs" unfolding n side_tag_order by simp
  then have fst: "map fst (tagged_pieces w tr) = map fst (side_outs sd xs R)"
    unfolding n side_tag_order by simp
  have z: "zip (map fst ys) (map snd ys) = ys" for ys by (induction ys) auto
  show ?thesis using z[of "tagged_pieces w tr"] by (simp only: fst snd z)
qed

context band_csr
begin

definition single_node where
  "single_node P = deep_band_node P (cap_plan P) cap_skin cap_peel (128*cap_shells) (512*Gr.N0)"

lemma single_node_side:
  assumes P: "P \<subseteq> V" and cut: "cap_collection P = Some (Band_Side sd xs R)"
  shows "single_node P = Band_Node P (map (\<lambda>A. (A,d)) (side_kids sd xs R)) cap_skin
    (128*cap_shells) (side_outs sd xs R) cap_peel (512*Gr.N0)"
proof -
  note r = conjunct2[OF cap_side_plan[OF P cut]]
  show ?thesis by (simp only: single_node_def deep_band_node_def conjunct1[OF r] tagged_side_eq[OF conjunct2[OF r]])
qed

end

end
