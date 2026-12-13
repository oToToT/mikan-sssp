section \<open>Domains of the recursive calls\<close>
theory Walk_Data
  imports "Mikan_Divide.Walk_W"
begin

lemma piece_slots: "Suc (length (pieces w tr)) = 2 * length (leaves tr)"
proof (induction tr)
  case (Leaf A) then show ?case by simp
next
  case (Cut h r lo hi)
  have "Suc (length (pieces w (Cut h r lo hi))) =
    Suc (length (pieces w lo)) + Suc (length (pieces w hi))" by simp
  also have "\<dots> = 2 * length (leaves (Cut h r lo hi))"
    unfolding Cut.IH by (simp add: distrib_left)
  finally show ?case .
qed

lemma piece_even:
  assumes "i < length (leaves tr)"
  shows "pieces w tr ! (2*i) = leaves tr ! i"
  using assms
proof (induction tr arbitrary: i)
  case (Leaf A)
  then show ?case by simp
next
  case (Cut h r lo hi)
  note len = piece_slots[of w lo]
  show ?case
  proof (cases "i < length (leaves lo)")
    case True
    have "2*i < length (pieces w lo)" using len True by arith
    then show ?thesis using True Cut.IH(1)[OF True] by (simp add: mid_nth nth_append)
  next
    case False
    have j: "i - length (leaves lo) < length (leaves hi)" using Cut.prems False by (simp; arith)
    have lt: "length (pieces w lo) < 2*i" using len False by arith
    have eq: "2*i - Suc (length (pieces w lo)) = 2*(i - length (leaves lo))"
      by (simp only: len right_diff_distrib)
    show ?thesis using False lt Cut.IH(2)[OF j] by (simp add: mid_nth eq nth_append)
  qed
qed

lemma deep_child_within: "z \<in> set (deep_children A plan) \<Longrightarrow> fst z \<subseteq> A"
  by (induction plan arbitrary: A) (auto simp: low_pad_def high_pad_def)

lemma clip_local_pieces:
  assumes A: "A \<subseteq> Q"
  shows "pieces w (deep_exact A plan) = map (\<lambda>Z. Z \<inter> A) (pieces w (deep_exact Q plan))"
proof -
  have "pieces w (deep_exact (P \<inter> A) plan) = map (\<lambda>Z. Z \<inter> A) (pieces w (deep_exact P plan))" for P
  proof (induction plan arbitrary: P)
    case (Deep_Leaf d) then show ?case by simp
  next
    case (Deep_Cut h r out p lo hi)
    have cut: "{v \<in> P \<inter> A. h v \<le> r} = {v\<in>P. h v \<le> r} \<inter> A"
      "{v \<in> P \<inter> A. r < h v} = {v\<in>P. r < h v} \<inter> A" by blast+
    show ?case apply (simp only: deep_exact.simps pieces.simps cut Deep_Cut.IH map_append list.map deep_exact_verts)
      by (simp add: band_def; blast)
  qed
  from this[of Q] show ?thesis by (simp only: inf_absorb2[OF A])
qed

lemma row_order_index:
  assumes len: "Suc (length os) = 2 * length ks"
    and hit: "Descend P e A \<in> set (row_order ks os)"
  obtains j where "j < length ks" "ks!j = (P,e)" "os!(2*j) = A"
proof -
  let ?ts = "row_order ks os"
  obtain left right where t: "?ts = left @ Descend P e A # right"
    using split_list[OF hit] by blast
  have fields: "action_keys ?ts = ks" "map action_set ?ts = os" "aligned_rows 0 0 ?ts"
    using row_order_fields[OF len, of 0] by simp_all
  let ?j = "length (action_keys left)"
  have pos: "2*?j = length left" using aligned_after[OF fields(3)[unfolded t]] by simp
  have key: "ks = action_keys left @ (P,e) # action_keys right"
    using fields(1)[unfolded t] by simp
  have val: "os = map action_set left @ A # map action_set right"
    using fields(2)[unfolded t] by simp
  show ?thesis by (rule that[of ?j]) (simp_all add: key val pos nth_append)
qed

context local_grid_ram
begin

lemma walk_local_tables:
  assumes P: "P \<subseteq> V" and A: "A \<subseteq> P"
  shows "deep_children P (cap_plan P) = local_kids P"
    "pieces (cap_peel) (deep_exact A (cap_plan P)) = local_pieces P A"
    "Suc (length (local_pieces P A)) = 2 * length (local_kids P)"
proof -
  show inner: "deep_children P (cap_plan P) = local_kids P"
    by (simp only: single_node_def deep_band_node_def band_node.sel)
  show outer: "pieces (cap_peel) (deep_exact A (cap_plan P)) = local_pieces P A"
    by (simp only: single_node_def deep_band_node_def band_node.sel tagged_pieces_sets clip_local_pieces[OF A])
  show "Suc (length (local_pieces P A)) = 2 * length (local_kids P)"
    using piece_slots[of "cap_peel" "deep_exact A (cap_plan P)"]
      list_all2_lengthD[OF deep_exact_in_children[where plan="cap_plan P", OF A]]
    by (simp only: inner outer length_map)
qed

lemma walk_local_child:
  assumes P: "P \<subseteq> V" and A: "A \<subseteq> P" and scale: "32*D \<le> d" and inv: "call_inv E c P d"
    and hit: "Descend Q e S \<in> set (row_order (local_kids P) (local_pieces P A))"
  shows "Q \<subseteq> V" "S \<subseteq> Q" "e \<le> d" "call_inv E c Q e"
proof -
  note rows = walk_local_tables[OF P A]
  obtain j where j: "j < length (local_kids P)" "local_kids P ! j = (Q,e)" "local_pieces P A ! (2*j) = S"
    by (rule row_order_index[OF rows(3) hit])
  have mem: "(Q,e) \<in> set (local_kids P)" using nth_mem[OF j(1)] unfolding j(2) .
  note geom = cap_plan_post[OF P inv scale, unfolded rows(1)]
  have kids: "B.kids_ok P (local_kids P)" using geom by blast
  show "Q \<subseteq> V" "e \<le> d" "call_inv E c Q e" using kids mem P by force+
  let ?tr = "deep_exact A (cap_plan P)"
  note sub = deep_exact_in_children[where plan="cap_plan P", OF A, unfolded rows(1)]
  have i: "j < length (leaves ?tr)" using list_all2_lengthD[OF sub] j(1) by simp
  have eq: "leaves ?tr ! j = S" using piece_even[OF i, where w="cap_peel"] unfolding rows(2) j(3) by simp
  show "S \<subseteq> Q" using list_all2_nthD[OF sub i] unfolding eq by (simp add: j)
qed

abbreviation "seek_cfg M fuel \<equiv> (local_cfg,M,fuel)"

definition split_memory where
  "split_memory p W \<longleftrightarrow> (\<exists>t\<le>p. scratch_ok t W)"

lemma split_memory_mono:
  "split_memory p W \<Longrightarrow> p \<le> q \<Longrightarrow> split_memory q W"
  unfolding split_memory_def by (meson order_trans)

definition walk_memory :: "nat \<Rightarrow> nat \<Rightarrow> walk_mem" where
  "walk_memory Xvol depth_bits p env \<longleftrightarrow> fst env = seek_cfg Xvol (2^depth_bits) \<and> split_memory p (snd env)"

abbreviation "walk_subtree X depth_bits levels P e \<equiv>
  if e < d then Deep_Leaf e else flat_division cap_plan G.vol depth_bits (G.vol X) d levels P"

definition walk_keys where
  "walk_keys X depth_bits levels = (\<lambda>(P,e). deep_children P (walk_subtree X depth_bits levels P e))"

definition walk_sets where
  "walk_sets X depth_bits levels = (\<lambda>(P,e) A. pieces cap_peel (deep_exact A (walk_subtree X depth_bits levels P e)))"

abbreviation "walk_stop X depth_bits levels P e \<equiv> (levels=0 \<or> e < d \<or> 2^depth_bits * G.vol P \<le> G.vol X)"

primrec walk_price :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<times> nat \<Rightarrow> nat" where
  "walk_price X depth_bits 0 = (\<lambda>(P,e). 2 * G.vol P + 16)"
| "walk_price X depth_bits (Suc levels) = (\<lambda>(P,e). if walk_stop X depth_bits (Suc levels) P e then 2 * G.vol P + 16
     else (expand_rate + 80) * G.vol P + expand_rate * local_work P + sum_list (map (walk_price X depth_bits levels) (local_kids P)))"

lemma walk_terminal:
  assumes stop: "walk_stop X depth_bits levels P e" and le: "e \<le> d"
  shows "walk_keys X depth_bits levels (P,e) = [(P,e)]" "walk_sets X depth_bits levels (P,e) A = [A]"
    "walk_price X depth_bits levels (P,e) = 2 * G.vol P + 16"
  by (cases levels; cases "e < d"; simp_all add: walk_keys_def walk_sets_def stop le split: if_splits; use stop le in auto)+

lemma walk_internal:
  assumes more: "\<not>walk_stop X depth_bits (Suc levels) P e" and P: "P \<subseteq> V"
  shows "walk_keys X depth_bits (Suc levels) (P,e) = concat (map (walk_keys X depth_bits levels) (local_kids P))"
    "A \<subseteq> P \<Longrightarrow> walk_sets X depth_bits (Suc levels) (P,e) A = splice_pieces (walk_sets X depth_bits levels) (local_kids P) (local_pieces P A)"
    "walk_price X depth_bits (Suc levels) (P,e) =
       (expand_rate + 80) * G.vol P + expand_rate * local_work P + sum_list (map (walk_price X depth_bits levels) (local_kids P))"
proof -
  have inner: "deep_children P (cap_plan P) = local_kids P"
    by (rule walk_local_tables(1)[OF P subset_refl])
  show "walk_keys X depth_bits (Suc levels) (P,e) = concat (map (walk_keys X depth_bits levels) (local_kids P))"
    using more by (simp add: walk_keys_def graft_deep_children inner)
  show "walk_price X depth_bits (Suc levels) (P,e) =
       (expand_rate + 80) * G.vol P + expand_rate * local_work P + sum_list (map (walk_price X depth_bits levels) (local_kids P))"
    using more by simp
  assume A: "A \<subseteq> P"
  have spec: "walk_sets X depth_bits levels (K,i) S = pieces cap_peel
      (deep_exact S (walk_subtree X depth_bits levels K i))" for K i S by (simp only: walk_sets_def prod.case)
  note z = splice_pieces_graft[where ks="[]" and rest="[]" and plan="cap_plan P"
      and refine="walk_subtree X depth_bits levels", OF A spec]
  show "walk_sets X depth_bits (Suc levels) (P,e) A = splice_pieces (walk_sets X depth_bits levels) (local_kids P) (local_pieces P A)"
    using z[unfolded inner walk_local_tables(2)[OF P A]] more by (simp add: walk_sets_def)
qed

end
end
