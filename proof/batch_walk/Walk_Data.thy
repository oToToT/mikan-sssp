section \<open>Domains of the recursive calls\<close>
theory Walk_Data
  imports Walk_W
begin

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

context band_ram
begin

lemma walk_local_tables:
  assumes P: "P \<subseteq> V" and A: "A \<subseteq> P" and b: "6 \<le> b"
  shows "deep_children P (local_split_plan P) = local_kids P"
    "pieces (min B.lw B.hw) (deep_exact A (local_split_plan P)) = local_pieces P A"
    "Suc (length (local_pieces P A)) = 2 * length (local_kids P)"
proof -
  show inner: "deep_children P (local_split_plan P) = local_kids P"
    using local_split_plan_post[OF P] by blast
  show outer: "pieces (min B.lw B.hw) (deep_exact A (local_split_plan P)) = local_pieces P A"
    unfolding clip_local_pieces[OF A] local_outer_sets_def
    by (simp only: residual_local_pieces[OF P B.residual_grid_order[OF b]])
  show "Suc (length (local_pieces P A)) = 2 * length (local_kids P)"
    using piece_slots[of "min B.lw B.hw" "deep_exact A (local_split_plan P)"]
      list_all2_lengthD[OF deep_exact_in_children[where plan="local_split_plan P", OF A]]
    by (simp only: inner outer length_map)
qed

lemma walk_local_child:
  assumes P: "P \<subseteq> V" and A: "A \<subseteq> P" and b: "6 \<le> b" and inv: "call_inv E c P d"
    and hit: "Descend Q e S \<in> set (row_order (local_kids P) (local_pieces P A))"
  shows "Q \<subseteq> V" "S \<subseteq> Q" "e \<le> d" "call_inv E c Q e"
proof -
  note rows = walk_local_tables[OF P A b]
  obtain j where j: "j < length (local_kids P)" "local_kids P ! j = (Q,e)" "local_pieces P A ! (2*j) = S"
    by (rule row_order_index[OF rows(3) hit])
  have mem: "(Q,e) \<in> set (local_kids P)" using nth_mem[OF j(1)] unfolding j(2) .
  note geom = B.band_shape_geometry[where btr=budget_trial, OF P inv budget_trial_ok[OF P]]
  have kids: "B.kids_ok P (local_kids P)" using geom by blast
  show "Q \<subseteq> V" "e \<le> d" "call_inv E c Q e" using kids mem P by force+
  let ?tr = "deep_exact A (local_split_plan P)"
  note sub = deep_exact_in_children[where plan="local_split_plan P", OF A, unfolded rows(1)]
  have i: "j < length (leaves ?tr)" using list_all2_lengthD[OF sub] j(1) by simp
  have eq: "leaves ?tr ! j = S" using piece_even[OF i, where w="min B.lw B.hw"] unfolding rows(2) j(3) by simp
  show "S \<subseteq> Q" using list_all2_nthD[OF sub i] unfolding eq by (simp add: j)
qed

definition walk_memory :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> walk_mem" where
  "walk_memory Xvol depth_bits B p env \<longleftrightarrow> fst env = seek_cfg Xvol (2^depth_bits) \<and> split_memory B p (snd env)"

definition walk_keys where
  "walk_keys X depth_bits levels = (\<lambda>(P,e). deep_children P (if e < d then Deep_Leaf e else residual_plan X depth_bits levels P))"

definition walk_sets where
  "walk_sets X depth_bits levels = (\<lambda>(P,e) A. if e < d then [A] else residual_outer_sets depth_bits (G.vol X) levels P A)"

abbreviation "walk_stop X depth_bits levels P e \<equiv> (levels=0 \<or> e < d \<or> 2^depth_bits * G.vol P \<le> G.vol X)"

primrec walk_price :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<times> nat \<Rightarrow> nat" where
  "walk_price X depth_bits 0 = (\<lambda>(P,e). 2 * G.vol P + 16)"
| "walk_price X depth_bits (Suc levels) = (\<lambda>(P,e). if walk_stop X depth_bits (Suc levels) P e then 2 * G.vol P + 16
     else (expand_rate + 80) * G.vol P + sum_list (map (walk_price X depth_bits levels) (local_kids P)))"

lemma walk_terminal:
  assumes stop: "walk_stop X depth_bits levels P e" and le: "e \<le> d"
  shows "walk_keys X depth_bits levels (P,e) = [(P,e)]" "walk_sets X depth_bits levels (P,e) A = [A]"
    "walk_price X depth_bits levels (P,e) = 2 * G.vol P + 16"
  by (cases levels; cases "e < d"; simp_all add: walk_keys_def walk_sets_def stop le split: if_splits; use stop le in auto)+

lemma walk_internal:
  assumes more: "\<not>walk_stop X depth_bits (Suc levels) P e" and P: "P \<subseteq> V"
  shows "walk_keys X depth_bits (Suc levels) (P,e) = concat (map (walk_keys X depth_bits levels) (local_kids P))"
    "walk_sets X depth_bits (Suc levels) (P,e) A = splice_pieces (walk_sets X depth_bits levels) (local_kids P) (local_pieces P A)"
    "walk_price X depth_bits (Suc levels) (P,e) =
       (expand_rate + 80) * G.vol P + sum_list (map (walk_price X depth_bits levels) (local_kids P))"
  using more by (simp_all add: walk_keys_def walk_sets_def graft_deep_children local_split_plan_post[OF P, THEN conjunct2, THEN conjunct1])

end
end
