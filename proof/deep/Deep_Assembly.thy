section \<open>Assembling a residual merge from local lists\<close>
theory Deep_Assembly
  imports Deep_Flat_Division
begin

text \<open>Between two consecutive exact leaves there is one band. Keep
  each such band, even if it is empty. A leaf position consumes one
  padded child and is replaced by that child's own list of pieces.
  Number the leaves only once, after all replacements.\<close>

fun number_cores :: "nat \<Rightarrow> 'a list \<Rightarrow> (nat option \<times> 'a) list" where
  "number_cores i [] = []"
| "number_cores i [A] = [(Some i,A)]"
| "number_cores i (A#B#xs) = (Some i,A)#(None,B)#number_cores (Suc i) xs"

lemma number_cores_pieces:
  fixes tr :: "'v cuts"
  shows "number_cores i (pieces w tr @ rest) =
    map (map_prod (map_option ((+) i)) id) (tagged_pieces w tr) @
    (case rest of [] \<Rightarrow> [] | B#xs \<Rightarrow> (None,B)#number_cores (i + length (leaves tr)) xs)"
proof (induction tr arbitrary: i rest)
  case (Leaf A)
  then show ?case by (cases rest) simp_all
next
  case (Cut h r lo hi)
  have opt: "map_option ((+) i) (map_option ((+) j) a) = map_option ((+) (i+j)) a"
    for i j :: nat and a by (cases a) (simp_all add: add.assoc)
  have shift: "map_prod (map_option ((+) i)) id \<circ> map_prod (map_option ((+) j)) id =
     (map_prod (map_option ((+) (i+j))) id :: nat option \<times> 'v set \<Rightarrow> _)" for i j :: nat
    by (auto simp: fun_eq_iff map_prod_def opt)
  show ?case by (cases rest;
      simp only: pieces.simps tagged_pieces.simps leaves.simps append_assoc append_Cons
        Cut.IH list.case map_append list.map map_map shift length_append add.assoc;
      simp add: id_def add.assoc[symmetric])
qed

lemma number_cores_exact: "number_cores 0 (pieces w tr) = tagged_pieces w tr"
proof -
  have opt: "map_option ((+) (0::nat)) a = a" for a by (cases a) simp_all
  have id0: "map_prod (map_option ((+) 0)) id = (id :: nat option \<times> 'v \<Rightarrow> _)"
    by (auto simp: fun_eq_iff map_prod_def opt)
  show ?thesis using number_cores_pieces[of 0 w tr "[]"] by (simp add: id0)
qed

lemma inside_deep_exact:
  "inside U (deep_exact Q plan) = deep_exact (Q \<inter> U) plan"
proof (induction plan arbitrary: Q)
  case (Deep_Leaf d) then show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  have eq: "{v\<in>Q. h v \<le> r} \<inter> U = {v\<in>Q \<inter> U. h v \<le> r}"
    "{v\<in>Q. r < h v} \<inter> U = {v\<in>Q \<inter> U. r < h v}" by auto
  show ?case by (simp add: Deep_Cut.IH eq)
qed

lemma clip_local_pieces:
  assumes "A \<subseteq> Q"
  shows "pieces w (deep_exact A plan) = map (\<lambda>S. S \<inter> A) (pieces w (deep_exact Q plan))"
  using pieces_inside[of w A "deep_exact Q plan"] assms by (simp add: inside_deep_exact Int_absorb1)

fun splice_pieces where
  "splice_pieces expand [] ps = []"
| "splice_pieces expand (k#ks) ps =
   (case ps of [] \<Rightarrow> [] | A#rest \<Rightarrow> expand k A @
      (case rest of [] \<Rightarrow> [] | B#xs \<Rightarrow> B # splice_pieces expand ks xs))"

lemma splice_pieces_graft:
  fixes refine :: "'v set \<Rightarrow> nat \<Rightarrow> 'v deep_plan" and w :: nat
  assumes sub: "A \<subseteq> Q"
    and expand: "\<And>K e E. K \<subseteq> Q \<Longrightarrow> E \<subseteq> K \<Longrightarrow>
      expand (K,e) E = pieces w (deep_exact E (refine K e))"
  shows "splice_pieces expand (deep_children Q plan @ ks) (pieces w (deep_exact A plan) @ rest) =
    pieces w (deep_exact A (graft_deep refine Q plan)) @
    (case rest of [] \<Rightarrow> [] | B#xs \<Rightarrow> B#splice_pieces expand ks xs)"
  using sub expand
proof (induction plan arbitrary: Q A ks rest)
  case (Deep_Leaf d)
  show ?case by (cases rest; simp add: Deep_Leaf.prems(2)[OF subset_refl Deep_Leaf.prems(1)])
next
  case (Deep_Cut h r out p lo hi)
  let ?L = "low_pad Q h r out p" and ?R = "high_pad Q h r out p"
  have sub: "{v\<in>A. h v \<le> r} \<subseteq> ?L" "{v\<in>A. r < h v} \<subseteq> ?R" "?L \<subseteq> Q" "?R \<subseteq> Q"
    using Deep_Cut.prems(1) by (cases out; auto simp: low_pad_def high_pad_def)+
  note lo = Deep_Cut.IH(1)[OF sub(1) Deep_Cut.prems(2)[OF subset_trans[OF _ sub(3)]]]
  note hi = Deep_Cut.IH(2)[OF sub(2) Deep_Cut.prems(2)[OF subset_trans[OF _ sub(4)]]]
  show ?case by (simp add: lo hi)
qed

context band_csr
begin

definition local_outer_sets where
  "local_outer_sets Q = (case B.band_center budget_trial Q of
      None \<Rightarrow> map snd (node_outer (budget_shape Q))
    | Some s \<Rightarrow> B.heavy_pieces_at Q (points True Q s) (points False Q s) (min B.lw B.hw))"

text \<open>At a split the search uses the whole padded domain Q.
  Intersect its output with the inherited exact domain A before
  descending. No descendant needs the height functions of its ancestors.\<close>

primrec residual_outer_sets where
  "residual_outer_sets depth_bits M 0 = (\<lambda>Q A. [A])"
| "residual_outer_sets depth_bits M (Suc k) = (\<lambda>Q A.
    if 2^depth_bits * G.vol Q \<le> M then [A]
    else splice_pieces
      (\<lambda>(K,e) S. if e < d then [S] else residual_outer_sets depth_bits M k K S)
      (node_kids (budget_shape Q)) (map (\<lambda>S. S \<inter> A) (local_outer_sets Q)))"

lemma residual_outer_sets_correct:
  assumes Q: "Q \<subseteq> V" and A: "A \<subseteq> Q" and h: "B.bH \<le> B.bN"
  shows "residual_outer_sets depth_bits (G.vol X) k Q A =
    pieces (min B.lw B.hw) (deep_exact A (residual_plan X depth_bits k Q))"
  using Q A
proof (induction k arbitrary: Q A)
  case 0 then show ?case by simp
next
  case (Suc k)
  let ?refine = "\<lambda>K e. if e < d then Deep_Leaf e else residual_plan X depth_bits k K"
  let ?step = "\<lambda>(K,e) S. if e < d then [S] else residual_outer_sets depth_bits (G.vol X) k K S"
  let ?w = "min B.lw B.hw"
  have step: "?step (K,e) S = pieces ?w (deep_exact S (?refine K e))"
    if "K \<subseteq> Q" "S \<subseteq> K" for K e S
    using Suc.IH[OF subset_trans[OF that(1) Suc.prems(1)] that(2)] by (cases "e < d") simp_all
  have inner: "deep_children Q (local_split_plan Q) = node_kids (budget_shape Q)"
    using local_split_plan_post[OF Suc.prems(1)] by blast
  have outer: "pieces ?w (deep_exact A (local_split_plan Q)) =
    map (\<lambda>S. S \<inter> A) (local_outer_sets Q)"
    unfolding clip_local_pieces[OF Suc.prems(2)] local_outer_sets_def
    by (simp only: residual_local_pieces[OF Suc.prems(1) h])
  have eq: "splice_pieces ?step (node_kids (budget_shape Q)) (map (\<lambda>S. S \<inter> A) (local_outer_sets Q)) =
      pieces ?w (deep_exact A (graft_deep ?refine Q (local_split_plan Q)))"
    using splice_pieces_graft[where expand="?step" and refine="?refine" and plan="local_split_plan Q"
      and ks="[]" and rest="[]", OF Suc.prems(2) step]
    by (simp only: inner outer append_Nil2 list.case)
  show ?case by (cases "2^depth_bits * G.vol Q \<le> G.vol X"; simp add: eq)
qed

theorem residual_node_outer:
  assumes Q: "Q \<subseteq> V" and h: "B.bH \<le> B.bN"
  shows "node_outer (residual_band_node X depth_bits Q) =
    number_cores 0 (residual_outer_sets depth_bits (G.vol X) (8*depth_bits) Q Q)"
  unfolding residual_band_node_def deep_band_node_def
  by (simp only: band_node.sel residual_outer_sets_correct[OF Q subset_refl h] number_cores_exact)

theorem residual_node_assembly:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and run: "computed_division X depth_bits A = Inr fs" and b: "6 \<le> b"
  shows "residual_band_node X depth_bits A =
    Band_Node A (map (frontier_child d) fs) B.lt (128*B.bS)
      (number_cores 0 (residual_outer_sets depth_bits (G.vol X) (8*depth_bits) A A)) B.lw (512*B.bN)"
proof -
  have h: "B.bH \<le> B.bN" by (rule B.residual_grid_order[OF b])
  have hs: "B.hS \<le> B.bS" unfolding B.hS_def B.bS_def by (rule mult_le_mono2[OF h])
  have lw: "B.lw \<le> B.hw" unfolding B.lw_def B.hw_def
    by (rule div_le_mono2) (use h B.params_pos(4) in simp_all)
  have lt: "B.lt \<le> B.ht" using div_le_mono2[OF B.params_pos(5) hs, of D] by simp
  show ?thesis
    unfolding residual_node_children[OF X inv A run, symmetric]
      residual_node_outer[OF subset_trans[OF A X] h, symmetric]
    by (simp only: residual_band_node_def deep_band_node_def band_node.sel min_absorb1[OF lt]
        min_absorb1[OF lw] max_absorb1[OF hs] max_absorb1[OF h])
qed

end

end
