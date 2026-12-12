section \<open>Reconstructing the computed residual frontier\<close>
theory Deep_Flat_Division
  imports Deep_Local_Cuts Deep_Division
begin

primrec flat_division where
  "flat_division local_cut volume depth_bits M d 0 = (\<lambda>Q. Deep_Leaf d)"
| "flat_division local_cut volume depth_bits M d (Suc k) = (\<lambda>Q.
    if 2^depth_bits*volume Q \<le> M then Deep_Leaf d
    else graft_deep (\<lambda>K e. if e < d then Deep_Leaf e else flat_division local_cut volume depth_bits M d k K)
      Q (local_cut Q))"

context band_csr
begin

abbreviation "residual_plan X depth_bits k \<equiv>
  flat_division local_split_plan G.vol depth_bits (G.vol X) d k"

fun frontier_child where
  "frontier_child diam (K,q) = (K, if q = None then diam else diam div 2)"

theorem residual_plan_children:
  assumes A: "A \<subseteq> V" and inv: "call_inv E c A d"
  shows "deep_plan_ok E c (min B.lt B.ht) A (residual_plan X depth_bits k A) \<and>
    deep_children A (residual_plan X depth_bits k A) =
       map (frontier_child d) (frontier (divide_to_cutoff X G.vol depth_bits (B.division_children budget_trial) k A None)) \<and>
    (\<forall>(Q,e)\<in>set (deep_children A (residual_plan X depth_bits k A)).
       Q \<subseteq> A \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv E c Q e)"
  using A inv
proof (induction k arbitrary: A)
  case 0
  then show ?case using diam by simp
next
  case (Suc k)
  show ?case
  proof (cases "2^depth_bits*G.vol A \<le> G.vol X")
    case True
    then show ?thesis using Suc.prems diam by simp
  next
    case False
    let ?refine = "\<lambda>K e. if e < d then Deep_Leaf e else residual_plan X depth_bits k K"
    let ?tag = "\<lambda>(B,e). (B, if e < d then B.band_center budget_trial A else None)"
    let ?node = "budget_shape A"
    let ?children = "node_kids ?node"
    let ?step = "\<lambda>(B,q). divide_to_cutoff X G.vol depth_bits (B.division_children budget_trial) k B q"
    have plan: "deep_plan_ok E c (min B.lt B.ht) A (local_split_plan A)"
      "deep_children A (local_split_plan A) = ?children"
      using local_split_plan_post[OF Suc.prems(1)] by blast+
    note geometry = B.band_shape_geometry[where btr=budget_trial,
      OF Suc.prems budget_trial_ok[OF Suc.prems(1)]]
    have actual: "B.kids_ok A ?children" using geometry by blast
    have each: "B \<subseteq> V" "call_inv E c B e" "e \<le> d" "1 \<le> e" "B \<subseteq> A"
      if "(B,e) \<in> set ?children" for B e
      using actual that Suc.prems(1) by force+
    have half: "e = d div 2" if "(B,e) \<in> set ?children" "e < d" for B e
    proof (cases rule: budget_collect_cases[OF Suc.prems(1), case_names center side])
      case (center s)
      then show ?thesis using that by (auto simp: B.band_shape_def B.band_heavy_node_def Let_def)
    next
      case (side out xs R)
      then show ?thesis using that by (auto simp: B.band_shape_def)
    qed
    have center: "B.band_center budget_trial A \<noteq> None"
      if "(B,e) \<in> set ?children" "e < d" for B e
      using geometry that by (fastforce simp: option.distinct)
    have fmt: "deep_plan_ok E c (min B.lt B.ht) B (?refine B e) \<and>
      deep_children B (?refine B e) = map (frontier_child d) (frontier (?step (?tag (B,e)))) \<and>
      (\<forall>(Q,k)\<in>set (deep_children B (?refine B e)).
         Q \<subseteq> B \<and> 1 \<le> k \<and> k \<le> d \<and> call_inv E c Q k)"
      if "(B,e) \<in> set ?children" for B e
    proof (cases "e < d")
      case True
      then show ?thesis using center[OF that True] each[OF that] half[OF that True] by (cases k) simp_all
    next
      case False
      have "e = d" using each(3)[OF that] False by simp
      then show ?thesis using Suc.IH[OF each(1)[OF that]] each(2)[OF that] False by simp
    qed
    have ok: "deep_plan_ok E c (min B.lt B.ht) A (graft_deep ?refine A (local_split_plan A))"
      by (rule graft_deep_ok[OF plan(1)]) (use fmt in \<open>auto simp: plan(2)\<close>)
    have eq: "map (\<lambda>(B,e). deep_children B (?refine B e)) ?children =
              map (\<lambda>y. map (frontier_child d) (frontier (?step (?tag y)))) ?children"
    proof (rule map_cong[OF refl])
      fix x assume hit: "x \<in> set ?children"
      obtain B e where x: "x = (B,e)" by (cases x)
      show "(\<lambda>(B,e). deep_children B (?refine B e)) x =
        map (frontier_child d) (frontier (?step (?tag x)))"
        using fmt[OF hit[unfolded x]] unfolding x prod.case by blast
    qed
    have "deep_children A (graft_deep ?refine A (local_split_plan A)) =
          map (frontier_child d) (concat (map (frontier \<circ> ?step) (B.division_children budget_trial A)))"
      unfolding graft_deep_children plan(2) B.division_children_def
      by (simp add: map_concat comp_def case_prod_unfold eq[unfolded B.division_children_def case_prod_unfold])
    moreover have "(\<forall>(Q,k)\<in>set (deep_children A (graft_deep ?refine A (local_split_plan A))).
        Q \<subseteq> A \<and> 1 \<le> k \<and> k \<le> d \<and> call_inv E c Q k)"
      unfolding graft_deep_children plan(2)
    proof (intro ballI)
      fix y assume hit: "y \<in> set (concat (map (\<lambda>(K,e). deep_children K (?refine K e)) ?children))"
      obtain x where x: "x \<in> set ?children" "y \<in> set ((\<lambda>(K,e). deep_children K (?refine K e)) x)"
        using hit by (auto simp only: set_concat set_map image_iff)
      obtain B e where x': "x = (B,e)" by (cases x)
      obtain Q k' where y: "y = (Q,k')" by (cases y)
      have child: "(Q,k') \<in> set (deep_children B (?refine B e))" using x(2) unfolding x' y by simp
      have rec: "(\<forall>(K,j)\<in>set (deep_children B (?refine B e)).
          K \<subseteq> B \<and> 1 \<le> j \<and> j \<le> d \<and> call_inv E c K j)"
        using fmt[OF x(1)[unfolded x']] by blast
      have A: "B \<subseteq> A" by (rule each(5)[OF x(1)[unfolded x']])
      show "case y of (Q,k) \<Rightarrow> Q \<subseteq> A \<and> 1 \<le> k \<and> k \<le> d \<and> call_inv E c Q k"
        using bspec[OF rec child] unfolding y prod.case using A by (meson subset_trans)
    qed
    ultimately show ?thesis using ok False by (simp add: comp_def)
  qed
qed

theorem residual_plan_post:
  assumes A: "A \<subseteq> V" and inv: "call_inv E c A d"
  shows "deep_plan_ok E c (min B.lt B.ht) A (residual_plan X depth_bits k A) \<and>
    map fst (deep_children A (residual_plan X depth_bits k A)) =
       map fst (frontier (divide_to_cutoff X G.vol depth_bits (B.division_children budget_trial) k A None)) \<and>
    (\<forall>(Q,e)\<in>set (deep_children A (residual_plan X depth_bits k A)).
       Q \<subseteq> A \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv E c Q e)"
proof -
  have project: "fst \<circ> frontier_child d = fst" by (auto simp: fun_eq_iff)
  note kids = residual_plan_children[where X=X and depth_bits=depth_bits and k=k, OF A inv]
  have eq: "deep_children A (residual_plan X depth_bits k A) =
    map (frontier_child d) (frontier (divide_to_cutoff X G.vol depth_bits (B.division_children budget_trial) k A None))"
    using kids by blast
  show ?thesis using kids by (simp add: eq project)
qed

definition residual_band_node where
  "residual_band_node X depth_bits A =
    deep_band_node A (residual_plan X depth_bits (8*depth_bits) A)
      (min B.lt B.ht) (min B.lw B.hw) (128 * (max B.bS B.hS)) (512 * (max B.bN B.bH))"

lemma residual_band_node_lawful:
  assumes A: "A \<subseteq> V" and inv: "call_inv E c A d"
  shows "node_domain (residual_band_node X depth_bits A) = A"
    "band_lawful E c d (residual_band_node X depth_bits A)"
proof -
  show "node_domain (residual_band_node X depth_bits A) = A"
    by (simp add: residual_band_node_def deep_band_node_def)
  have plan: "deep_plan_ok E c (min B.lt B.ht) A (residual_plan X depth_bits (8*depth_bits) A)"
    using residual_plan_post[OF assms] by blast
  have inner: "2*d \<le> Suc (128 * (max B.bS B.hS)) * min B.lt B.ht"
  proof -
    have "2*d \<le> Suc (128 * (max B.bS B.hS)) * B.lt"
      by (rule order_trans[OF B.caps(1)], rule mult_le_mono1) (simp add: mult_le_mono2)
    moreover have "2*d \<le> Suc (128 * (max B.bS B.hS)) * B.ht"
      by (rule order_trans[OF B.caps(3)], rule mult_le_mono1) (simp add: mult_le_mono2)
    ultimately show ?thesis by (simp add: min_def)
  qed
  have outer: "2*d \<le> Suc (512 * (max B.bN B.bH)) * Suc (min B.lw B.hw)"
  proof -
    have "2*d \<le> Suc (512 * (max B.bN B.bH)) * Suc B.lw"
      by (rule order_trans[OF B.caps(2)], rule mult_le_mono1) (simp add: mult_le_mono2)
    moreover have "2*d \<le> Suc (512 * (max B.bN B.bH)) * Suc B.hw"
      by (rule order_trans[OF B.caps(4)], rule mult_le_mono1) (simp add: mult_le_mono2)
    ultimately show ?thesis by (simp add: min_def)
  qed
  show "band_lawful E c d (residual_band_node X depth_bits A)" unfolding residual_band_node_def
    by (rule deep_band_lawful[OF plan _ inner outer]) simp
qed


lemma residual_node_children:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and run: "computed_division X depth_bits A = Inr frontier_pieces"
  shows "node_kids (residual_band_node X depth_bits A) = map (frontier_child d) frontier_pieces"
proof -
  let ?tree = "divide_to_cutoff X G.vol depth_bits (B.division_children budget_trial) (8*depth_bits) A None"
  let ?plan = "residual_plan X depth_bits (8*depth_bits) A"
  have AX: "A \<subseteq> V" by (rule subset_trans[OF A X])
  have call: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
       (meson subset_trans X budget_trial_ok)
  have fs: "frontier_pieces = frontier ?tree"
  proof (cases "List.find (\<lambda>p. G.vol X < 2^depth_bits*G.vol (fst p)) (frontier ?tree)")
    case None
    then show ?thesis using run
      by (simp only: C.residual_result_def C.divide_residual_def Let_def
         option.case sum.inject; simp)
  next
    case (Some p)
    obtain Q q where p: "p = (Q,q)" by (cases p)
    show ?thesis using run Some unfolding p
      by (simp only: C.residual_result_def C.divide_residual_def Let_def
         option.case prod.case sum.distinct)
  qed
  have "deep_children A ?plan = map (frontier_child d) (frontier ?tree)"
    using residual_plan_children[where X=X and depth_bits=depth_bits and k="8*depth_bits", OF AX call] by blast
  then show ?thesis by (simp only: residual_band_node_def deep_band_node_def band_node.sel fs)
qed

theorem residual_band_node_requests:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and run: "computed_division X depth_bits A = Inr frontier_pieces"
  shows "\<forall>(B,e)\<in>set (node_kids (residual_band_node X depth_bits A)).
     B \<subseteq> A \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv E c B e \<and> 2^depth_bits*G.vol B \<le> G.vol X"
proof -
  have AX: "A \<subseteq> V" by (rule subset_trans[OF A X])
  have call: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  let ?plan = "residual_plan X depth_bits (8*depth_bits) A"
  have small: "\<forall>(Q,q)\<in>set frontier_pieces. Q \<subseteq> A \<and> 2^depth_bits*G.vol Q \<le> G.vol X"
    using computed_division_post[where depth_bits=depth_bits, OF X inv A] unfolding run by simp
  note plan = residual_plan_post[where X=X and depth_bits=depth_bits and k="8*depth_bits", OF AX call]
  have sets: "deep_children A ?plan = map (frontier_child d) frontier_pieces"
    using residual_node_children[OF X inv A run] by (simp only: residual_band_node_def deep_band_node_def band_node.sel)
  have good: "B \<subseteq> A \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv E c B e \<and> 2^depth_bits*G.vol B \<le> G.vol X"
    if hit: "(B,e) \<in> set (deep_children A ?plan)" for B e
  proof -
    obtain q where "(B,q) \<in> set frontier_pieces" using hit unfolding sets by force
    then show ?thesis using plan hit small by force
  qed
  show ?thesis unfolding residual_band_node_def deep_band_node_def
  proof (simp only: band_node.sel, intro ballI)
    fix x assume hit: "x \<in> set (deep_children A ?plan)"
    obtain B e where x: "x = (B,e)" by (cases x)
    show "case x of (B,e) \<Rightarrow>
      B \<subseteq> A \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv E c B e \<and> 2^depth_bits*G.vol B \<le> G.vol X"
      unfolding x prod.case by (rule good[OF hit[unfolded x]])
  qed
qed

end

end
