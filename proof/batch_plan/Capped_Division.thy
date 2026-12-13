section \<open>Following the capped cuts down to the cutoff\<close>
theory Capped_Division
  imports Capped_Plan
begin

locale grid_csr = band_csr +
  assumes grid_scale: "16*D \<le> d"
begin

abbreviation "cap_kids P \<equiv> deep_children P (cap_plan P)"

definition cap_children where
  "cap_children P = map (\<lambda>(K,j). (K, if j < d then B.band_center cap_budget_trial P else None)) (cap_kids P)"

lemma cap_half:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and kid: "(K,j) \<in> set (cap_kids P)" "j < d"
  shows "j = d div 2"
proof (cases rule: cap_cases[OF P inv, case_names center side])
  case (center s)
  show ?thesis using kid unfolding cap_center_plan(1)[OF center(1)]
    Inner.thin_plan_children(2)[OF P cap_big[OF center(3)]] by auto
next
  case (side out xs R)
  show ?thesis using kid cap_side_plan[OF P side(1)] by auto
qed

theorem cap_residual_contract:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "residual_division X G.vol depth_bits cap_skin E c
    (directed_balls.compact_at (walk_radius E c X) D) cap_children"
proof
  fix A assume A: "A \<subseteq> X" and "G.vol X < 2^depth_bits*G.vol A"
  let ?kids = "cap_kids A"
  have sub: "A \<subseteq> V" using A X by blast
  have call: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  note all = cap_plan_post[OF sub call grid_scale]
  have kids: "B.kids_ok A ?kids" using all by blast
  have ref: "padded_refinement E c cap_skin A (map fst ?kids)" by (rule deep_plan_padded[OF conjunct1[OF all]])
  show "padded_refinement E c cap_skin A (map fst (cap_children A))"
    using ref by (simp add: cap_children_def comp_def case_prod_unfold)
  have sums: "sum_list (map (G.vol \<circ> fst) (cap_children A)) = (\<Sum>(B,e)\<leftarrow>?kids. G.vol B)"
    by (simp add: cap_children_def comp_def case_prod_unfold)
  show "G.vol A \<le> sum_list (map (G.vol \<circ> fst) (cap_children A))"
    unfolding sums using kids by blast
  have mem: "\<exists>e. (B,e) \<in> set ?kids \<and> q = (if e < d then B.band_center cap_budget_trial A else None)"
    if "(B,q) \<in> set (cap_children A)" for B q
  proof -
    let ?f = "\<lambda>(B,e). (B, if e < d then B.band_center cap_budget_trial A else None)"
    have "(B,q) \<in> ?f ` set ?kids"
      using that by (simp only: cap_children_def set_map)
    then obtain y where y: "y \<in> set ?kids" "(B,q) = ?f y"
      by (rule imageE)
    obtain B' e where e: "y = (B',e)" by (cases y)
    have "B' = B" "q = (if e < d then B.band_center cap_budget_trial A else None)" using y(2) e by simp_all
    then show ?thesis using y(1) e by auto
  qed
  have keep: "B \<subseteq> A" "e \<le> d" "e=d \<Longrightarrow> 8*G.vol B \<le> 7*G.vol A"
    if "(B,e) \<in> set ?kids" for B e
    using kids that diam by force+
  have center: "\<exists>s. B.band_center cap_budget_trial A = Some s \<and> s \<in> B \<and>
    directed_balls.compact_at (walk_radius E c A) D s B"
    if "(B,e) \<in> set ?kids" "e < d" for B e using all that by force
  show "\<And>B q. (B,q) \<in> set (cap_children A) \<Longrightarrow> B \<subseteq> A"
    by (meson keep(1) mem)
  show "\<And>B. (B,None) \<in> set (cap_children A) \<Longrightarrow> 8*G.vol B \<le> 7*G.vol A"
  proof -
    fix B assume hit: "(B,None) \<in> set (cap_children A)"
    obtain e where kid: "(B,e) \<in> set ?kids"
      and tag: "None = (if e < d then B.band_center cap_budget_trial A else None)"
      using mem[OF hit] by blast
    have "\<not> e < d"
    proof
      assume less: "e < d"
      from center[OF kid less] tag less show False by auto
    qed
    with keep(2)[OF kid] have "e = d" by simp
    then show "8*G.vol B \<le> 7*G.vol A" by (rule keep(3)[OF kid])
  qed
  fix B s assume hit: "(B,Some s) \<in> set (cap_children A)"
  obtain e where kid: "(B,e) \<in> set ?kids"
    and tag: "Some s = (if e < d then B.band_center cap_budget_trial A else None)"
    using mem[OF hit] by blast
  have e: "e < d" "B.band_center cap_budget_trial A = Some s" using tag by (auto split: if_splits)
  have local: "s \<in> B" "directed_balls.compact_at (walk_radius E c A) D s B"
    using center[OF kid e(1)] e(2) by auto
  interpret Local: directed_balls "walk_radius E c A" by (rule walk_radius_directed)
  interpret Ambient: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have lift: "walk_radius E c A u r v \<Longrightarrow> walk_radius E c X u r v" for u r v
    using A unfolding walk_radius_def by blast
  show "s \<in> B \<and> Ambient.compact_at D s B"
    using local lift unfolding Local.compact_at_def Ambient.compact_at_def by blast
qed

abbreviation "cap_flat X depth_bits k \<equiv>
  flat_division cap_plan G.vol depth_bits (G.vol X) d k"

theorem cap_flat_children:
  assumes A: "A \<subseteq> V" and inv: "call_inv E c A d"
  shows "deep_plan_ok E c cap_skin A (cap_flat X depth_bits k A) \<and>
    deep_children A (cap_flat X depth_bits k A) =
       map (frontier_child d) (frontier (divide_to_cutoff X G.vol depth_bits cap_children k A None)) \<and>
    (\<forall>(Q,e)\<in>set (deep_children A (cap_flat X depth_bits k A)).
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
    let ?refine = "\<lambda>K e. if e < d then Deep_Leaf e else cap_flat X depth_bits k K"
    let ?tag = "\<lambda>(B,e). (B, if e < d then B.band_center cap_budget_trial A else None)"
    let ?children = "cap_kids A"
    let ?step = "\<lambda>(B,q). divide_to_cutoff X G.vol depth_bits cap_children k B q"
    note geometry = cap_plan_post[OF Suc.prems grid_scale]
    note plan = conjunct1[OF geometry]
    have actual: "B.kids_ok A ?children" using geometry by blast
    have each: "B \<subseteq> V" "call_inv E c B e" "e \<le> d" "1 \<le> e" "B \<subseteq> A"
      if "(B,e) \<in> set ?children" for B e
      using actual that Suc.prems(1) by force+
    have half: "e = d div 2" if "(B,e) \<in> set ?children" "e < d" for B e
      by (rule cap_half[OF Suc.prems that])
    have center: "B.band_center cap_budget_trial A \<noteq> None"
      if "(B,e) \<in> set ?children" "e < d" for B e
      using geometry that by (fastforce simp: option.distinct)
    have fmt: "deep_plan_ok E c cap_skin B (?refine B e) \<and>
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
    have ok: "deep_plan_ok E c cap_skin A (graft_deep ?refine A (cap_plan A))"
      by (rule graft_deep_ok[OF plan]) (use fmt in auto)
    have eq: "map (\<lambda>(B,e). deep_children B (?refine B e)) ?children =
              map (\<lambda>y. map (frontier_child d) (frontier (?step (?tag y)))) ?children"
    proof (rule map_cong[OF refl])
      fix x assume hit: "x \<in> set ?children"
      obtain B e where x: "x = (B,e)" by (cases x)
      show "(\<lambda>(B,e). deep_children B (?refine B e)) x =
        map (frontier_child d) (frontier (?step (?tag x)))"
        using fmt[OF hit[unfolded x]] unfolding x prod.case by blast
    qed
    have "deep_children A (graft_deep ?refine A (cap_plan A)) =
          map (frontier_child d) (concat (map (frontier \<circ> ?step) (cap_children A)))"
      unfolding graft_deep_children cap_children_def
      by (simp add: map_concat comp_def case_prod_unfold eq[unfolded cap_children_def case_prod_unfold])
    moreover have "(\<forall>(Q,k)\<in>set (deep_children A (graft_deep ?refine A (cap_plan A))).
        Q \<subseteq> A \<and> 1 \<le> k \<and> k \<le> d \<and> call_inv E c Q k)"
      unfolding graft_deep_children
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

theorem cap_flat_post:
  assumes A: "A \<subseteq> V" and inv: "call_inv E c A d"
  shows "deep_plan_ok E c cap_skin A (cap_flat X depth_bits k A) \<and>
    map fst (deep_children A (cap_flat X depth_bits k A)) =
       map fst (frontier (divide_to_cutoff X G.vol depth_bits cap_children k A None)) \<and>
    (\<forall>(Q,e)\<in>set (deep_children A (cap_flat X depth_bits k A)).
       Q \<subseteq> A \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv E c Q e)"
proof -
  have project: "fst \<circ> frontier_child d = fst" by (auto simp: fun_eq_iff)
  note kids = cap_flat_children[where X=X and depth_bits=depth_bits and k=k, OF A inv]
  have eq: "deep_children A (cap_flat X depth_bits k A) =
    map (frontier_child d) (frontier (divide_to_cutoff X G.vol depth_bits cap_children k A None))"
    using kids by blast
  show ?thesis using kids by (simp add: eq project)
qed

end
end
