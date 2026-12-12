section \<open>The computed residual division\<close>
theory Deep_Division
  imports "Mikan_Band.Band_Budget"
begin

lemma padded_refinement_weaken:
  assumes "padded_refinement E c w Q ks" and "t \<le> w"
  shows "padded_refinement E c t Q ks"
  using assms
proof (induction rule: padded_refinement.induct)
  case (leaf E c w Q)
  show ?case by (rule padded_refinement.leaf)
next
  case (split E c w Q A B ls rs)
  have cut: "padded_split E c t Q A B"
    using split.hyps(1) split.prems unfolding padded_split_def by (meson order_trans)
  show ?case by (rule padded_refinement.split[OF cut split.IH(1,2)[OF split.prems]])
qed

context band_divider
begin

text \<open>
  Only the half-diameter child carries a center. This child is a leaf of
  the division and becomes a restart witness when it exceeds the cutoff.
  The other children keep the same diameter and continue on the same grid.
\<close>

definition division_children where
  "division_children btr P =
     map (\<lambda>(B,e). (B, if e < d then band_center btr P else None))
       (node_kids (band_shape btr P))"

theorem band_residual_contract:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and btr: "\<And>P. P \<subseteq> X \<Longrightarrow> trial_ok P (btr P)"
  shows "residual_division X G.vol depth_bits (min lt ht) E c
    (directed_balls.compact_at (walk_radius E c X) D) (division_children btr)"
proof
  fix A assume A: "A \<subseteq> X" and "G.vol X < 2^depth_bits*G.vol A"
  let ?nd = "band_shape btr A"
  let ?kids = "node_kids ?nd"
  have sub: "A \<subseteq> V" using A X by blast
  have call: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  note all = band_shape_geometry[where btr=btr, OF sub call btr[OF A]]
  have lawful: "band_lawful E c d ?nd" and dom: "node_domain ?nd = A" using all by blast+
  have kids: "kids_ok A ?kids" using all by blast
  have ref: "padded_refinement E c (pad_width ?nd) A (map fst ?kids)"
    using lawful dom by (cases ?nd) (simp add: band_lawful_def)
  have width: "min lt ht \<le> pad_width ?nd" using all by blast
  show "padded_refinement E c (min lt ht) A (map fst (division_children btr A))"
    using padded_refinement_weaken[OF ref width] by (simp add: division_children_def comp_def case_prod_unfold)
  have sums: "sum_list (map (G.vol \<circ> fst) (division_children btr A)) = (\<Sum>(B,e)\<leftarrow>?kids. G.vol B)"
    by (simp add: division_children_def comp_def case_prod_unfold)
  show "G.vol A \<le> sum_list (map (G.vol \<circ> fst) (division_children btr A))"
    unfolding sums using kids by blast
  have mem: "\<exists>e. (B,e) \<in> set ?kids \<and> q = (if e < d then band_center btr A else None)"
    if "(B,q) \<in> set (division_children btr A)" for B q
  proof -
    let ?f = "\<lambda>(B,e). (B, if e < d then band_center btr A else None)"
    have "(B,q) \<in> ?f ` set ?kids"
      using that by (simp only: division_children_def set_map)
    then obtain y where y: "y \<in> set ?kids" "(B,q) = ?f y"
      by (rule imageE)
    obtain B' e where e: "y = (B',e)" by (cases y)
    have "B' = B" "q = (if e < d then band_center btr A else None)" using y(2) e by simp_all
    then show ?thesis using y(1) e by auto
  qed
  have keep: "B \<subseteq> A" "e \<le> d" "e=d \<Longrightarrow> 8*G.vol B \<le> 7*G.vol A"
    if "(B,e) \<in> set ?kids" for B e
    using kids that diam by force+
  have center: "\<exists>s. band_center btr A = Some s \<and> s \<in> B \<and>
    directed_balls.compact_at (walk_radius E c A) D s B"
    if "(B,e) \<in> set ?kids" "e < d" for B e using all that by force
  show "\<And>B q. (B,q) \<in> set (division_children btr A) \<Longrightarrow> B \<subseteq> A"
    by (meson keep(1) mem)
  show "\<And>B. (B,None) \<in> set (division_children btr A) \<Longrightarrow> 8*G.vol B \<le> 7*G.vol A"
  proof -
    fix B assume hit: "(B,None) \<in> set (division_children btr A)"
    obtain e where kid: "(B,e) \<in> set ?kids"
      and tag: "None = (if e < d then band_center btr A else None)"
      using mem[OF hit] by blast
    have "\<not> e < d"
    proof
      assume less: "e < d"
      from center[OF kid less] tag less show False by auto
    qed
    with keep(2)[OF kid] have "e = d" by simp
    then show "8*G.vol B \<le> 7*G.vol A" by (rule keep(3)[OF kid])
  qed
  fix B s assume hit: "(B,Some s) \<in> set (division_children btr A)"
  obtain e where kid: "(B,e) \<in> set ?kids"
    and tag: "Some s = (if e < d then band_center btr A else None)"
    using mem[OF hit] by blast
  have e: "e < d" "band_center btr A = Some s" using tag by (auto split: if_splits)
  have local: "s \<in> B" "directed_balls.compact_at (walk_radius E c A) D s B"
    using center[OF kid e(1)] e(2) by auto
  interpret Local: directed_balls "walk_radius E c A" by (rule walk_radius_directed)
  interpret Ambient: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have lift: "walk_radius E c A u r v \<Longrightarrow> walk_radius E c X u r v" for u r v
    using A unfolding walk_radius_def by blast
  show "s \<in> B \<and> Ambient.compact_at D s B"
    using local lift unfolding Local.compact_at_def Ambient.compact_at_def by blast
qed

end

context band_csr
begin

abbreviation "computed_division X depth_bits R \<equiv>
  residual_division.residual_result X G.vol depth_bits (B.division_children budget_trial) R"

theorem computed_division_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "case computed_division X depth_bits R of Inl (Q,u) \<Rightarrow>
      Q \<subseteq> R \<and> G.vol X < 2^depth_bits*G.vol Q \<and> u \<in> Q \<and>
      directed_balls.compact_at (walk_radius E c X) D u Q
    | Inr frontier_pieces \<Rightarrow> padded_refinement E c (min B.lt B.ht) R (map fst frontier_pieces) \<and>
        (\<forall>(Q,q)\<in>set frontier_pieces. Q \<subseteq> R \<and> 2^depth_bits*G.vol Q \<le> G.vol X)"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (use X in \<open>auto intro: budget_trial_ok\<close>)
  show ?thesis by (rule C.residual_result_correct[OF R G.vol_mono[OF R X]])
qed

end

end
