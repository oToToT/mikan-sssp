section \<open>The heavy ending on the ambient graph\<close>
theory Deep_Heavy
  imports Deep_Wide Deep_Parameters
begin

context band_divider
begin

definition ending_radius where
  "ending_radius i = D + wide_radius D hS i"

definition ending_node where
  "ending_node P ps qs = band_heavy_node_at P ending_radius ps qs"

theorem ending_node_post:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and inv: "call_inv E c P d"
    and out: "settled_balls E c P s True (4*D) mass ps"
    and inward: "settled_balls E c P s False (4*D) mass qs"
    and scale: "32*D \<le> d"
    and big: "\<And>out. G.vol P < 4*G.vol (oriented_ball E c P s out (7*D))"
  shows "node_domain (ending_node P ps qs) = P \<and>
    band_lawful E c d (ending_node P ps qs) \<and>
    kids_ok P (node_kids (ending_node P ps qs)) \<and>
    (\<forall>(B,e)\<in>set (node_kids (ending_node P ps qs)).
      e < d \<longrightarrow> s \<in> B \<and> directed_balls.compact_at (walk_radius E c P) (4*D) s B)"
  unfolding ending_node_def
proof (rule band_heavy_post_at[OF P s inv out inward])
  show "8*(4*D) \<le> d" using scale by simp
  show "ending_radius hS \<le> 2*(4*D)"
    using params_pos(5) by (simp add: ending_radius_def wide_radius_def)
  show "ending_radius i \<le> ending_radius j" if "i \<le> j" for i j
    using wide_radius_mono[OF that, of D hS] by (simp add: ending_radius_def)
  show "ending_radius i + D div hS \<le> ending_radius (Suc i)" for i
    using wide_radius_step[of D hS i 1] by (simp add: ending_radius_def add.assoc)
  show "ending_radius i + hw \<le> ending_radius (i+bG)" for i
  proof -
    have "D*bG div hS = hw" using params_pos by (simp add: hS_def hw_def mult_ac)
    then show ?thesis using wide_radius_step[of D hS i bG] by (simp add: ending_radius_def add.assoc)
  qed
  show "G.vol P \<le> 8*G.vol (oriented_ball E c P s out (ending_radius 0))" for out
    using big[of out] by (simp add: ending_radius_def wide_radius_def)
qed

end

context csr_regions
begin

abbreviation "ending_points out P s \<equiv>
  queue_view.points N (st out) (to out) (eid out) cst P mass s (4*D) arrange"

definition computed_ending where
  "computed_ending b P s =
    band_divider.ending_node mass L D d b P (ending_points True P s) (ending_points False P s)"

theorem computed_ending_post:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and inv: "call_inv E c P d"
    and b: "1 \<le> b" and L: "L = (2^b)^8" and D: "D = d div 32"
    and big: "\<And>out. G.vol P < 4*prefix_weight mass (ending_points out P s) (7*D)"
  shows "node_domain (computed_ending b P s) = P \<and>
    band_lawful E c d (computed_ending b P s) \<and>
    band_divider.kids_ok mass L E c d P (node_kids (computed_ending b P s))"
proof -
  interpret Band: band_divider V mass L E c D d points b
    by (rule band_divider.intro[OF divider.trace_divider_axioms],
        rule band_divider_axioms.intro[OF b L]) (use deep_division_grid D in simp_all)
  interpret Wide: csr_regions V mass L N st to eid cst E c "4*D" d arrange
    by (rule csr_regions_axioms)
  have points: "settled_balls E c P s out (4*D) mass (ending_points out P s)" for out
    by (rule Wide.region_points(1)[OF P s])
  have scale: "32*D \<le> d" unfolding D by (simp add: less_eq_div_iff_mult_less_eq)
  have heavy: "G.vol P < 4*G.vol (oriented_ball E c P s out (7*D))" for out
  proof -
    interpret S: settled_balls E c P s out "4*D" mass "ending_points out P s" by (rule points)
    have "7*D \<le> 2*(4*D)" by simp
    then show ?thesis using S.prefix_facts(2) big[of out] unfolding G.vol_def by simp
  qed
  show ?thesis unfolding computed_ending_def using Band.ending_node_post[OF P s inv points points scale heavy] by blast
qed

end

end
