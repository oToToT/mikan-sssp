section \<open>Conservation for a local plan with a shared remainder\<close>
theory Capped_Plan
  imports Common_Chain
begin

context band_csr
begin

abbreviation "cap_density P \<equiv> (1+log 2 (G.vol P)/(12*real L))*(1+log 2 d/(96*real L))"
abbreviation "cap_phi ks \<equiv> (\<Sum>(K,e)\<leftarrow>ks. Phi (real L) (real (G.vol K)) (real e))"
abbreviation "cap_live P q K e \<equiv> (K \<subseteq> P \<and> 1 \<le> e \<and> e \<le> d \<and>
  (8*G.vol K \<le> 7*G.vol P \<or> 2*e \<le> d) \<and> call_inv E c K e \<and> (e < d \<longrightarrow>
    e = d div 2 \<and> (\<exists>s. q=Some s \<and> s\<in>K \<and> directed_balls.compact_at (walk_radius E c P) D s K)))"

definition chain_post where
  "chain_post P R q ks \<longleftrightarrow> (\<forall>(K,e)\<in>set ks. cap_live P q K e) \<and>
     cap_phi ks \<le> real (G.vol R)*cap_density P"

lemma density_le:
  assumes P: "P \<subseteq> V" and R: "R \<subseteq> P"
  shows "Phi (real L) (real (G.vol R)) (real d) \<le> real (G.vol R)*cap_density P"
  using Phi_le[where L="real L" and g="real (G.vol R)" and y="real (G.vol P)" and e="real d" and e'="real d"]
    G.L_pos G.vol_mono[OF R P] diam G.nat_real_cases[of "G.vol R"] by (simp add: mult.assoc)

lemma chain_short:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and R: "R \<subseteq> P" and sm: "4*G.vol R \<le> 3*G.vol P"
  shows "chain_post P R None [(R,d)]"
proof -
  have call: "call_inv E c R d" by (rule call_inv_mono[OF inv R G.finite_sub[OF P] order_refl])
  have little: "8*G.vol R \<le> 7*G.vol P" using sm by arith
  show ?thesis using density_le[OF P R] diam call R little by (simp add: chain_post_def)
qed

lemma chain_light:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and R: "R \<subseteq> P" and s: "s\<in>R"
    and cut: "cap_budget_trial P R R s = Band_Cut out A B Z" and tail: "chain_post P (R-A) q ks"
  shows "chain_post P R q (if out then (B,d)#ks else ks@[(B,d)])"
proof -
  note data = light_data[OF P R s cut]
  have bp: "B\<subseteq>P" and ar: "A\<subseteq>R" using data(2,3) R by blast+
  note p = G.pad_facts[OF data(2) bp P data(4,5)]
  have den: "0\<le>1+log 2 d/(96*real L)" using diam G.L_pos by simp
  have budget: "Phi (real L) (real (G.vol B)) (real d) \<le> real(G.vol A)*cap_density P"
    using mult_right_mono[OF p(1) den] by (simp only: Phi_def mult.assoc)
  have rv: "G.vol A\<le>G.vol R" by (rule G.vol_mono[OF ar subset_trans[OF R P]])
  have prev: "G.vol (R-A)=G.vol R-G.vol A" by (rule G.vol_diff) (use R ar P in blast)+
  have total: "Phi (real L) (real (G.vol B)) (real d)+cap_phi ks \<le> real(G.vol R)*cap_density P"
  proof -
    have "Phi (real L) (real (G.vol B)) (real d)+cap_phi ks \<le>
      real(G.vol A)*cap_density P+real(G.vol (R-A))*cap_density P"
      by (rule add_mono[OF budget]) (use tail in \<open>simp add: chain_post_def\<close>)
    also have "\<dots>=real(G.vol R)*cap_density P" by (simp only: prev of_nat_diff[OF rv] left_diff_distrib; simp)
    finally show ?thesis .
  qed
  have call: "call_inv E c B d" by (rule call_inv_mono[OF inv bp G.finite_sub[OF P] order_refl])
  have ok: "cap_live P q B d" using call p(2) bp diam by simp
  have more: "\<forall>(K,e)\<in>set ks. cap_live P q K e" using tail by (simp add: chain_post_def)
  show ?thesis using ok more total p(2) by (cases out) (simp_all add: chain_post_def add.commute)
qed

lemma chain_heavy_kids:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
    and R: "R\<subseteq>P" and s: "s\<in>R" and h: "divider.large_balls R s"
  shows "B.kids_ok R (deep_children R (Inner.thin_plan R {s}))"
proof -
  have ne: "R\<noteq>{}" using s by blast
  interpret Balls: directed_balls "walk_radius E c P" by (rule walk_radius_directed)
  have one: "walk_radius E c P s (4*D) s" unfolding walk_radius_def
    by (intro exI[of _ "[s]"]) (use s R in auto)
  have seed: "Balls.compact_at D s {s}" by (simp add: Balls.compact_at_def one)
  show ?thesis using Inner.thin_post(3)[OF P R ne cap_big[OF h] seed inv scale]
    by (simp add: Inner.thin_node_def deep_band_node_def)
qed

lemma chain_heavy:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
    and R: "R\<subseteq>P" and s: "s\<in>R" and h: "divider.large_balls R s"
  shows "chain_post P R (Some s) (deep_children R (Inner.thin_plan R {s}))"
proof -
  let ?ks = "deep_children R (Inner.thin_plan R {s})"
  note kids = chain_heavy_kids[OF P inv scale R s h]
  have phi: "cap_phi ?ks \<le> real (G.vol R)*cap_density P"
    by (rule order_trans[OF _ density_le[OF P R]]) (use kids in blast)
  have small: "8*G.vol K \<le> 7*G.vol P \<or> 2*e \<le> d" if k: "(K,e)\<in>set ?ks" for K e
  proof -
    have "8*G.vol K \<le> 7*G.vol R \<or> 2*e \<le> d" using kids k by force
    then show ?thesis using G.vol_mono[OF R P] by arith
  qed
  interpret Local: directed_balls "walk_radius E c R" by (rule walk_radius_directed)
  interpret Ambient: directed_balls "walk_radius E c P" by (rule walk_radius_directed)
  have lift: "walk_radius E c R u r v \<Longrightarrow> walk_radius E c P u r v" for u r v
    using R unfolding walk_radius_def by blast
  have mark: "e=d div 2 \<and> s\<in>K \<and> Ambient.compact_at D s K" if "(K,e)\<in>set ?ks" "e < d" for K e
  proof -
    have rv: "R\<subseteq>V" using R P by blast
    have "e=d div 2 \<and> s\<in>K \<and> Local.compact_at D s K" using that cap_middle[OF rv s h]
      by (auto simp: Inner.thin_plan_children(2)[OF rv cap_big[OF h]])
    then show ?thesis using lift unfolding Local.compact_at_def Ambient.compact_at_def by blast
  qed
  have live: "cap_live P (Some s) K e" if k: "(K,e)\<in>set ?ks" for K e
  proof -
    have "K\<subseteq>R \<and> 1\<le>e \<and> e\<le>d \<and> call_inv E c K e" using kids k by force
    then show ?thesis using R small[OF k] mark[OF k] by blast
  qed
  show ?thesis unfolding chain_post_def using phi live by auto
qed

theorem valid_chain_post:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
    and R: "R\<subseteq>P" and good: "valid_chain P R tr"
  shows "deep_plan_ok E c cap_skin R (chain_plan P R tr) \<and>
    chain_post P R (chain_tag tr) (chain_kids P R tr)"
  using R good
proof (induction tr arbitrary: R)
  case (Local_Stop X q)
  show ?case
  proof (cases q)
    case None
    have sm: "4*G.vol R \<le> 3*G.vol P" using Local_Stop.prems(2) None by simp
    show ?thesis using chain_short[OF P inv Local_Stop.prems(1) sm] by (simp add: None)
  next
    case (Some s)
    have s: "s\<in>R" "cap_budget_trial P R R s = Band_Heavy" using Local_Stop.prems(2) Some by simp_all
    note h = common_heavy[OF P Local_Stop.prems(1) s]
    note ok = Inner.thin_plan_children(1)[OF subset_trans[OF Local_Stop.prems(1) P] cap_big[OF h]]
    show ?thesis using chain_heavy[OF P inv scale Local_Stop.prems(1) s(1) h]
      deep_plan_ok_weaken[OF ok cap_width(1)] by (simp add: Some)
  qed
next
  case (Local_Cut s out A B Z tr)
  have sub: "R-A\<subseteq>P" using Local_Cut.prems(1) by blast
  have data: "s\<in>R" "cap_budget_trial P R R s = Band_Cut out A B Z" "valid_chain P (R-A) tr"
    using Local_Cut.prems(2) by simp_all
  note tail = Local_Cut.IH[OF sub data(3)]
  note light = chain_light[OF P inv Local_Cut.prems(1) data(1,2) conjunct2[OF tail]]
  note geom = chain_cut[OF P Local_Cut.prems(1) data(1,2), where tr=tr]
  show ?case by (simp only: geom(1)[OF conjunct1[OF tail]] geom(2) chain_tag.simps light simp_thms)
qed

lemma cap_children_small:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
    and k: "(K,e)\<in>set (deep_children P (cap_plan P))" "e<d"
  shows "e=d div 2 \<and> (\<exists>s. cap_center P=Some s \<and> s\<in>K \<and>
       directed_balls.compact_at (walk_radius E c P) D s K)"
  using conjunct2[OF valid_chain_post[OF P inv scale subset_refl collection_valid[OF P]]] k
  unfolding cap_plan_def chain_post_def by force

theorem cap_plan_post:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
  shows "deep_plan_ok E c cap_skin P (cap_plan P) \<and>
    B.kids_ok P (deep_children P (cap_plan P)) \<and>
    (\<forall>(K,j)\<in>set (deep_children P (cap_plan P)). j < d \<longrightarrow>
      (\<exists>s. cap_center P = Some s \<and> s \<in> K \<and>
         directed_balls.compact_at (walk_radius E c P) D s K))"
proof -
  let ?ks = "deep_children P (cap_plan P)"
  have ok: "deep_plan_ok E c cap_skin P (cap_plan P)" and post: "chain_post P P (cap_center P) ?ks"
    using valid_chain_post[OF P inv scale subset_refl collection_valid[OF P]] by (simp_all add: cap_plan_def)
  have cover: "G.vol P \<le> (\<Sum>(B,e)\<leftarrow>?ks. G.vol B)"
    using divider.padded_mass[OF deep_plan_padded[OF ok] P] by (simp add: comp_def case_prod_unfold)
  have live: "\<forall>(K,e)\<in>set ?ks. cap_live P (cap_center P) K e" using post by (simp add: chain_post_def)
  have phi: "cap_phi ?ks \<le> Phi (real L) (real (G.vol P)) (real d)"
    using post unfolding chain_post_def by (simp add: Phi_def mult.assoc)
  show ?thesis using ok cover live phi by auto
qed

end
subsection \<open>Following the capped cuts down to the cutoff\<close>

locale grid_csr = band_csr +
  assumes grid_scale: "32*D \<le> d"
begin

abbreviation "cap_kids P \<equiv> deep_children P (cap_plan P)"

definition cap_children where
  "cap_children P = map (\<lambda>(K,j). (K, if j < d then cap_center P else None)) (cap_kids P)"

lemma cap_half:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and kid: "(K,j) \<in> set (cap_kids P)" "j < d"
  shows "j = d div 2"
  using cap_children_small[OF P inv grid_scale kid] by blast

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
  have mem: "\<exists>e. (B,e) \<in> set ?kids \<and> q = (if e < d then cap_center A else None)"
    if "(B,q) \<in> set (cap_children A)" for B q
  proof -
    let ?f = "\<lambda>(B,e). (B, if e < d then cap_center A else None)"
    have "(B,q) \<in> ?f ` set ?kids"
      using that by (simp only: cap_children_def set_map)
    then obtain y where y: "y \<in> set ?kids" "(B,q) = ?f y"
      by (rule imageE)
    obtain B' e where e: "y = (B',e)" by (cases y)
    have "B' = B" "q = (if e < d then cap_center A else None)" using y(2) e by simp_all
    then show ?thesis using y(1) e by auto
  qed
  have keep: "B \<subseteq> A" "e \<le> d" "e=d \<Longrightarrow> 8*G.vol B \<le> 7*G.vol A"
    if "(B,e) \<in> set ?kids" for B e
    using kids that diam by force+
  have center: "\<exists>s. cap_center A = Some s \<and> s \<in> B \<and>
    directed_balls.compact_at (walk_radius E c A) D s B"
    if "(B,e) \<in> set ?kids" "e < d" for B e using all that by force
  show "\<And>B q. (B,q) \<in> set (cap_children A) \<Longrightarrow> B \<subseteq> A"
    by (meson keep(1) mem)
  show "\<And>B. (B,None) \<in> set (cap_children A) \<Longrightarrow> 8*G.vol B \<le> 7*G.vol A"
  proof -
    fix B assume hit: "(B,None) \<in> set (cap_children A)"
    obtain e where kid: "(B,e) \<in> set ?kids"
      and tag: "None = (if e < d then cap_center A else None)"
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
    and tag: "Some s = (if e < d then cap_center A else None)"
    using mem[OF hit] by blast
  have e: "e < d" "cap_center A = Some s" using tag by (auto split: if_splits)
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
    let ?tag = "\<lambda>(B,e). (B, if e < d then cap_center A else None)"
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
    have center: "cap_center A \<noteq> None"
      if "(B,e) \<in> set ?children" "e < d" for B e
      using geometry that by (fastforce simp: option.distinct)
    have fmt: "deep_plan_ok E c cap_skin B (?refine B e) \<and>
      deep_children B (?refine B e) = map (frontier_child d) (frontier (?step (?tag (B,e)))) \<and>
      (\<forall>(Q,k)\<in>set (deep_children B (?refine B e)).
         Q \<subseteq> B \<and> 1 \<le> k \<and> k \<le> d \<and> call_inv E c Q k)"
      if "(B,e) \<in> set ?children" for B e
    proof (cases "e < d")
      case True
      then show ?thesis using center[OF that True] each[OF that] half[OF that True] by (cases k) auto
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
