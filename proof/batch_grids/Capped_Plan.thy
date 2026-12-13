section \<open>Recording a local plan on the finer grid\<close>
theory Capped_Plan
  imports Thin_Grid
begin

context settled_balls
begin

lemma wide_ball_children:
  assumes A: "A \<subseteq> U" and radii: "r \<le> q" "q \<le> 2*D"
  defines "C \<equiv> A \<inter> ball r" and "K \<equiv> A \<inter> ball q"
  shows "low_pad A height (level r) outward (q-r) = (if outward then K else A-C)"
    "high_pad A height (level r) outward (q-r) = (if outward then A-C else K)"
proof -
  have r: "r \<le> 2*D" using radii by linarith
  have step: "int(q-r) = int q - int r" by (rule of_nat_diff[OF radii(1)])
  have left: "level r + (if outward then int(q-r) else 0) = (if outward then level q else level r)"
    unfolding level_def step by (cases outward; simp)
  have right: "level r - (if outward then 0 else int(q-r)) = (if outward then level r else level q)"
    unfolding level_def step by (cases outward; simp)
  note core = core_level[OF r] and pad = core_level[OF radii(2)]
  show "low_pad A height (level r) outward (q-r) = (if outward then K else A-C)"
    unfolding C_def K_def low_pad_def left using A core pad by (cases outward) auto
  show "high_pad A height (level r) outward (q-r) = (if outward then A-C else K)"
    unfolding C_def K_def high_pad_def right using A core pad by (cases outward) auto
qed

end

context band_csr
begin

lemma cap_collector:
  assumes P: "P\<subseteq>V" and ok: "cap_ok P tr"
  shows "local_division V ((!) mass) L P E c d cap_skin (\<lambda>U W s. local_of (tr U W s)) (divider.large_balls P)"
proof
  show "P\<subseteq>V" using P .
  show "1\<le>d" using diam by arith
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  note cases = cap_ok_cases[OF ok U W s]
  show "local_of (tr U W s)=Heavy_Directions \<Longrightarrow> divider.large_balls P s"
    using cases(1) by (cases "tr U W s") auto
  fix out A B
  assume "local_of (tr U W s)=Light_Direction out A B"
  then obtain Z where t: "tr U W s = Band_Cut out A B Z" by (cases "tr U W s") auto
  show "s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
    G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
    (if out then padded_split E c cap_skin U B (U-A) else padded_split E c cap_skin W (W-A) B)"
    using cases(2)[OF t] by blast
qed

definition cap_light_cut where
  "cap_light_cut P out Q s =
    map_option (\<lambda>i. (settled_balls.height E c Q s out D,
       settled_balls.level out (cap_rad i), out, cap_rad (Suc i) - cap_rad i))
       (cap_index (G.vol P) (points out Q s))"

lemma cap_light_cut_post:
  assumes Q: "Q \<subseteq> V" and s: "s \<in> Q"
    and split: "cap_trial (G.vol P) (points out Q s) = Some (A,B,Z)"
  shows "\<exists>h r p. cap_light_cut P out Q s = Some (h,r,out,p) \<and>
    rises E c Q h \<and> cap_skin \<le> Suc p \<and>
    low_pad Q h r out p = (if out then B else Q-A) \<and>
    high_pad Q h r out p = (if out then Q-A else B) \<and>
    (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band cap_peel h r Q"
proof -
  interpret S: settled_balls E c Q s out D mass "points out Q s" by (rule divider.traces[OF Q s])
  let ?ps = "points out Q s" and ?T = "G.vol P"
  let ?f = "\<lambda>i. prefix_weight mass ?ps (cap_rad i)"
  obtain i where pick: "cap_index ?T ?ps = Some i"
    using split unfolding cap_trial_def by (cases "cap_index ?T ?ps") auto
  then obtain k where ch: "local_pick L ?T Gr.G0 ?f Gr.N0 = Some (Light_Cut k i)"
    unfolding cap_index_def by (auto split: option.splits band_choice.splits)
  have k: "k < Gr.N0" "i < 4*Gr.G0*k+3*Gr.G0" using local_pick_light[OF ch] by simp_all
  have end_le: "4*Gr.G0*Suc k \<le> cap_shells" by (rule mult_le_mono2) (use k in simp)
  have ib: "i \<le> cap_shells" "Suc i \<le> cap_shells" "i+Gr.G0 \<le> cap_shells" using k end_le by simp_all
  have r: "cap_rad i \<le> cap_rad (Suc i)" "cap_rad (Suc i) \<le> 2*D"
    by (rule grid_mono, simp, use cap_rad_le[OF ib(2)] in linarith)
  have band: "cap_rad i + cap_peel \<le> 2*D" using grid_step[of D cap_shells i Gr.G0] cap_rad_le[OF ib(3)] by linarith
  have b: "A = Q \<inter> S.ball (cap_rad i)" "B = Q \<inter> S.ball (cap_rad (Suc i))"
    using split S.prefix_facts(1)[OF order_trans[OF r]] S.prefix_facts(1)[OF r(2)] S.ball_sub
    unfolding cap_trial_def pick by auto
  have peel: "Z = band cap_peel S.height (S.level (cap_rad i)) Q"
    using split S.prefix_band_level[OF band] unfolding cap_trial_def pick by simp
  have pad: "cap_skin \<le> Suc (cap_rad (Suc i)-cap_rad i)" using grid_step[of D cap_shells i 1] by simp
  let ?h = "S.height" and ?r = "S.level (cap_rad i)" and ?p = "cap_rad (Suc i)-cap_rad i"
  have cut: "cap_light_cut P out Q s = Some (?h,?r,out,?p)"
    unfolding cap_light_cut_def pick by simp
  have lo: "low_pad Q ?h ?r out ?p = (if out then B else Q-A)"
    and hi: "high_pad Q ?h ?r out ?p = (if out then Q-A else B)"
    using S.wide_ball_children[OF subset_refl r] by (simp_all only: b)
  have core: "if out then A = {v\<in>Q. ?h v \<le> ?r} else A = {v\<in>Q. ?r < ?h v}"
    using S.core_level(1)[OF order_trans[OF r]] b(1) by (cases out) auto
  show ?thesis
    by (intro exI[of _ ?h] exI[of _ ?r] exI[of _ ?p] conjI cut S.height_rises pad lo hi core peel)
qed

lemma cap_cut_post:
  assumes P: "P \<subseteq> V" and sub: "U \<subseteq> P" "W \<subseteq> P"
    and s: "s \<in> U \<inter> W" and run: "cap_budget_trial P U W s = Band_Cut out A K Z"
  defines "Q \<equiv> if out then U else W"
  shows "\<exists>h r p. cap_light_cut P out Q s = Some (h,r,out,p) \<and>
    rises E c Q h \<and> cap_skin \<le> Suc p \<and>
    low_pad Q h r out p = (if out then K else Q-A) \<and>
    high_pad Q h r out p = (if out then Q-A else K) \<and>
    (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band cap_peel h r Q"
proof -
  have Q: "Q \<subseteq> P" "s \<in> Q" unfolding Q_def using sub s by auto
  have side: "cap_full P out Q s = Side_Light A K Z"
    unfolding Q_def by (rule cap_measured(3)[OF P sub s run])
  have cut: "cap_trial (G.vol P) (points out Q s) = Some (A,K,Z)"
    by (rule cap_full_trial(1)[OF P Q side])
  show ?thesis by (rule cap_light_cut_post[OF subset_trans[OF Q(1) P] Q(2) cut])
qed

definition cap_plan where
  "cap_plan P =
     (case collect_layout G.vol P (cap_budget_trial P) (cap_light_cut P)
        (\<lambda>s. Inner.thin_plan P {s}) d (sorted_list_of_set P) P P of
        None \<Rightarrow> Deep_Leaf d
      | Some (cv,plan) \<Rightarrow> plan)"

abbreviation "cap_collection P \<equiv>
  band_collect G.vol P (cap_budget_trial P) (sorted_list_of_set P) P P"

lemma cap_cases:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  obtains (center) s where "cap_collection P = Some (Band_Center s)" "s \<in> P" "divider.large_balls P s"
    | (side) out xs R where "cap_collection P = Some (Band_Side out xs R)"
        "B.kids_ok P (map (\<lambda>K. (K,d)) (side_kids out xs R))"
proof -
  interpret C: local_division V "(!) mass" L P E c d cap_skin
    "\<lambda>U W s. local_of (cap_budget_trial P U W s)" "divider.large_balls P"
    by (rule cap_collector[OF P cap_budget_ok[OF P]])
  have incl: "P \<inter> P \<subseteq> set (sorted_list_of_set P)" using G.finite_sub[OF P] by simp
  obtain cv where cv: "C.collect (sorted_list_of_set P) P P = Some cv" "C.cover_post P P cv"
    using C.collect_correct[OF subset_refl subset_refl incl] by blast
  let ?run = "band_collect G.vol P (cap_budget_trial P) (sorted_list_of_set P) P P"
  have projection: "map_option project_cover ?run = Some cv"
    using band_collect_project[of G.vol P "cap_budget_trial P" "sorted_list_of_set P" P P] cv(1)
    by (simp add: C.collect_def)
  obtain cover where cover: "?run = Some cover" "project_cover cover = cv" using projection by auto
  show thesis
  proof (cases cover)
    case (Band_Center s)
    have "cv = Heavy_Center s" using cover(2) unfolding Band_Center by simp
    then have h: "s \<in> P" "divider.large_balls P s" using cv(2) by simp_all
    show thesis by (rule center[OF cover(1)[unfolded Band_Center] h])
  next
    case (Band_Side out xs R)
    let ?ks = "side_kids out xs R"
    have re: "cv = Light_Cover out ?ks" using cover(2) Band_Side by simp
    have side_ok: "C.side_post P ?ks" using cv(2) unfolding re by simp
    have ref: "padded_refinement E c cap_skin P ?ks" and pieces: "\<forall>B\<in>set ?ks. B\<subseteq>P \<and> 8*G.vol B\<le>7*G.vol P"
      and phi: "sum_list (map C.child_price ?ks) \<le> real (G.vol P)*C.density_at_root"
      using side_ok unfolding C.side_post_def by blast+
    have dv: "1 \<le> d" using divider.diam by simp
    have ordinary: "call_inv E c X d" if "X \<subseteq> P" for X by (rule call_inv_mono[OF inv that G.finite_sub[OF P] order_refl])
    have mass_cover: "G.vol P \<le> sum_list (map G.vol ?ks)" by (rule divider.padded_mass[OF ref P])
    have price: "(\<Sum>B\<leftarrow>?ks. Phi (real L) (real (G.vol B)) (real d)) \<le> Phi (real L) (real (G.vol P)) (real d)"
      using phi by (simp add: Phi_def mult.assoc)
    have kids: "B.kids_ok P (map (\<lambda>B. (B, d)) ?ks)"
      using pieces ordinary dv mass_cover price by (auto simp: comp_def)
    show thesis by (rule side[OF cover(1)[unfolded Band_Side] kids])
  qed
qed

lemma cap_side_plan:
  fixes side :: bool
  assumes P: "P \<subseteq> V" and side: "cap_collection P = Some (Band_Side side xs R)"
  shows "deep_plan_ok E c cap_skin P (cap_plan P) \<and>
    deep_children P (cap_plan P) = map (\<lambda>K. (K,d)) (side_kids side xs R) \<and>
    pieces cap_peel (deep_exact P (cap_plan P)) = side_pieces side xs R"
proof -
  note run = side
  have cuts:
    "\<exists>h r p. cap_light_cut P out Q s = Some (h,r,out,p) \<and> rises E c Q h \<and> cap_skin \<le> Suc p \<and>
     low_pad Q h r out p = (if out then K else Q-A) \<and>
     high_pad Q h r out p = (if out then Q-A else K) \<and>
     (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band cap_peel h r Q"
    if pre: "U \<subseteq> P" "W \<subseteq> P" "s \<in> U \<inter> W" "cap_budget_trial P U W s = Band_Cut out A K Z"
      and Q: "Q = (if out then U else W)" for U W s out A K Z Q
  proof -
    obtain h r p where cut:
      "cap_light_cut P out Q s = Some (h,r,out,p)"
      "rises E c Q h" "cap_skin \<le> Suc p"
      "low_pad Q h r out p = (if out then K else Q-A)"
      "high_pad Q h r out p = (if out then Q-A else K)"
      "if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}"
      "Z = band cap_peel h r Q"
      using cap_cut_post[OF P pre] unfolding Q by blast
    show ?thesis using cut by (intro exI[of _ h] exI[of _ r] exI[of _ p]) simp
  qed
  have plans:
    "\<exists>plan. collect_layout G.vol P (cap_budget_trial P) (cap_light_cut P)
        (\<lambda>s. Inner.thin_plan P {s}) d (sorted_list_of_set P) P P =
        Some (Band_Side side xs R,plan) \<and>
      deep_plan_ok E c (cap_skin) P plan \<and>
      deep_children P plan = map (\<lambda>K. (K,d)) (side_kids side xs R) \<and>
      pieces cap_peel (deep_exact P plan) = side_pieces side xs R"
  proof -
    have "\<exists>plan. collect_layout G.vol P (cap_budget_trial P) (cap_light_cut P)
        (\<lambda>s. Inner.thin_plan P {s}) d (sorted_list_of_set P) P P =
        Some (Band_Side side xs R,plan) \<and>
      deep_plan_ok E c (cap_skin) (if side then P else P) plan \<and>
      deep_children (if side then P else P) plan = map (\<lambda>K. (K,d)) (side_kids side xs R) \<and>
      pieces cap_peel (deep_exact (if side then P else P) plan) = side_pieces side xs R"
      by (rule band_collect_plan[OF run subset_refl subset_refl])
         (simp only: Let_def, rule cuts[OF _ _ _ _ refl]; assumption)
    then show ?thesis by simp
  qed  show ?thesis unfolding cap_plan_def using plans by (elim exE conjE, simp)
qed

lemma cap_width:
  "cap_skin \<le> B.ht"
  "cap_peel = D div (4*Gr.N0)"
  "cap_peel \<le> Inner.peel"
proof -
  have pos: "0 < B.hS" "0 < 4*Gr.H0" by (simp_all add: Inner.length)
  have more: "B.hS \<le> cap_shells" unfolding Inner.length by (rule mult_le_mono2) simp
  show "cap_skin \<le> B.ht" using div_le_mono2[OF pos(1) more, of D] by simp
  show eq: "cap_peel = D div (4*Gr.N0)" by (simp add: mult_ac)
  show "cap_peel \<le> Inner.peel" unfolding eq by (rule div_le_mono2[OF pos(2)]) simp
qed

lemma cap_center_plan:
  assumes hit: "cap_collection P = Some (Band_Center s)"
  shows "cap_plan P = Inner.thin_plan P {s}"
    "B.band_center cap_budget_trial P = Some s"
  unfolding cap_plan_def B.band_center_def collect_layout_heavy[OF hit] by (simp_all add: hit)

lemma cap_big:
  assumes "divider.large_balls P s"
  shows "G.vol P \<le> 8 * G.vol (set_ball P {s} out D)"
  using assms by (simp add: seeded_balls.ball_def)

lemma cap_middle:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and large: "divider.large_balls P s"
  defines "K \<equiv> Inner.outer_ball P {s} True \<inter> Inner.outer_ball P {s} False"
  shows "s \<in> K" "directed_balls.compact_at (walk_radius E c P) D s K"
proof -
  have seed: "{s} \<subseteq> Inner.outer_ball P {s} out" for out
    by (rule seeded_balls.seed_in) (use s in simp)
  show "s \<in> K" using seed[of True] seed[of False] unfolding K_def by blast
  have bound: "Inner.outer_ball P {s} out \<subseteq> set_ball P {s} out (2*D)" for out
    by (rule seeded_balls.ball_mono[OF Inner.direction_post(2)[OF P cap_big[OF large]]])
  interpret Balls: directed_balls "walk_radius E c P" by (rule walk_radius_directed)
  show "Balls.compact_at D s K" using bound[of True] bound[of False]
    unfolding K_def Balls.compact_at_def seeded_balls.ball_def oriented_ball_def by auto
qed

theorem cap_plan_post:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and scale: "16*D \<le> d"
  shows "deep_plan_ok E c cap_skin P (cap_plan P) \<and>
    B.kids_ok P (deep_children P (cap_plan P)) \<and>
    (\<forall>(K,j)\<in>set (deep_children P (cap_plan P)). j < d \<longrightarrow>
      (\<exists>s. B.band_center cap_budget_trial P = Some s \<and> s \<in> K \<and>
         directed_balls.compact_at (walk_radius E c P) D s K))"
proof (cases rule: cap_cases[OF P inv, case_names center side])
  case (side out xs R)
  show ?thesis using side(2) cap_side_plan[OF P side(1)] by auto
next
  case (center s)
  note big = cap_big[OF center(3)]
  note thin = Inner.thin_plan_children[OF P big]
  have ok: "deep_plan_ok E c cap_skin P (Inner.thin_plan P {s})"
    by (rule deep_plan_ok_weaken[OF thin(1) cap_width(1)])
  have ne: "P \<noteq> {}" using center(2) by blast
  interpret Balls: directed_balls "walk_radius E c P" by (rule walk_radius_directed)
  have one: "walk_radius E c P s (2*D) s" unfolding walk_radius_def
    by (intro exI[of _ "[s]"]) (use center(2) in simp)
  have seed: "Balls.compact_at D s {s}" by (simp add: Balls.compact_at_def one)
  have kids: "B.kids_ok P (deep_children P (Inner.thin_plan P {s}))"
    using Inner.thin_post(3)[OF P subset_refl ne big seed inv scale]
    by (simp add: Inner.thin_node_def deep_band_node_def)
  show ?thesis unfolding cap_center_plan[OF center(1)]
    apply (rule conjI[OF ok conjI[OF kids]])
    using cap_middle[OF P center(2,3)] by (auto simp: thin(2))
qed

end
subsection \<open>Following the capped cuts down to the cutoff\<close>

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
