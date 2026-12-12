section \<open>Cut heights in the computed residual split\<close>
theory Deep_Local_Cuts
  imports Deep_Layout Deep_Parameters "Mikan_Band.Band_Bill"
begin

lemma deep_plan_ok_weaken:
  assumes "deep_plan_ok E c w Q plan" "t \<le> w"
  shows "deep_plan_ok E c t Q plan"
  using assms by (induction plan arbitrary: Q) auto

text \<open>Record the chosen heights and radii along with the cover.
  When a later trial returns a heavy center, the earlier light cuts
  play no role. If a side wins, retain exactly its cuts and put the
  padded child on the side indicated by the search direction.\<close>

fun attach_cut where
  "attach_cut d None plan = plan"
| "attach_cut d (Some (h,r,out,p)) plan =
    (if out then Deep_Cut h r True p (Deep_Leaf d) plan
     else Deep_Cut h r False p plan (Deep_Leaf d))"

fun attach_side where
  "attach_side d out triple pick (Band_Center s,plan) = (Band_Center s,plan)"
| "attach_side d out triple pick (Band_Side side xs R,plan) =
     (join_cut out triple (Band_Side side xs R), if out = side then attach_cut d pick plan else plan)"

fun collect_layout where
  "collect_layout volume P trial_fn choose_fn heavy_fn d [] U W =
     map_option (\<lambda>cv. (cv,Deep_Leaf d)) (band_collect volume P trial_fn [] U W)"
| "collect_layout volume P trial_fn choose_fn heavy_fn d (s#ss) U W =
    (if 4*volume U \<le> 3*volume P then Some (Band_Side True [] U,Deep_Leaf d)
     else if 4*volume W \<le> 3*volume P then Some (Band_Side False [] W,Deep_Leaf d)
     else if s \<notin> U \<inter> W then collect_layout volume P trial_fn choose_fn heavy_fn d ss U W
     else case trial_fn U W s of
       Band_Heavy \<Rightarrow> Some (Band_Center s,heavy_fn s)
     | Band_Cut out A K Z \<Rightarrow>
         map_option (attach_side d out (A,K,Z) (choose_fn out (if out then U else W) s))
           (collect_layout volume P trial_fn choose_fn heavy_fn d ss
              (if out then U-A else U) (if out then W else W-A)))"

lemma join_cut_heavy [simp]:
  "join_cut out triple y = Band_Center s \<longleftrightarrow> y = Band_Center s"
  by (cases y) simp_all

lemma collect_layout_heavy:
  assumes "band_collect volume P trial_fn cs U W = Some (Band_Center s)"
  shows "collect_layout volume P trial_fn choose_fn heavy_fn d cs U W = Some (Band_Center s,heavy_fn s)"
  using assms
proof (induction cs arbitrary: U W)
  case Nil then show ?case by (auto split: if_splits)
next
  case (Cons u us)
  have step: "3*volume P < 4*volume U" "3*volume P < 4*volume W" using Cons.prems
    by (auto split: if_splits)
  show ?case
  proof (cases "u \<in> U \<inter> W")
    case False then show ?thesis using step Cons.prems by (simp add: Cons.IH)
  next
    case hit: True
    show ?thesis
    proof (cases "trial_fn U W u")
      case Band_Heavy then show ?thesis using step hit Cons.prems by simp
    next
      case (Band_Cut out A K Z)
      have tail: "band_collect volume P trial_fn us (if out then U-A else U) (if out then W else W-A)
         = Some (Band_Center s)"
        using Cons.prems step hit by (cases out; auto simp: Band_Cut split: option.splits band_cover.splits)
      show ?thesis using step hit by (simp add: Band_Cut Cons.IH[OF tail])
    qed
  qed
qed

lemma band_collect_plan:
  assumes run: "band_collect volume P trial_fn cs U W = Some (Band_Side side xs R)"
    and sub: "U \<subseteq> P" "W \<subseteq> P"
    and cut: "\<And>U W s out A K Z. U \<subseteq> P \<Longrightarrow> W \<subseteq> P \<Longrightarrow>
      s \<in> U \<inter> W \<Longrightarrow> trial_fn U W s = Band_Cut out A K Z \<Longrightarrow>
      let Q = (if out then U else W) in
      \<exists>h r p. choose_fn out Q s = Some (h,r,out,p) \<and> rises E c Q h \<and> t \<le> Suc p \<and>
        low_pad Q h r out p = (if out then K else Q-A) \<and>
        high_pad Q h r out p = (if out then Q-A else K) \<and>
        (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band w h r Q"
  shows "\<exists>plan. collect_layout volume P trial_fn choose_fn heavy_fn d cs U W =
      Some (Band_Side side xs R,plan) \<and>
    deep_plan_ok E c t (if side then U else W) plan \<and>
    deep_children (if side then U else W) plan = map (\<lambda>K. (K,d)) (side_kids side xs R) \<and>
    pieces w (deep_exact (if side then U else W) plan) = side_pieces side xs R"
  using run sub
proof (induction cs arbitrary: U W xs)
  case Nil
  then have "xs = []" "R = (if side then U else W)" by (auto split: if_splits)
  then show ?case using Nil.prems(1)
    by (intro exI[of _ "Deep_Leaf d"]) (cases side; simp_all split: if_splits)
next
  case (Cons s ss)
  show ?case
  proof (cases "4*volume U \<le> 3*volume P \<or> 4*volume W \<le> 3*volume P")
    case True
    then have "xs = []" "R = (if side then U else W)"
      using Cons.prems(1) by (auto split: if_splits)
    then show ?thesis using Cons.prems(1) True
      by (intro exI[of _ "Deep_Leaf d"]) (cases side; auto split: if_splits)
  next
    case large: False
    show ?thesis
    proof (cases "s \<in> U \<inter> W")
      case False
      have "band_collect volume P trial_fn ss U W = Some (Band_Side side xs R)"
        using Cons.prems(1) large False by simp
      then show ?thesis using Cons.IH[OF _ Cons.prems(2,3)] large False by simp
    next
      case center: True
      show ?thesis
      proof (cases "trial_fn U W s")
        case Band_Heavy
        then show ?thesis using Cons.prems(1) large center by simp
      next
        case (Band_Cut out A K Z)
        let ?U = "if out then U-A else U"
        let ?W = "if out then W else W-A"
        let ?Q = "if out then U else W"
        obtain cv where cv: "band_collect volume P trial_fn ss ?U ?W = Some cv"
          "join_cut out (A,K,Z) cv = Band_Side side xs R"
          using Cons.prems(1) large center Band_Cut by (cases out) (auto split: option.splits)
        obtain tail where rec: "band_collect volume P trial_fn ss ?U ?W = Some (Band_Side side tail R)"
          and xs: "xs = (if out = side then (A,K,Z)#tail else tail)"
          using cv by (cases cv) auto
        have sub: "?U \<subseteq> P" "?W \<subseteq> P" using Cons.prems(2,3) by (cases out; auto)+
        obtain plan where tail_layout: "collect_layout volume P trial_fn choose_fn heavy_fn d ss ?U ?W =
            Some (Band_Side side tail R,plan)"
          and plan: "deep_plan_ok E c t (if side then ?U else ?W) plan"
          "deep_children (if side then ?U else ?W) plan = map (\<lambda>K. (K,d)) (side_kids side tail R)"
          "pieces w (deep_exact (if side then ?U else ?W) plan) = side_pieces side tail R"
          using Cons.IH[OF rec sub] by blast
        show ?thesis
        proof (cases "out = side")
          case False
          then show ?thesis using plan xs large center Band_Cut tail_layout
            by (intro exI[of _ plan]) (cases out; cases side; simp_all)
        next
          case same: True
          obtain h r p where pick: "choose_fn out ?Q s = Some (h,r,out,p)"
            and h: "rises E c ?Q h" "t \<le> Suc p"
            "low_pad ?Q h r out p = (if out then K else ?Q-A)"
            "high_pad ?Q h r out p = (if out then ?Q-A else K)"
            "if out then A = {v\<in>?Q. h v \<le> r} else A = {v\<in>?Q. r < h v}"
            "Z = band w h r ?Q"
            using cut[OF Cons.prems(2,3) center Band_Cut] unfolding Let_def by blast
          have exact: "{v\<in>?Q. h v \<le> r} = (if out then A else ?Q-A)"
            "{v\<in>?Q. r < h v} = (if out then ?Q-A else A)" "A \<union> (?Q-A) = ?Q"
            using h(5) by (cases out; auto)+
          let ?next = "if out then Deep_Cut h r True p (Deep_Leaf d) plan
                       else Deep_Cut h r False p plan (Deep_Leaf d)"
          show ?thesis
            by (rule exI[of _ ?next], use h plan exact xs same large center Band_Cut tail_layout pick in \<open>cases out; simp_all add: sup_commute\<close>)
        qed
      qed
    qed
  qed
qed

context band_divider
begin

lemma residual_grid_order:
  assumes b: "6 \<le> b"
  shows "bH \<le> bN"
proof -
  let ?e = "deep_exponent b"
  interpret K: deep_parameters b ?e "2^b" L bG "2^?e"
    by (rule deep_parameters.intro[OF b deep_exponent_choice(1)[OF b] refl L_band bG_def refl
      deep_exponent_choice(2)[OF b]])
  have "bH \<le> (2::nat)^(7*b)" using K.deep_heavy_grid(2) unfolding bH_def .
  also have "\<dots> \<le> bN" by (simp add: bN_def band_blocks_def)
  finally show ?thesis .
qed


definition local_light_cut where
  "local_light_cut P out Q s =
    map_option (\<lambda>i. (settled_balls.height E c Q s out D,
       settled_balls.level out (lrad i), out, lrad (Suc i) - lrad i))
       (light_pick (G.vol P) (pts out Q s))"

lemma local_light_cut_post:
  assumes Q: "Q \<subseteq> V" and s: "s \<in> Q"
    and split: "side_trial (G.vol P) (pts out Q s) = Some (A,B,Z)"
  shows "\<exists>h r p. local_light_cut P out Q s = Some (h,r,out,p) \<and>
    rises E c Q h \<and> lt \<le> Suc p \<and>
    low_pad Q h r out p = (if out then B else Q-A) \<and>
    high_pad Q h r out p = (if out then Q-A else B) \<and>
    (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band lw h r Q"
proof -
  interpret S: settled_balls E c Q s out D mass "pts out Q s" by (rule traces[OF Q s])
  let ?ps = "pts out Q s" and ?T = "G.vol P"
  let ?f = "\<lambda>i. prefix_weight mass ?ps (lrad i)"
  obtain i where pick: "light_pick ?T ?ps = Some i"
    using split unfolding side_trial_def by (cases "light_pick ?T ?ps") auto
  then obtain k where ch: "choose_band L ?T bG ?f bN = Some (Light_Cut k i)"
    unfolding light_pick_def by (auto split: option.splits band_choice.splits)
  have k: "k < bN" "i < 4*bG*k+3*bG" using choose_band_light[OF ch] by simp_all
  have end_le: "4*bG*Suc k \<le> bS" unfolding bS_def by (rule mult_le_mono2) (use k in simp)
  have ib: "i \<le> bS" "Suc i \<le> bS" "i+bG \<le> bS" using k end_le by simp_all
  have r: "lrad i \<le> lrad (Suc i)" "lrad (Suc i) \<le> 2*D"
    by (rule lrad_mono, simp, use lrad_le[OF ib(2)] in linarith)
  have band: "lrad i + lw \<le> 2*D" using lrad_band[of i] lrad_le[OF ib(3)] by linarith
  have b: "A = Q \<inter> S.ball (lrad i)" "B = Q \<inter> S.ball (lrad (Suc i))"
    using split S.prefix_facts(1)[OF order_trans[OF r]] S.prefix_facts(1)[OF r(2)] S.ball_sub
    unfolding side_trial_def pick by auto
  have peel: "Z = band lw S.height (S.level (lrad i)) Q"
    using split S.prefix_band_level[OF band] unfolding side_trial_def pick by simp
  have pad: "lt \<le> Suc (lrad (Suc i)-lrad i)" using lrad_step[of i] by simp
  let ?h = "S.height" and ?r = "S.level (lrad i)" and ?p = "lrad (Suc i)-lrad i"
  have cut: "local_light_cut P out Q s = Some (?h,?r,out,?p)"
    unfolding local_light_cut_def pick by simp
  have lo: "low_pad Q ?h ?r out ?p = (if out then B else Q-A)"
    and hi: "high_pad Q ?h ?r out ?p = (if out then Q-A else B)"
    using S.wide_ball_children[OF subset_refl r] by (simp_all only: b)
  have core: "if out then A = {v\<in>Q. ?h v \<le> ?r} else A = {v\<in>Q. ?r < ?h v}"
    using S.core_level(1)[OF order_trans[OF r]] b(1) by (cases out) auto
  show ?thesis
    by (intro exI[of _ ?h] exI[of _ ?r] exI[of _ ?p] conjI cut S.height_rises pad lo hi core peel)
qed

definition local_heavy_plan where
  "local_heavy_plan P s =
    (let i = heavy_pick (G.vol P) (pts True P s); j = heavy_pick (G.vol P) (pts False P s)
     in Deep_Cut (settled_balls.height E c P s True D) (settled_balls.level True (hvrad i))
          True (hvrad (Suc i)-hvrad i)
          (Deep_Cut (settled_balls.height E c P s False D) (settled_balls.level False (hvrad j))
             False (hvrad (Suc j)-hvrad j) (Deep_Leaf d) (Deep_Leaf (d div 2)))
          (Deep_Leaf d))"

text \<open>A residual merge may ask for a band narrower than the band in
  the local node. Keep the two point lists until this width is known.\<close>

definition heavy_pieces_at where
  "heavy_pieces_at P ps qs w =
    (let i = hvrad (heavy_pick (G.vol P) ps); j = hvrad (heavy_pick (G.vol P) qs);
         oc = prefix_ball ps i; ic = prefix_ball qs j
     in [oc - ic, oc \<inter> prefix_band qs j w, oc \<inter> ic, prefix_band ps i w, P - oc])"

lemma heavy_plan_post:
  assumes P: "P \<subseteq> V" and s: "s \<in> P"
  shows "deep_plan_ok E c ht P (local_heavy_plan P s)"
    "deep_children P (local_heavy_plan P s) = node_kids (band_heavy_node P s)"
    "pieces (band_width (band_heavy_node P s)) (deep_exact P (local_heavy_plan P s)) =
      map snd (node_outer (band_heavy_node P s))"
    "sum_list (map (G.vol \<circ> snd) (node_outer (band_heavy_node P s))) \<le> G.vol P + 2*(G.vol P div bH)"
    "\<And>w. w \<le> hw \<Longrightarrow> pieces w (deep_exact P (local_heavy_plan P s)) =
      heavy_pieces_at P (pts True P s) (pts False P s) w"
proof -
  interpret Out: settled_balls E c P s True D mass "pts True P s" by (rule traces[OF P s])
  interpret In: settled_balls E c P s False D mass "pts False P s" by (rule traces[OF P s])
  let ?i = "heavy_pick (G.vol P) (pts True P s)"
  let ?j = "heavy_pick (G.vol P) (pts False P s)"
  have index: "Suc (heavy_pick (G.vol P) (pts out P s)) \<le> hS"
    "heavy_pick (G.vol P) (pts out P s) + bG \<le> hS" for out
  proof -
    obtain k where k: "k < bH" "heavy_pick (G.vol P) (pts out P s) < 4*bG*k+3*bG"
      using heavy_pick_found[OF heavy_top[OF P s, of out]] by blast
    have "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k(1) in simp)
    then show "Suc (heavy_pick (G.vol P) (pts out P s)) \<le> hS"
      "heavy_pick (G.vol P) (pts out P s) + bG \<le> hS" using k(2) by simp_all
  qed
  have r: "hvrad a \<le> hvrad (Suc a)" "ht \<le> Suc (hvrad (Suc a)-hvrad a)" for a
    using hvrad_step[of a] by simp_all
  have out: "hvrad (Suc ?i) \<le> 2*D" and inward: "hvrad (Suc ?j) \<le> 2*D"
    by (rule hvrad_le[OF index(1)])+
  let ?O = "Out.ball (hvrad ?i)" and ?K = "Out.ball (hvrad (Suc ?i))"
  let ?I = "In.ball (hvrad ?j)" and ?J = "In.ball (hvrad (Suc ?j))"
  have sub: "?O \<subseteq> P" "?K \<subseteq> P" by (rule Out.ball_sub)+
  have pads: "low_pad P Out.height (Out.level (hvrad ?i)) True (hvrad (Suc ?i)-hvrad ?i) = ?K"
    "high_pad P Out.height (Out.level (hvrad ?i)) True (hvrad (Suc ?i)-hvrad ?i) = P-?O"
    "low_pad ?K In.height (In.level (hvrad ?j)) False (hvrad (Suc ?j)-hvrad ?j) = ?K-?I"
    "high_pad ?K In.height (In.level (hvrad ?j)) False (hvrad (Suc ?j)-hvrad ?j) = ?K \<inter> ?J"
    using Out.wide_ball_children[OF subset_refl r(1) out]
      In.wide_ball_children[OF sub(2) r(1) inward] sub by auto
  have in_rises: "rises E c ?K In.height" by (rule rises_mono[OF In.height_rises sub(2)])
  show "deep_plan_ok E c ht P (local_heavy_plan P s)"
    using Out.height_rises in_rises r(2) by (simp add: local_heavy_plan_def Let_def pads)
  have prefix: "prefix_ball (pts True P s) (hvrad ?i) = ?O"
    "prefix_ball (pts True P s) (hvrad (Suc ?i)) = ?K"
    "prefix_ball (pts False P s) (hvrad ?j) = ?I"
    "prefix_ball (pts False P s) (hvrad (Suc ?j)) = ?J"
    by (rule Out.prefix_facts(1)[OF order_trans[OF r(1) out]], rule Out.prefix_facts(1)[OF out],
        rule In.prefix_facts(1)[OF order_trans[OF r(1) inward]], rule In.prefix_facts(1)[OF inward])
  show "deep_children P (local_heavy_plan P s) = node_kids (band_heavy_node P s)"
    by (simp add: local_heavy_plan_def band_heavy_node_def Let_def pads prefix)
  have wide: "hvrad ?i + hw \<le> 2*D" "hvrad ?j + hw \<le> 2*D"
    by (rule order_trans[OF hvrad_band hvrad_le[OF index(2)]])+
  have exact:
    "{v\<in>P. Out.height v \<le> Out.level (hvrad ?i)} = ?O"
    "{v\<in>P. Out.level (hvrad ?i) < Out.height v} = P-?O"
    "{v\<in>?O. In.height v \<le> In.level (hvrad ?j)} = ?O-?I"
    "{v\<in>?O. In.level (hvrad ?j) < In.height v} = ?O \<inter> ?I"
    using Out.core_level[OF order_trans[OF r(1) out]] In.core_level[OF order_trans[OF r(1) inward]] sub(1)
    by auto
  have un: "(?O-?I) \<union> (?O \<inter> ?I) = ?O" "?O \<union> (P-?O) = P" "?O \<union> P = P"
    using sub(1) by blast+
  have bands: "band w Out.height (Out.level (hvrad ?i)) P = prefix_band (pts True P s) (hvrad ?i) w"
    "band w In.height (In.level (hvrad ?j)) ?O = ?O \<inter> prefix_band (pts False P s) (hvrad ?j) w"
    if w: "w \<le> hw" for w
    using Out.prefix_band_level[OF order_trans[OF add_left_mono[OF w] wide(1)]]
      In.prefix_band_level[OF order_trans[OF add_left_mono[OF w] wide(2)]] sub(1)
    by (auto simp: band_def)
  show "pieces w (deep_exact P (local_heavy_plan P s)) =
      heavy_pieces_at P (pts True P s) (pts False P s) w" if "w \<le> hw" for w
    by (simp add: local_heavy_plan_def heavy_pieces_at_def Let_def prefix exact un bands[OF that])
  show "pieces (band_width (band_heavy_node P s)) (deep_exact P (local_heavy_plan P s)) =
      map snd (node_outer (band_heavy_node P s))"
    by (simp add: local_heavy_plan_def band_heavy_node_def Let_def prefix exact un bands[OF order_refl])
  let ?outer = "prefix_band (pts True P s) (hvrad ?i) hw"
  let ?inner = "prefix_band (pts False P s) (hvrad ?j) hw"
  have fin: "finite P" by (rule G.finite_sub[OF P])
  have fO: "finite ?O" by (rule finite_subset[OF sub(1) fin])
  have f: "finite (?O-?I)" "finite (?O \<inter> ?I)" "finite (P-?O)" using fO fin by simp_all
  have dj: "(?O-?I) \<inter> (?O \<inter> ?I) = {}" "?O \<inter> (P-?O) = {}" by blast+
  have inward_sum: "G.vol ((?O-?I) \<union> (?O \<inter> ?I)) = G.vol (?O-?I) + G.vol (?O \<inter> ?I)"
    using sum.union_disjoint[OF f(1,2) dj(1), of "(!) mass"] unfolding G.vol_def .
  have outward_sum: "G.vol (?O \<union> (P-?O)) = G.vol ?O + G.vol (P-?O)"
    using sum.union_disjoint[OF fO f(3) dj(2), of "(!) mass"] unfolding G.vol_def .
  have bq: "G.vol (?O \<inter> ?inner) \<le> G.vol ?inner"
    by (rule vol_Int_le) (simp add: prefix_band_def prefix_ball_def)
  have b: "G.vol ?outer \<le> G.vol P div bH" "G.vol ?inner \<le> G.vol P div bH"
    by (rule heavy_band_vol[OF P s heavy_top[OF P s]])+
  show "sum_list (map (G.vol \<circ> snd) (node_outer (band_heavy_node P s))) \<le> G.vol P + 2*(G.vol P div bH)"
    using inward_sum[unfolded un] outward_sum[unfolded un] bq b
    by (simp add: band_heavy_node_def Let_def prefix comp_def; arith)
qed


end

context band_csr
begin

lemma budget_light_cut_post:
  assumes P: "P \<subseteq> V" and sub: "U \<subseteq> P" "W \<subseteq> P"
    and s: "s \<in> U \<inter> W" and run: "budget_trial P U W s = Band_Cut out A K Z"
  defines "Q \<equiv> if out then U else W"
  shows "\<exists>h r p. B.local_light_cut P out Q s = Some (h,r,out,p) \<and>
    rises E c Q h \<and> B.lt \<le> Suc p \<and>
    low_pad Q h r out p = (if out then K else Q-A) \<and>
    high_pad Q h r out p = (if out then Q-A else K) \<and>
    (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band B.lw h r Q"
proof -
  have Q: "Q \<subseteq> P" "s \<in> Q" unfolding Q_def using sub s by auto
  have side: "full_side P out Q s = Side_Light A K Z"
    unfolding Q_def by (rule band_measured(3)[OF P sub s run])
  have cut: "B.side_trial (G.vol P) (points out Q s) = Some (A,K,Z)"
    by (rule side_facts(5)[OF P Q side])
  show ?thesis by (rule B.local_light_cut_post[OF subset_trans[OF Q(1) P] Q(2) cut])
qed


definition local_split_plan where
  "local_split_plan P =
     (case collect_layout G.vol P (budget_trial P) (B.local_light_cut P)
        (B.local_heavy_plan P) d (sorted_list_of_set P) P P of
        None \<Rightarrow> Deep_Leaf d
      | Some (cv,plan) \<Rightarrow> plan)"

abbreviation "local_collection P \<equiv>
  band_collect G.vol P (budget_trial P) (sorted_list_of_set P) P P"

lemma budget_collect_cases:
  assumes P: "P \<subseteq> V"
  obtains (center) s where "local_collection P = Some (Band_Center s)" "s \<in> P"
    | (side) out xs R where "local_collection P = Some (Band_Side out xs R)"
proof -
  interpret C: local_division V "(!) mass" L P E c d B.lt
    "\<lambda>U W s. local_of (budget_trial P U W s)" "divider.large_balls P"
    by (rule B.band_collector[OF P budget_trial_ok[OF P]])
  have incl: "P \<inter> P \<subseteq> set (sorted_list_of_set P)" using G.finite_sub[OF P] by simp
  obtain cv where cv: "C.collect (sorted_list_of_set P) P P = Some cv" "C.cover_post P P cv"
    using C.collect_correct[OF subset_refl subset_refl incl] by blast
  let ?run = "band_collect G.vol P (budget_trial P) (sorted_list_of_set P) P P"
  have projection: "map_option project_cover ?run = Some cv"
    using band_collect_project[of G.vol P "budget_trial P" "sorted_list_of_set P" P P] cv(1)
    by (simp add: C.collect_def)
  obtain cover where cover: "?run = Some cover" "project_cover cover = cv" using projection by auto
  show thesis
  proof (cases cover)
    case (Band_Center s)
    have "cv = Heavy_Center s" using cover(2) unfolding Band_Center by simp
    then have "s \<in> P" using cv(2) by simp
    then show thesis by (rule center[OF cover(1)[unfolded Band_Center]])
  next
    case (Band_Side out xs R)
    show thesis by (rule side[OF cover(1)[unfolded Band_Side]])
  qed
qed

lemma local_split_plan_post:
  assumes P: "P \<subseteq> V"
  shows "deep_plan_ok E c (min B.lt B.ht) P (local_split_plan P) \<and>
    deep_children P (local_split_plan P) = node_kids (budget_shape P) \<and>
    pieces (band_width (budget_shape P)) (deep_exact P (local_split_plan P)) = map snd (node_outer (budget_shape P))"
proof (cases rule: budget_collect_cases[OF P, case_names center side])
  case (center s)
  have s: "s \<in> P" by (rule center(2))
  have node: "budget_shape P = B.band_heavy_node P s" by (simp add: B.band_shape_def center(1))
  have "deep_plan_ok E c (min B.lt B.ht) P (B.local_heavy_plan P s)"
    by (rule deep_plan_ok_weaken[OF B.heavy_plan_post(1)[OF P s]]) simp
  moreover have "deep_children P (B.local_heavy_plan P s) = node_kids (budget_shape P)"
    unfolding node by (rule B.heavy_plan_post(2)[OF P s])
  moreover have "pieces (band_width (budget_shape P)) (deep_exact P (B.local_heavy_plan P s)) =
    map snd (node_outer (budget_shape P))" unfolding node by (rule B.heavy_plan_post(3)[OF P s])
  ultimately show ?thesis
    unfolding local_split_plan_def collect_layout_heavy[OF center(1)]
    by simp
next
  case (side side xs R)
  note run = side
  have cuts:
    "\<exists>h r p. B.local_light_cut P out Q s = Some (h,r,out,p) \<and> rises E c Q h \<and> min B.lt B.ht \<le> Suc p \<and>
     low_pad Q h r out p = (if out then K else Q-A) \<and>
     high_pad Q h r out p = (if out then Q-A else K) \<and>
     (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band B.lw h r Q"
    if pre: "U \<subseteq> P" "W \<subseteq> P" "s \<in> U \<inter> W" "budget_trial P U W s = Band_Cut out A K Z"
      and Q: "Q = (if out then U else W)" for U W s out A K Z Q
  proof -
    obtain h r p where cut:
      "B.local_light_cut P out Q s = Some (h,r,out,p)"
      "rises E c Q h" "B.lt \<le> Suc p"
      "low_pad Q h r out p = (if out then K else Q-A)"
      "high_pad Q h r out p = (if out then Q-A else K)"
      "if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}"
      "Z = band B.lw h r Q"
      using budget_light_cut_post[OF P pre] unfolding Q by blast
    show ?thesis using cut by (intro exI[of _ h] exI[of _ r] exI[of _ p]) simp
  qed
  have plans:
    "\<exists>plan. collect_layout G.vol P (budget_trial P) (B.local_light_cut P)
        (B.local_heavy_plan P) d (sorted_list_of_set P) P P =
        Some (Band_Side side xs R,plan) \<and>
      deep_plan_ok E c (min B.lt B.ht) P plan \<and>
      deep_children P plan = map (\<lambda>K. (K,d)) (side_kids side xs R) \<and>
      pieces B.lw (deep_exact P plan) = side_pieces side xs R"
  proof -
    have "\<exists>plan. collect_layout G.vol P (budget_trial P) (B.local_light_cut P)
        (B.local_heavy_plan P) d (sorted_list_of_set P) P P =
        Some (Band_Side side xs R,plan) \<and>
      deep_plan_ok E c (min B.lt B.ht) (if side then P else P) plan \<and>
      deep_children (if side then P else P) plan = map (\<lambda>K. (K,d)) (side_kids side xs R) \<and>
      pieces B.lw (deep_exact (if side then P else P) plan) = side_pieces side xs R"
      by (rule band_collect_plan[OF run subset_refl subset_refl])
         (simp only: Let_def, rule cuts[OF _ _ _ _ refl]; assumption)
    then show ?thesis by simp
  qed
  have node: "node_kids (budget_shape P) = map (\<lambda>K. (K,d)) (side_kids side xs R)"
    "band_width (budget_shape P) = B.lw" "map snd (node_outer (budget_shape P)) = side_pieces side xs R"
    by (simp_all add: B.band_shape_def run side_outs_pieces)
  show ?thesis unfolding node local_split_plan_def using plans
    by (elim exE conjE, simp)
qed

lemma residual_local_pieces:
  assumes P: "P \<subseteq> V" and h: "B.bH \<le> B.bN"
  shows "pieces (min B.lw B.hw) (deep_exact P (local_split_plan P)) =
    (case B.band_center budget_trial P of
       None \<Rightarrow> map snd (node_outer (budget_shape P))
     | Some s \<Rightarrow> B.heavy_pieces_at P (points True P s) (points False P s) (min B.lw B.hw))"
proof (cases rule: budget_collect_cases[OF P, case_names center side])
  case (center s)
  show ?thesis
    unfolding local_split_plan_def collect_layout_heavy[OF center(1)]
    by (simp add: B.band_center_def center(1) B.heavy_plan_post(5)[OF P center(2) min.cobounded2])
next
  case (side out xs R)
  have le: "B.lw \<le> B.hw" unfolding B.lw_def B.hw_def
    by (rule div_le_mono2) (use h B.params_pos(4) in simp_all)
  have width: "band_width (budget_shape P) = B.lw" by (simp add: B.band_shape_def side)
  show ?thesis using local_split_plan_post[OF P]
    by (simp add: min_absorb1[OF le] B.band_center_def side width)
qed

theorem budget_split_plan_exists:
  assumes P: "P \<subseteq> V"
  shows "\<exists>plan. deep_plan_ok E c (min B.lt B.ht) P plan \<and>
    deep_children P plan = node_kids (budget_shape P) \<and>
    pieces (band_width (budget_shape P)) (deep_exact P plan) = map snd (node_outer (budget_shape P))"
  by (rule exI[of _ "local_split_plan P"], rule local_split_plan_post[OF P])

end

end
