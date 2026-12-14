section \<open>Cut heights in the computed residual split\<close>
theory Deep_Local_Cuts
  imports Deep_Layout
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

lemma deep_division_grid:
  fixes d :: nat
  shows "d div 64 \<le> d div 32" "16*(d div 32) \<le> d"
proof -
  show "d div 64 \<le> d div 32" by (rule div_le_mono2) simp_all
  have "16*(d div 32) \<le> 32*(d div 32)" by (rule mult_le_mono1) simp
  also have "\<dots> \<le> d" using div_times_less_eq_dividend[of d 32] by (simp add: mult.commute)
  finally show "16*(d div 32) \<le> d" .
qed

primrec flat_division where
  "flat_division local_cut volume depth_bits M d 0 = (\<lambda>Q. Deep_Leaf d)"
| "flat_division local_cut volume depth_bits M d (Suc k) = (\<lambda>Q.
    if 2^depth_bits*volume Q \<le> M then Deep_Leaf d
    else graft_deep (\<lambda>K e. if e < d then Deep_Leaf e else flat_division local_cut volume depth_bits M d k K)
      Q (local_cut Q))"

context band_csr
begin

fun frontier_child where
  "frontier_child diam (K,q) = (K, if q = None then diam else diam div 2)"

end

context residual_division
begin

lemma charge_expanded_work:
  assumes A: "A \<subseteq> X" and charge: "\<And>B. B \<subseteq> X \<Longrightarrow> charge B \<le> factor*vol B"
  shows "expanded_work charge (divide_residual k A s) \<le> factor*expanded_work vol (divide_residual k A s)"
  using A
proof (induction k arbitrary: A s)
  case 0
  show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "s \<noteq> None \<or> 2^tau*vol A \<le> vol X")
    case True
    then show ?thesis by simp
  next
    case False
    have big: "vol X < 2^tau*vol A" using False by simp
    let ?child = "\<lambda>p. divide_residual k (fst p) (snd p)"
    have subX: "fst p \<subseteq> X" if "p \<in> set (divide A)" for p
    proof -
      have "fst p \<subseteq> A" by (rule sub[OF Suc.prems big, of "fst p" "snd p"]) (use that in simp)
      then show ?thesis using Suc.prems by blast
    qed
    have kids: "(\<Sum>p\<leftarrow>divide A. expanded_work charge (?child p)) \<le>
        (\<Sum>p\<leftarrow>divide A. factor*expanded_work vol (?child p))"
      by (rule sum_list_mono) (use Suc.IH[OF subX] in auto)
    have "charge A + (\<Sum>p\<leftarrow>divide A. expanded_work charge (?child p)) \<le>
      factor*vol A + (\<Sum>p\<leftarrow>divide A. factor*expanded_work vol (?child p))"
      by (rule add_mono[OF charge[OF Suc.prems] kids])
    then show ?thesis using False by (simp add: comp_def case_prod_unfold sum_list_const_mult distrib_left)
  qed
qed

end

end
