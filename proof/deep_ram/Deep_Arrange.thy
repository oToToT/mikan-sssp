section \<open>Recovering both sides of the wide merge from a pass\<close>
theory Deep_Arrange
  imports Deep_Pass Deep_Number "Mikan_Deep.Deep_Combined_Accounting"
begin

text \<open>Outward cuts append to the left of the remaining interval,
  inward cuts to the right. Within each direction we can store the
  cuts in encounter order. The right side is read backwards. A skipped
  center occupies no slot, whereas an empty peel still occupies one.\<close>

type_synonym directed_record = "bool \<times> wide_record"

fun wide_group :: "bool \<Rightarrow> directed_record list \<Rightarrow> rtrial list" where
  "wide_group sd [] = []"
| "wide_group sd ((out,ps,RLight i j lo hi)#xs) =
    (if out = sd then RTCut out ps i j lo hi # wide_group sd xs else wide_group sd xs)"
| "wide_group sd ((out,ps,RMore)#xs) = wide_group sd xs"
| "wide_group sd ((out,ps,RHeavy)#xs) = wide_group sd xs"

abbreviation "group_pads zs \<equiv> map (\<lambda>z. fst (snd (rcut z))) zs"
abbreviation "wide_pairs zs \<equiv> concat (map (\<lambda>z. [fst (rcut z), snd (snd (rcut z))]) zs)"
abbreviation "wide_taken zs \<equiv> \<Union>(set (map (\<lambda>z. fst (rcut z)) zs))"

definition wide_order where
  "wide_order w A tree d R ls rs \<longleftrightarrow>
    R = A - (wide_taken ls \<union> wide_taken rs) \<and>
    deep_children A tree = map (\<lambda>K. (K,d)) (group_pads ls @ R # rev (group_pads rs)) \<and>
    pieces w (deep_exact A tree) = wide_pairs ls @ R # rev (wide_pairs rs)"

lemma wide_order_left:
  assumes rec: "wide_order w (high_pad A h r True p) tr d R ls rs"
    and cut: "rcut z = (A - high_pad A h r True p,low_pad A h r True p,band w h r A)"
  shows "wide_order w A (Deep_Cut h r True p (Deep_Leaf d) tr) d R (z#ls) rs"
proof -
  have eq: "high_pad A h r True p = {v\<in>A. r < h v}"
    "A - high_pad A h r True p = {v\<in>A. h v \<le> r}"
    "{v\<in>A. h v \<le> r} \<union> {v\<in>A. r < h v} = A" by (auto simp: high_pad_def)
  show ?thesis using rec by (simp add: wide_order_def cut eq; auto)
qed

lemma wide_order_right:
  assumes rec: "wide_order w (low_pad A h r False p) tr d R ls rs"
    and cut: "rcut z = (A - low_pad A h r False p,high_pad A h r False p,band w h r A)"
  shows "wide_order w A (Deep_Cut h r False p tr (Deep_Leaf d)) d R ls (z#rs)"
proof -
  have eq: "low_pad A h r False p = {v\<in>A. h v \<le> r}"
    "A - low_pad A h r False p = {v\<in>A. r < h v}"
    "{v\<in>A. h v \<le> r} \<union> {v\<in>A. r < h v} = A" by (auto simp: low_pad_def)
  show ?thesis using rec by (simp add: wide_order_def cut eq; auto)
qed

lemma wide_group_order:
  assumes dir: "\<And>z U h r out p. valid z \<Longrightarrow> pick z U = Some (h,r,out,p) \<Longrightarrow> out = direction z"
    and bits: "map fst rows = map direction cs"
    and trace: "map (\<lambda>(out,ps,x). rabs ps x) rows = wide_trace pick w cs A"
    and live: "\<forall>z \<in> set cs. valid z"
  shows "wide_order w A (carve_deep pick cs A d) d
     (wide_remainder (\<lambda>z U. after_wide_cut U (pick z U)) cs A)
     (wide_group True rows) (wide_group False rows)"
using bits trace live
proof (induction cs arbitrary: rows A)
  case Nil
  then show ?case by (simp add: wide_order_def)
next
  case (Cons z cs)
  obtain out ps x ys where rows: "rows = (out,ps,x)#ys"
    using Cons.prems(1) by (cases rows) auto
  have b: "out = direction z" "map fst ys = map direction cs"
    and c: "rabs ps x = wide_side A w (pick z A)"
      "map (\<lambda>(out,ps,x). rabs ps x) ys = wide_trace pick w cs (after_wide_cut A (pick z A))"
    using Cons.prems by (simp_all add: rows)
  have z: "valid z" and zs: "\<forall>q \<in> set cs. valid q" using Cons.prems(3) by auto
  note rec = Cons.IH[OF b(2) c(2) zs]
  show ?case
  proof (cases "pick z A")
    case None
    then have "x = RMore" using c(1) by (cases x) (simp_all add: rabs_def)
    then show ?thesis using rec by (simp add: rows None)
  next
    case (Some cut)
    obtain h r sd p where e: "cut = (h,r,sd,p)" by (cases cut)
    have sel: "pick z A = Some (h,r,out,p)" using Some dir[OF z Some[unfolded e]] b(1) e by simp
    obtain i j lo hi where x: "x = RLight i j lo hi"
      using c(1) by (cases x) (auto simp: rabs_def sel)
    let ?z = "RTCut out ps i j lo hi"
    show ?thesis
    proof (cases out)
      case True
      have cut: "rcut ?z = (A - high_pad A h r True p,low_pad A h r True p,band w h r A)"
        using c(1) by (simp add: sel True x rabs_def rslice_def)
      show ?thesis using wide_order_left[OF rec[simplified sel True after_wide_cut.simps if_True] cut]
        by (simp add: rows sel x True)
    next
      case False
      have cut: "rcut ?z = (A - low_pad A h r False p,high_pad A h r False p,band w h r A)"
        using c(1) by (simp add: sel False x rabs_def rslice_def)
      show ?thesis using wide_order_right[OF rec[simplified sel False after_wide_cut.simps if_False] cut]
        by (simp add: rows sel x False)
    qed
  qed
qed

lemma wide_group_length:
  "length (wide_group True rows) + length (wide_group False rows) \<le> length rows"
proof (induction rows)
  case Nil then show ?case by simp
next
  case (Cons z rows)
  obtain out ps x where "z = (out,ps,x)" by (cases z)
  then show ?case using Cons.IH by (cases x; cases out; simp)
qed

definition wide_points where
  "wide_points P ps \<longleftrightarrow> distinct (map snd ps) \<and> set (map snd ps) \<subseteq> P"

lemma wide_group_good:
  assumes "\<forall>y \<in> set rows. wide_points P (fst (snd y))"
  shows "\<forall>z \<in> set (wide_group sd rows). rgood P z"
  using assms by (induction sd rows rule: wide_group.induct) (auto simp: wide_points_def rgood_def)

lemma wide_group_size:
  assumes P: "finite P" and good: "\<forall>z \<in> set zs. rgood P z"
  shows "sum_list (map rsize zs) \<le> length zs * card P"
  using good
proof (induction zs)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  obtain out ps i j lo hi where z: "z = RTCut out ps i j lo hi"
    and points: "distinct (map snd ps)" "set (map snd ps) \<subseteq> P"
    using Cons.prems by (cases z) (auto simp: rgood_def)
  have "rsize z \<le> card P" using card_mono[OF P points(2)] by (simp only: z rsize.simps distinct_card[OF points(1)] length_map)
  then show ?case using Cons.IH Cons.prems by (simp add: add.commute; arith)
qed

context candidate_attempt
begin

lemma pass_points:
  assumes saved: "list_all2 saved_ok cs xs"
  shows "\<forall>y \<in> set (snd (tval (saved_pass xs av))). wide_points P (fst y)"
  using saved
proof (induction cs arbitrary: xs av)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  obtain x ys where xs: "xs = x#ys" and x: "saved_ok z x" and ys: "list_all2 saved_ok cs ys"
    using Cons.prems by (cases xs) auto
  obtain ps s out where ps: "records_ok out P s ps" and pair: "snd x = rebased (6*D) ps"
    using x by (auto simp: saved_ok_def split: prod.splits)
  interpret R: rreader mass "snd x" btab L "G.vol P" B.bG wide_count D wide_den wide_peel
    by (rule saved_reader)
  let ?y = "tval (saved_step (snd x) av)"
  have fst: "fst (snd ?y) = live_records (fst av) (snd x)"
    by (simp only: rwide_step_def tick_simps R.rwide_visit_value fst_conv snd_conv)
  have filt: "map snd (live_records a pts) = filter ((!) a) (map snd pts)" for a pts
    by (induction pts) (simp_all add: live_records_def)
  have head: "wide_points P (fst (snd ?y))"
    unfolding wide_points_def fst filt using ps by (auto simp: pair records_ok_def)
  show ?case unfolding xs rwide_pass.simps tick_simps
    using head Cons.IH[OF ys, of "fst ?y"] by simp
qed

lemma pass_directions:
  assumes saved: "list_all2 saved_ok cs xs"
  shows "map fst xs = map (\<lambda>z. snd (snd z)) cs"
  using saved by (induction rule: list_all2_induct) (auto simp: saved_ok_def split: prod.splits)

interpretation AW: deep_wide_stage E c P mass D L B.bG e "\<lambda>out u. ending_points out P u"
  by (rule deep_wide_stage.intro)
     (use G.finite_sub[OF P(1)] G.vol_pos[OF P(1,2)] B.params_pos
        Full.region_points(1)[OF P(1)] in \<open>auto simp: G.vol_def\<close>)

lemma selected_direction:
  assumes s: "fst (snd z) \<in> P" and sel: "select_saved z A = Some (h,radius,out,p)"
  shows "out = snd (snd z)"
proof -
  obtain Z u dir where z: "z = (Z,u,dir)" by (cases z)
  have u: "u \<in> P" using s unfolding z by simp
  interpret S: settled_balls E c P u dir "4*D" mass "ending_points dir P u"
    by (rule Full.region_points(1)[OF P(1) u])
  show ?thesis using sel by (auto simp: z AW.stored_wide_cut_def S.selected_wide_cut_def Let_def split: if_splits)
qed

abbreviation "wide_tree cs \<equiv> carve_deep select_saved cs P d"

theorem pass_order:
  assumes good: "attempt_centers_ok cs" and saved: "list_all2 saved_ok cs xs"
    and a: "length a = N" "marked a = P"
    and bits: "map fst rows = map fst xs"
    and data: "map snd rows = snd (tval (saved_pass xs (a,G.vol P)))"
  shows "wide_order wide_peel P (wide_tree cs) d (attempt_region cs)
     (wide_group True rows) (wide_group False rows)"
    "\<forall>z \<in> set (wide_group sd rows). rgood P z"
proof -
  have dirs: "map fst rows = map (\<lambda>z. snd (snd z)) cs" by (rule trans[OF bits pass_directions[OF saved]])
  have live: "\<forall>z \<in> set cs. fst (snd z) \<in> P"
    using good by (auto simp: attempt_centers_ok_def AW.wide_centers_ok_def split: prod.splits)
  have trace: "map (\<lambda>(out,ps,x). rabs ps x) rows = wide_trace select_saved wide_peel cs P"
    using saved_pass_result(2)[OF saved a, folded data]
    by (simp only: map_map comp_def case_prod_unfold)
  show "wide_order wide_peel P (wide_tree cs) d (attempt_region cs)
      (wide_group True rows) (wide_group False rows)"
    by (rule wide_group_order[OF _ dirs trace live], rule selected_direction, assumption+)
  show "\<forall>z \<in> set (wide_group sd rows). rgood P z"
    by (rule wide_group_good) (use pass_points[OF saved, where av="(a,G.vol P)", folded data] in auto)
qed

text \<open>The boundary between the two groups identifies the unique
  child that takes the residual answer. No comparison of vertex sets
  is needed when dispatching the recursive requests.\<close>

lemma unique_wide_rest:
  assumes good: "attempt_centers_ok cs"
    and order: "wide_order wide_peel P (wide_tree cs) d (attempt_region cs) ls rs"
  shows "attempt_region cs \<notin> set (group_pads ls @ group_pads rs)"
proof -
  let ?A = "attempt_region cs"
  let ?f = "\<lambda>K. if K = ?A then 1::nat else 0"
  let ?pads = "wide_pads select_saved cs P"
  have cap: "sum ((!) mass) P \<le> 2^L" using G.vol_le[OF P(1)] unfolding G.vol_def .
  have centers: "AW.wide_centers_ok cs" using good by (simp add: attempt_centers_ok_def)
  have d: "1 \<le> d" using diam by simp
  have other: "K \<noteq> ?A" if "K \<in> set ?pads" for K
    using AW.stored_wide_payments[OF centers cap subset_refl d] that by blast
  have zero: "sum_list (map ?f ?pads) = 0" using other by (simp add: sum_list_eq_0_iff)
  have kids: "deep_children P (wide_tree cs) = map (\<lambda>K. (K,d)) (group_pads ls @ ?A # rev (group_pads rs))"
    using order unfolding wide_order_def by blast
  have sum: "sum_list (map ?f (group_pads ls)) + sum_list (map ?f (rev (group_pads rs))) = 0"
    using wide_pad_sum[where select=select_saved and cs=cs and A=P and d=d and f="?f", unfolded kids zero]
    by (simp only: map_map o_def prod.case map_append sum_list_append list.map sum_list.Cons if_True; simp)
  have omit: "sum_list (map ?f ks) = 0 \<Longrightarrow> ?A \<notin> set ks" for ks
  proof -
    assume zero: "sum_list (map ?f ks) = 0"
    have all: "\<forall>n\<in>set (map ?f ks). n = 0" using zero by (simp only: sum_list_eq_0_iff)
    show "?A \<notin> set ks"
    proof
      assume mem: "?A \<in> set ks"
      have "?f ?A \<in> set (map ?f ks)" unfolding set_map by (rule imageI[OF mem])
      then have "?f ?A = 0" by (rule bspec[OF all])
      then show False by simp
    qed
  qed
  have "?A \<notin> set (group_pads ls @ rev (group_pads rs))"
    by (rule omit) (simp only: map_append sum_list_append sum)
  then show ?thesis by (simp only: set_append set_rev simp_thms)
qed

definition arranged_node where
  "arranged_node ls rs R =
    Band_Node P (map (\<lambda>K. (K,d)) (group_pads ls @ R # rev (group_pads rs)))
      (Suc (D div wide_den)) (128*wide_den)
      (number_cores 0 (wide_pairs ls @ R # rev (wide_pairs rs))) wide_peel (512*wide_count)"

theorem wide_node_arranged:
  assumes order: "wide_order wide_peel P (wide_tree cs) d (attempt_region cs) ls rs"
  shows "arranged_node ls rs (attempt_region cs) = AW.wide_node cs d"
  using order unfolding wide_order_def arranged_node_def AW.wide_node_def Let_def deep_band_node_def
  by (simp only: number_cores_exact[symmetric]; elim conjE; simp only:)

lemma wide_requests_arranged:
  assumes good: "attempt_centers_ok cs"
    and order: "wide_order wide_peel P (wide_tree cs) d (attempt_region cs) ls rs"
  shows "filter (\<lambda>x. fst x \<noteq> attempt_region cs) (node_kids (AW.wide_node cs d)) =
     map (\<lambda>K. (K,d)) (group_pads ls @ rev (group_pads rs))"
proof -
  let ?R = "attempt_region cs"
  have keep: "filter (\<lambda>x. fst x \<noteq> ?R) (map (\<lambda>K. (K,d)) zs) = map (\<lambda>K. (K,d)) zs"
    if "?R \<notin> set zs" for zs
    by (rule filter_True) (use that in auto)
  have left: "?R \<notin> set (group_pads ls)" and right: "?R \<notin> set (rev (group_pads rs))"
    using unique_wide_rest[OF good order] by (simp_all only: set_append set_rev Un_iff de_Morgan_disj simp_thms)
  show ?thesis unfolding wide_node_arranged[OF order, symmetric] arranged_node_def
    by (simp only: band_node.sel map_append list.map filter_append filter.simps keep[OF left]
         keep[OF right] fst_conv simp_thms if_False)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.pass_order
      candidate_attempt.unique_wide_rest candidate_attempt.wide_node_arranged candidate_attempt.wide_requests_arranged
      wide_group_length wide_group_size})
  then () else error "Unexpected oracle in the layout of the wide cuts"
\<close>

end
