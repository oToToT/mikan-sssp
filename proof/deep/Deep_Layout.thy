section \<open>Flattening the division and the wide cuts\<close>
theory Deep_Layout
  imports Deep_Wide "Mikan_Band.Band_Merge_Work"
begin

text \<open>
  The two trees traverse the same cuts. The padded tree descends into the
  actual search regions, with the width of each cut. The exact tree sees
  only the vertices assigned to that branch by all its ancestors. Its bands
  all use the same width, even when the underlying shells differ.
\<close>

datatype 'v deep_plan =
    Deep_Leaf nat
  | Deep_Cut "'v \<Rightarrow> int" int bool nat "'v deep_plan" "'v deep_plan"

definition low_pad where
  "low_pad Q h r out p = {v\<in>Q. h v \<le> r + (if out then int p else 0)}"

definition high_pad where
  "high_pad Q h r out p = {v\<in>Q. r - (if out then 0 else int p) < h v}"

fun deep_children where
  "deep_children Q (Deep_Leaf d) = [(Q,d)]"
| "deep_children Q (Deep_Cut h r out p lo hi) =
     deep_children (low_pad Q h r out p) lo @ deep_children (high_pad Q h r out p) hi"

fun deep_exact where
  "deep_exact A (Deep_Leaf d) = Leaf A"
| "deep_exact A (Deep_Cut h r out p lo hi) =
     Cut h r (deep_exact {v\<in>A. h v \<le> r} lo) (deep_exact {v\<in>A. r < h v} hi)"

fun deep_plan_ok where
  "deep_plan_ok E c t Q (Deep_Leaf d) \<longleftrightarrow> True"
| "deep_plan_ok E c t Q (Deep_Cut h r out p lo hi) \<longleftrightarrow>
     rises E c Q h \<and> t \<le> Suc p \<and>
     deep_plan_ok E c t (low_pad Q h r out p) lo \<and>
     deep_plan_ok E c t (high_pad Q h r out p) hi"

text \<open>
  At a frontier leaf the next split uses its padded domain.
  The exact vertices of that leaf are determined after the graft.
\<close>

fun graft_deep where
  "graft_deep refine Q (Deep_Leaf d) = refine Q d"
| "graft_deep refine Q (Deep_Cut h r out p lo hi) =
     Deep_Cut h r out p (graft_deep refine (low_pad Q h r out p) lo)
                        (graft_deep refine (high_pad Q h r out p) hi)"

lemma graft_deep_children:
  "deep_children Q (graft_deep refine Q plan) =
    concat (map (\<lambda>(K,e). deep_children K (refine K e)) (deep_children Q plan))"
  by (induction plan arbitrary: Q) simp_all

lemma graft_deep_ok:
  assumes ok: "deep_plan_ok E c t Q plan"
    and refine: "\<And>K e. (K,e) \<in> set (deep_children Q plan) \<Longrightarrow> deep_plan_ok E c t K (refine K e)"
  shows "deep_plan_ok E c t Q (graft_deep refine Q plan)"
  using assms
proof (induction plan arbitrary: Q)
  case (Deep_Leaf d)
  then show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  let ?A = "low_pad Q h r out p" and ?B = "high_pad Q h r out p"
  have low: "deep_plan_ok E c t ?A (graft_deep refine ?A lo)"
    by (rule Deep_Cut.IH(1)) (use Deep_Cut.prems in auto)
  have high: "deep_plan_ok E c t ?B (graft_deep refine ?B hi)"
    by (rule Deep_Cut.IH(2)) (use Deep_Cut.prems in auto)
  show ?case using Deep_Cut.prems(1) low high by simp
qed

subsection \<open>A chain of wide cuts\<close>

type_synonym 'v wide_cut = "('v \<Rightarrow> int) \<times> int \<times> bool \<times> nat"

fun after_wide_cut where
  "after_wide_cut A None = A"
| "after_wide_cut A (Some (h,r,out,p)) =
    (if out then high_pad A h r True p else low_pad A h r False p)"

lemma after_wide_sub: "after_wide_cut A cut \<subseteq> A"
  by (cases cut) (auto simp: low_pad_def high_pad_def split: if_splits prod.splits)

lemma carved_remainder_sub:
  "wide_remainder (\<lambda>z R. after_wide_cut R (select z R)) cs A \<subseteq> A"
proof (induction cs arbitrary: A)
  case Nil
  show ?case by simp
next
  case (Cons z cs)
  show ?case unfolding wide_remainder.simps
    by (rule subset_trans[OF Cons.IH after_wide_sub])
qed

fun carve_deep :: "('a \<Rightarrow> 'v set \<Rightarrow> 'v wide_cut option) \<Rightarrow> 'a list \<Rightarrow> 'v set \<Rightarrow> nat \<Rightarrow> 'v deep_plan" where
  "carve_deep select [] Q d = Deep_Leaf d"
| "carve_deep select (s#ss) Q d =
     (case select s Q of None \<Rightarrow> carve_deep select ss Q d
      | Some (h,r,out,p) \<Rightarrow>
        if out then Deep_Cut h r True p (Deep_Leaf d) (carve_deep select ss (high_pad Q h r True p) d)
        else Deep_Cut h r False p (carve_deep select ss (low_pad Q h r False p) d) (Deep_Leaf d))"

theorem carve_deep_ok:
  assumes domain: "A \<subseteq> Q"
    and selected: "\<And>s R h r out p. s \<in> set centers \<Longrightarrow> R \<subseteq> Q \<Longrightarrow>
      select s R = Some (h,r,out,p) \<Longrightarrow> rises E c R h \<and> t \<le> Suc p"
  shows "deep_plan_ok E c t A (carve_deep select centers A d)"
  using domain selected
proof (induction centers arbitrary: A)
  case Nil
  show ?case by simp
next
  case (Cons s ss)
  have tail: "rises E c R h \<and> t \<le> Suc p"
    if "u \<in> set ss" "R \<subseteq> Q" "select u R = Some (h,r,out,p)" for u R h r out p
  proof -
    have "u \<in> set (s#ss)" using that(1) by simp
    then show ?thesis by (rule Cons.prems(2)[OF _ that(2,3)])
  qed
  show ?case
  proof (cases "select s A")
    case None
    have rec: "deep_plan_ok E c t A (carve_deep select ss A d)"
      by (rule Cons.IH[OF Cons.prems(1) tail])
    show ?thesis using rec None by simp
  next
    case (Some z)
    obtain h r out p where z: "z = (h,r,out,p)" by (cases z) auto
    have h: "rises E c A h" and t: "t \<le> Suc p"
      using Cons.prems(2)[OF _ Cons.prems(1) Some[unfolded z]] by simp_all
    have low: "low_pad A h r False p \<subseteq> Q" and high: "high_pad A h r True p \<subseteq> Q"
      using Cons.prems(1) unfolding low_pad_def high_pad_def by auto
    have lo: "deep_plan_ok E c t (low_pad A h r False p) (carve_deep select ss (low_pad A h r False p) d)"
      by (rule Cons.IH[OF low tail])
    have hi: "deep_plan_ok E c t (high_pad A h r True p) (carve_deep select ss (high_pad A h r True p) d)"
      by (rule Cons.IH[OF high tail])
    show ?thesis using lo hi h t Some z by (cases out) simp_all
  qed
qed

context settled_balls
begin

definition selected_wide_cut where
  "selected_wide_cut L G e gap A =
    (if 2^(2^e) * vol (A \<inter> ball (6*gap)) \<le> vol U then None
     else (let S = 4*G*wide_blocks L G e; rad = wide_radius gap S;
              j = the (choose_wide L (vol U) G (\<lambda>i. vol (A \<inter> ball (rad i))) e)
           in Some (height, level (rad j), outward, rad (Suc j) - rad j)))"

lemma selected_wide_cut_lawful:
  assumes A: "A \<subseteq> U" and cut: "selected_wide_cut L G e gap A = Some (h,r,out,p)"
  shows "rises E c A h \<and> Suc (gap div (4*G*wide_blocks L G e)) \<le> Suc p"
proof -
  let ?S = "4*G*wide_blocks L G e" and ?rad = "wide_radius gap (4*G*wide_blocks L G e)"
  let ?j = "the (choose_wide L (vol U) G (\<lambda>i. vol (A \<inter> ball (?rad i))) e)"
  have h: "h = height" and p: "p = ?rad (Suc ?j) - ?rad ?j"
    using cut unfolding selected_wide_cut_def Let_def by (auto split: if_splits)
  have "?rad ?j + gap div ?S \<le> ?rad (Suc ?j)" using wide_radius_step[of gap ?S ?j 1] by simp
  then show ?thesis using rises_mono[OF height_rises A] unfolding h p by simp
qed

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


lemma selected_wide_cut_remainder:
  fixes e :: nat

  assumes gap: "D = 4*gap" and A: "A \<subseteq> U" and pos: "0 < vol U" "0 < L" "0 < G"
    and cap: "4*vol (ball (7*gap)) \<le> vol U"
  defines "rest \<equiv> after_wide_cut A (selected_wide_cut L G e gap A)"
  shows "rest \<subseteq> A" "2^(2^e)*vol (rest \<inter> ball (6*gap)) \<le> vol U"
proof -
  let ?S = "4*G*wide_blocks L G e" and ?rad = "wide_radius gap (4*G*wide_blocks L G e)"
  let ?sz = "\<lambda>i. vol (A \<inter> ball (?rad i))"
  let ?j = "the (choose_wide L (vol U) G ?sz e)"
  show "rest \<subseteq> A" unfolding rest_def by (rule after_wide_sub)
  show "2^(2^e)*vol (rest \<inter> ball (6*gap)) \<le> vol U"
  proof (cases "2^(2^e)*vol (A \<inter> ball (6*gap)) \<le> vol U")
    case True then show ?thesis by (simp add: rest_def selected_wide_cut_def)
  next
    case False
    have starts: "vol U < 2^(2^e)*vol (A \<inter> ball (6*gap))" using False by simp
    note geom = wide_cut_geometry[OF gap A pos starts cap]
    have extent: "7*gap \<le> 2*D" using gap by simp
    have radii: "?rad ?j \<le> ?rad (Suc ?j)" "?rad (Suc ?j) \<le> 2*D"
      by (rule geom(9), rule order_trans[OF geom(10) extent])
    have eq: "rest = A - (A \<inter> ball (?rad ?j))"
      unfolding rest_def selected_wide_cut_def Let_def using False wide_ball_children[OF A radii]
      by (cases outward) simp_all
    have "rest \<inter> ball (6*gap) = {}" using geom(4) unfolding eq by blast
    then show ?thesis by simp
  qed
qed

end

lemma padded_split_weaken:
  assumes "padded_split E c w Q A B" "t \<le> w"
  shows "padded_split E c t Q A B"
  using assms unfolding padded_split_def by (meson order_trans)

lemma deep_plan_padded:
  "deep_plan_ok E c t Q plan \<Longrightarrow> padded_refinement E c t Q (map fst (deep_children Q plan))"
proof (induction plan arbitrary: Q)
  case (Deep_Leaf d)
  show ?case by (simp add: padded_refinement.leaf)
next
  case (Deep_Cut h r out p lo hi)
  let ?A = "low_pad Q h r out p" and ?B = "high_pad Q h r out p"
  have h: "rises E c Q h" and w: "t \<le> Suc p" using Deep_Cut.prems by simp_all
  have "padded_split E c (Suc p) Q ?A ?B"
  proof (cases out)
    case True
    have "padded_split E c (Suc (nat ((r + int p) - r))) Q
      {v\<in>Q. h v \<le> r + int p} {v\<in>Q. r < h v}"
      by (rule integral_padded_split[OF h]) simp
    then show ?thesis using True by (simp add: low_pad_def high_pad_def)
  next
    case False
    have "padded_split E c (Suc (nat (r - (r - int p)))) Q
      {v\<in>Q. h v \<le> r} {v\<in>Q. r - int p < h v}"
      by (rule integral_padded_split[OF h]) simp
    then show ?thesis using False by (simp add: low_pad_def high_pad_def)
  qed
  then have split: "padded_split E c t Q ?A ?B" by (rule padded_split_weaken[OF _ w])
  have left: "padded_refinement E c t ?A (map fst (deep_children ?A lo))"
    by (rule Deep_Cut.IH(1)) (use Deep_Cut.prems in simp)
  have right: "padded_refinement E c t ?B (map fst (deep_children ?B hi))"
    by (rule Deep_Cut.IH(2)) (use Deep_Cut.prems in simp)
  show ?case using padded_refinement.split[OF split left right] by simp
qed

lemma deep_exact_verts[simp]: "verts (deep_exact A plan) = A"
  by (induction plan arbitrary: A) auto

theorem deep_plan_exact:
  assumes "deep_plan_ok E c t Q plan" "A \<subseteq> Q"
  shows "cut_ok E c (deep_exact A plan)"
  using assms
proof (induction plan arbitrary: A Q)
  case (Deep_Leaf d)
  show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  let ?L = "{v\<in>A. h v \<le> r}" and ?R = "{v\<in>A. r < h v}"
  have inc: "?L \<subseteq> low_pad Q h r out p" "?R \<subseteq> high_pad Q h r out p"
    using Deep_Cut.prems(2) by (cases out; auto simp: low_pad_def high_pad_def)+
  have h: "rises E c A h" using Deep_Cut.prems by (auto intro: rises_mono)
  have tree: "cut_ok E c (deep_exact ?L lo)" "cut_ok E c (deep_exact ?R hi)"
  proof -
    show "cut_ok E c (deep_exact ?L lo)" by (rule Deep_Cut.IH(1)[OF _ inc(1)]) (use Deep_Cut.prems in simp)
    show "cut_ok E c (deep_exact ?R hi)" by (rule Deep_Cut.IH(2)[OF _ inc(2)]) (use Deep_Cut.prems in simp)
  qed
  have union: "?L \<union> ?R = A" by auto
  show ?case using h tree by (simp add: union)
qed

lemma deep_exact_in_children:
  assumes "A \<subseteq> Q"
  shows "list_all2 (\<subseteq>) (leaves (deep_exact A plan)) (map fst (deep_children Q plan))"
  using assms
proof (induction plan arbitrary: A Q)
  case (Deep_Leaf d)
  then show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  have "{v\<in>A. h v \<le> r} \<subseteq> low_pad Q h r out p" "{v\<in>A. r < h v} \<subseteq> high_pad Q h r out p"
    using Deep_Cut.prems by (cases out; auto simp: low_pad_def high_pad_def)+
  from Deep_Cut.IH(1)[OF this(1)] Deep_Cut.IH(2)[OF this(2)]
  show ?case by (simp add: list_all2_appendI)
qed

text \<open>
  A width can be chosen globally for an entire division. The inner merge
  uses the padded children intersected with the union of the exact bands.
  The outer merge has the same leaf order, with an intervening band at
  every cut. Applying this construction once on the residual and once on
  the wide cuts gives the four merges.
\<close>

theorem deep_merge_layout:
  fixes tr :: "'v cuts" and U :: "'v set" and w :: nat
  assumes ok: "deep_plan_ok E c t Q plan"
  defines "tr \<equiv> deep_exact Q plan" and "U \<equiv> \<Union>(set (bands w tr))"
  shows "padded_refinement E c t U (map (\<lambda>K. fst K \<inter> U) (deep_children Q plan))"
    "cut_ok E c tr" "verts tr = Q"
    "list_all2 (\<subseteq>) (leaves tr) (map fst (deep_children Q plan))"
proof -
  have "\<Union>(set (bands w tr)) \<subseteq> verts tr"
    by (induction tr) (auto simp: band_def)
  then have U: "U \<subseteq> Q" unfolding U_def tr_def by simp
  have pad: "padded_refinement E c t Q (map fst (deep_children Q plan))"
    by (rule deep_plan_padded[OF ok])
  have "Q \<inter> U = U" using U by blast
  show "padded_refinement E c t U (map (\<lambda>K. fst K \<inter> U) (deep_children Q plan))"
    using padded_refinement_inside[OF pad, of U] \<open>Q \<inter> U = U\<close> by (simp add: comp_def)
  show "cut_ok E c tr" unfolding tr_def by (rule deep_plan_exact[OF ok subset_refl])
  show "verts tr = Q" unfolding tr_def by simp
  show "list_all2 (\<subseteq>) (leaves tr) (map fst (deep_children Q plan))"
    unfolding tr_def by (rule deep_exact_in_children[OF subset_refl])
qed

subsection \<open>Using the existing merge executor\<close>

fun tagged_pieces :: "nat \<Rightarrow> 'v cuts \<Rightarrow> (nat option \<times> 'v set) list" where
  "tagged_pieces w (Leaf A) = [(Some 0,A)]"
| "tagged_pieces w (Cut h r lo hi) =
     tagged_pieces w lo @ (None, band w h r (verts lo \<union> verts hi)) #
       map (map_prod (map_option ((+) (length (leaves lo)))) id) (tagged_pieces w hi)"

lemma tagged_pieces_sets: "map snd (tagged_pieces w tr) = pieces w tr"
  by (induction tr) (simp_all add: map_prod_def comp_def case_prod_unfold)

lemma tagged_pieces_leaf:
  assumes "(Some i,A) \<in> set (tagged_pieces w tr)"
  shows "i < length (leaves tr) \<and> A = leaves tr ! i"
  using assms
proof (induction tr arbitrary: i A)
  case (Leaf S)
  then show ?case by simp
next
  case (Cut h r lo hi)
  show ?case
  proof (cases "(Some i,A) \<in> set (tagged_pieces w lo)")
    case True
    then show ?thesis using Cut.IH(1)[OF True] by (simp add: nth_append)
  next
    case False
    then obtain a where a: "(a,A) \<in> set (tagged_pieces w hi)" "Some i = map_option ((+) (length (leaves lo))) a"
      using Cut.prems by (auto simp: map_prod_def)
    then obtain j where j: "(Some j,A) \<in> set (tagged_pieces w hi)" "i = length (leaves lo) + j"
      by (cases a) auto
    then show ?thesis using Cut.IH(2)[OF j(1)] by (simp add: nth_append)
  qed
qed

definition deep_band_node where
  "deep_band_node Q plan t w inner outer =
     Band_Node Q (deep_children Q plan) t inner (tagged_pieces w (deep_exact Q plan)) w outer"

theorem deep_band_lawful:
  assumes ok: "deep_plan_ok E c t Q plan" and widths: "1 \<le> t" "2*d \<le> Suc inner*t" "2*d \<le> Suc outer*Suc w"
  shows "band_lawful E c d (deep_band_node Q plan t w inner outer)"
proof -
  let ?tr = "deep_exact Q plan"
  let ?ks = "deep_children Q plan"
  have leaves: "list_all2 (\<subseteq>) (leaves ?tr) (map fst ?ks)"
    by (rule deep_exact_in_children[OF subset_refl])
  have src: "i < length ?ks \<and> A \<subseteq> fst (?ks ! i)"
    if "(Some i,A) \<in> set (tagged_pieces w ?tr)" for i A
  proof -
    have i: "i < length (leaves ?tr)" "A = leaves ?tr ! i" using tagged_pieces_leaf[OF that] by auto
    have "leaves ?tr ! i \<subseteq> map fst ?ks ! i" by (rule list_all2_nthD[OF leaves i(1)])
    moreover have "i < length ?ks" using list_all2_lengthD[OF leaves] i(1) by simp
    ultimately show ?thesis using i(2) by simp
  qed
  have tree: "\<exists>tr. cut_ok E c tr \<and> verts tr = Q \<and> map snd (tagged_pieces w ?tr) = pieces w tr"
    using deep_plan_exact[OF ok subset_refl] tagged_pieces_sets[of w ?tr] by (intro exI[of _ ?tr]) simp
  show ?thesis unfolding deep_band_node_def band_lawful_def band_node.case
  proof (intro conjI)
    show "padded_refinement E c t Q (map fst ?ks)" by (rule deep_plan_padded[OF ok])
    show "1 \<le> t" by (rule widths(1))
    show "2*d \<le> Suc inner*t" by (rule widths(2))
    show "2*d \<le> Suc outer*Suc w" by (rule widths(3))
    show "\<exists>tr. cut_ok E c tr \<and> verts tr = Q \<and> map snd (tagged_pieces w ?tr) = pieces w tr" by (rule tree)
    show "\<forall>i A. (Some i,A) \<in> set (tagged_pieces w ?tr) \<longrightarrow> i < length ?ks \<and> A \<subseteq> fst (?ks ! i)"
      by (intro allI impI; rule src)
  qed
qed

definition execute_deep where
  "execute_deep order join solve residual wide =
    (let A = node_domain residual;
         label_A = execute_band order join solve residual
     in execute_band order join (\<lambda>K e. if K = A then label_A else solve K e) wide)"

context signed_rows
begin

theorem execute_deep_correct:
  fixes order :: "nat set \<Rightarrow> nat list"
  assumes ok: "band_lawful E c d residual" "band_lawful E c d wide"
    and sub: "node_domain residual \<subseteq> X" "node_domain wide \<subseteq> X"
    and X: "X \<subseteq> {..<N}" "finite X" "call_inv E c X d" and d: "1 \<le> d"
    and enum: "\<And>A. A \<subseteq> X \<Longrightarrow> distinct (order A) \<and> set (order A) = A"
    and kids_ready: "\<And>K e. (K,e) \<in> set (node_kids residual) \<Longrightarrow> region_answer E c K (order K) (solve K e)"
      "\<And>K e. (K,e) \<in> set (node_kids wide) \<Longrightarrow> K \<noteq> node_domain residual \<Longrightarrow>
         region_answer E c K (order K) (solve K e)"
  shows "region_answer E c (node_domain wide) (order (node_domain wide))
    (execute_deep order combine solve residual wide)"
proof -
  note A = execute_band_correct[OF ok(1) sub(1) X d enum kids_ready(1)]
  show ?thesis unfolding execute_deep_def Let_def
    by (rule execute_band_correct[OF ok(2) sub(2) X d enum]) (use A kids_ready(2) in auto)
qed

end

end
