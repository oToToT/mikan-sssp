section \<open>Flattening the division and the wide cuts\<close>
theory Deep_Layout
  imports "Mikan_Band.Band_Bill"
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

fun wide_remainder :: "('a \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow> 'a list \<Rightarrow> 'b \<Rightarrow> 'b" where
  "wide_remainder carve_one [] A = A"
| "wide_remainder carve_one (p#ps) A = wide_remainder carve_one ps (carve_one p A)"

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

lemma wide_remainder_leaf:
  "(wide_remainder (\<lambda>z A. after_wide_cut A (select z A)) cs P,d)
    \<in> set (deep_children P (carve_deep select cs P d))"
proof (induction cs arbitrary: P)
  case Nil
  then show ?case by simp
next
  case (Cons z cs)
  show ?case
  proof (cases "select z P")
    case None
    then show ?thesis using Cons.IH[of P] by simp
  next
    case (Some cut)
    obtain h r out p where cut: "cut = (h,r,out,p)" by (cases cut) auto
    show ?thesis using Cons.IH[of "after_wide_cut P (Some cut)"] Some
      by (cases out) (simp_all add: cut)
  qed
qed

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

abbreviation layer_pieces where "layer_pieces A plan w \<equiv> tagged_pieces w (deep_exact A plan)"

definition deep_layer :: "nat set \<Rightarrow> nat deep_plan \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> merge_layer" where
  "deep_layer A plan w bo = (layer_pieces A plan w, w, bo)"

lemma layer_pieces_sub:
  "band_union (layer_pieces A plan w) \<subseteq> A"
proof -
  have "\<Union>(set (map snd (layer_pieces A plan w))) = A"
    by (simp only: tagged_pieces_sets pieces_union deep_exact_verts)
  then show ?thesis unfolding band_union_def by fastforce
qed

theorem deep_layer_lawful:
  assumes ok: "deep_plan_ok E c t Q plan" and sub: "A \<subseteq> Q"
    and width: "2*d \<le> Suc outer * Suc w"
    and tail: "layers_ok E c d (deep_children Q plan) (band_union (layer_pieces A plan w)) ls"
  shows "layers_ok E c d (deep_children Q plan) A (deep_layer A plan w outer # ls)"
proof -
  let ?tr = "deep_exact A plan"
  let ?ks = "deep_children Q plan"
  have leaves: "list_all2 (\<subseteq>) (leaves ?tr) (map fst ?ks)"
    by (rule deep_exact_in_children[OF sub])
  have src: "i < length ?ks \<and> A \<subseteq> fst (?ks ! i)"
    if "(Some i,A) \<in> set (tagged_pieces w ?tr)" for i A
  proof -
    have i: "i < length (leaves ?tr)" "A = leaves ?tr ! i" using tagged_pieces_leaf[OF that] by auto
    have "leaves ?tr ! i \<subseteq> map fst ?ks ! i" by (rule list_all2_nthD[OF leaves i(1)])
    moreover have "i < length ?ks" using list_all2_lengthD[OF leaves] i(1) by simp
    ultimately show ?thesis using i(2) by simp
  qed
  have tree: "\<exists>tr. cut_ok E c tr \<and> verts tr = A \<and> map snd (tagged_pieces w ?tr) = pieces w tr"
    using deep_plan_exact[OF ok sub] tagged_pieces_sets[of w ?tr] by (intro exI[of _ ?tr]) simp
  show ?thesis unfolding deep_layer_def layers_ok.simps
    using width tree src tail by blast
qed

theorem deep_band_lawful:
  assumes ok: "deep_plan_ok E c t Q plan" and widths: "1 \<le> t" "2*d \<le> Suc inner*t" "2*d \<le> Suc outer*Suc w"
  shows "band_lawful E c d (deep_band_node Q plan t w inner outer)"
proof -
  note layer = deep_layer_lawful[where ls="[]", OF ok subset_refl widths(3), simplified]
  show ?thesis using layer deep_plan_padded[OF ok] widths(1,2)
    unfolding deep_layer_def deep_band_node_def band_lawful_def band_node.case layers_ok.simps by blast
qed

abbreviation all_layers :: "band_node \<Rightarrow> merge_layer list \<Rightarrow> merge_layer list" where
  "all_layers wide ls \<equiv> (node_outer wide,band_width wide,outer_limit wide)#ls"

definition execute_deep where
  "execute_deep order join solve residual more wide ls =
    (let A = node_domain residual;
         label_A = execute_layers order join solve (node_domain residual) (node_kids residual)
           (inner_limit residual) (all_layers residual more)
     in execute_layers order join (\<lambda>K e. if K = A then label_A else solve K e)
        (node_domain wide) (node_kids wide) (inner_limit wide) (all_layers wide ls))"

context signed_rows
begin

theorem execute_deep_correct:
  fixes order :: "nat set \<Rightarrow> nat list"
  assumes ok: "band_lawful E c d residual" "band_lawful E c d wide"
    and extra: "layers_ok E c d (node_kids wide) (band_union (node_outer wide)) ls"
    and res: "layers_ok E c d (node_kids residual) (band_union (node_outer residual)) more"
    and sub: "node_domain residual \<subseteq> X" "node_domain wide \<subseteq> X"
    and X: "X \<subseteq> {..<N}" "finite X" "call_inv E c X d" and d: "1 \<le> d"
    and enum: "\<And>A. A \<subseteq> X \<Longrightarrow> distinct (order A) \<and> set (order A) = A"
    and kids_ready: "\<And>K e. (K,e) \<in> set (node_kids residual) \<Longrightarrow> region_answer E c K (order K) (solve K e)"
      "\<And>K e. (K,e) \<in> set (node_kids wide) \<Longrightarrow> K \<noteq> node_domain residual \<Longrightarrow>
         region_answer E c K (order K) (solve K e)"
  shows "region_answer E c (node_domain wide) (order (node_domain wide))
    (execute_deep order combine solve residual more wide ls)"
proof -
  have re: "padded_refinement E c (pad_width residual) (node_domain residual) (map fst (node_kids residual))"
    "1 \<le> pad_width residual" "2*d \<le> Suc (inner_limit residual) * pad_width residual"
    "layers_ok E c d (node_kids residual) (node_domain residual) (all_layers residual more)"
    using ok(1) res by (cases residual; simp add: band_lawful_def)+
  note A = execute_layers_correct[OF re sub(1) X d enum kids_ready(1)]
  have ref: "padded_refinement E c (pad_width wide) (node_domain wide) (map fst (node_kids wide))"
    and t: "1 \<le> pad_width wide" "2*d \<le> Suc (inner_limit wide) * pad_width wide"
    and layers: "layers_ok E c d (node_kids wide) (node_domain wide) (all_layers wide ls)"
    using ok(2) extra by (cases wide; simp add: band_lawful_def)+
  show ?thesis unfolding execute_deep_def Let_def
    by (rule execute_layers_correct[OF ref t layers sub(2) X d enum]) (use A kids_ready(2) in auto)
qed

end

end
