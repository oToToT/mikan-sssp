section \<open>Exact mass and the stopping rule\<close>
theory Batch_Frontier
  imports "Mikan_Deep.Deep_Residual_Accounting"
begin

text \<open>We use both traversals of the computed plan in the same order.
  A member of the output is an exact set. The test uses its own padded
  leaf, even when two padded leaves happen to be equal.\<close>

fun batch_targets :: "('v set \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    'v set list \<Rightarrow> ('v set \<times> nat) list \<Rightarrow> 'v set list" where
  "batch_targets vol M t (Z#zs) ((Q,e)#ks) =
    (let tail = batch_targets vol M t zs ks in
     if M < 2^t * vol Q \<and> vol Q < 2 * vol Z then Z#tail else tail)"
| "batch_targets vol M t _ _ = []"

definition tolerate :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "tolerate M t A C \<longleftrightarrow> 2*C \<le> A \<or> t*C \<le> M"

lemma exact_partition_mass:
  fixes m :: "'a \<Rightarrow> nat"
  assumes "finite A"
  shows "sum_list (map (sum m) (leaves (deep_exact A plan))) = sum m A"
  using assms
proof (induction plan arbitrary: A)
  case (Deep_Leaf d) then show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  let ?B = "{v\<in>A. h v \<le> r}" and ?C = "{v\<in>A. r < h v}"
  have fin: "finite ?B" "finite ?C" using Deep_Cut.prems by auto
  have disj: "?B \<inter> ?C = {}" and eq: "?B \<union> ?C = A" by auto
  show ?case by (simp only: deep_exact.simps leaves.simps map_append sum_list_append
      Deep_Cut.IH(1)[OF fin(1)] Deep_Cut.IH(2)[OF fin(2)] sum.union_disjoint[OF fin disj, symmetric] eq)
qed

lemma exact_intersect:
  "map (\<lambda>Z. Z \<inter> R) (leaves (deep_exact A plan)) = leaves (deep_exact (A \<inter> R) plan)"
proof (induction plan arbitrary: A)
  case (Deep_Cut h r out p lo hi)
  have eq: "{v\<in>A. P v} \<inter> R = {v\<in>A \<inter> R. P v}" for P by auto
  show ?case by (simp add: Deep_Cut.IH eq)
qed simp

lemma batch_subset_mass:
  fixes w :: "'a set \<Rightarrow> nat"
  shows "sum_list (map w (batch_targets vol M t zs ks)) \<le> sum_list (map w zs)"
  by (induction vol M t zs ks rule: batch_targets.induct) (auto simp: Let_def)

lemma batch_target_origin:
  assumes z: "Z \<in> set (batch_targets vol M t zs ks)"
    and align: "list_all2 (\<subseteq>) zs (map fst ks)"
  shows "\<exists>Q e. (Q,e) \<in> set ks \<and> Z \<subseteq> Q \<and> M < 2^t * vol Q \<and> vol Q < 2 * vol Z"
  using z align
  by (induction vol M t zs ks rule: batch_targets.induct) (auto simp: Let_def split: if_splits)

lemma batch_complement:
  fixes vol :: "nat set \<Rightarrow> nat"
  assumes align: "list_all2 (\<subseteq>) zs (map fst ks)"
    and ok: "\<And>Q e. (Q,e) \<in> set ks \<Longrightarrow> vol Q \<le> M \<and> 1 \<le> e \<and> e \<le> d \<and>
      (\<forall>Z\<subseteq>Q. vol Z \<le> vol Q)"
  shows "real t * (real (sum_list (map vol zs)) -
            real (sum_list (map vol (batch_targets vol M t zs ks)))) \<le>
     node_credit M d vol ks +
       real t * (real (sum_list (map (vol \<circ> fst) ks)) - real (sum_list (map vol zs)))"
  using align ok
proof (induction ks arbitrary: zs)
  case Nil then show ?case by simp
next
  case (Cons y ks)
  obtain Q e where y: "y = (Q,e)" by (cases y)
  obtain Z rs where zs: "zs = Z#rs" and Z: "Z \<subseteq> Q"
    and align: "list_all2 (\<subseteq>) rs (map fst ks)" using Cons.prems(1) by (cases zs) (auto simp: y)
  have pre: "vol Q \<le> M" "1 \<le> e" "e \<le> d" "vol Z \<le> vol Q"
    using Cons.prems(2)[of Q e] Z by (auto simp: y)
  have y0: "real (vol Q) = 0 \<or> 1 \<le> real (vol Q)" by (cases "vol Q") simp_all
  let ?cr = "size_diameter_credit (real M) (real d) (real (vol Q)) (real e)"
  have pay: "real j * real (vol Q) \<le> ?cr" if "2^j * vol Q \<le> M" for j
  proof (rule stage_credit[OF y0])
    show "2^j * real (vol Q) \<le> real M" using of_nat_mono[OF that, where 'a=real] by simp
  qed (use pre in simp_all)
  have nn: "0 \<le> ?cr" using pay[of 0] pre(1) by simp
  have sub: "real t * real (vol Z) \<le> real t * real (vol Q)"
    by (rule mult_left_mono) (use pre(4) in simp_all)
  have rest: "real t * (real (sum_list (map vol rs)) -
        real (sum_list (map vol (batch_targets vol M t rs ks)))) \<le>
      node_credit M d vol ks + real t *
        (real (sum_list (map (vol \<circ> fst) ks)) - real (sum_list (map vol rs)))"
    by (rule Cons.IH[OF align]) (use Cons.prems(2) in auto)
  show ?case
  proof (cases "2^t * vol Q \<le> M")
    case True
    then show ?thesis using rest sub pay[OF True]
      by (simp add: y zs comp_def Let_def right_diff_distrib distrib_left split: if_splits; linarith)
  next
    case False
    show ?thesis
    proof (cases "vol Q < 2 * vol Z")
      case True
      then show ?thesis using False rest sub nn
        by (simp add: y zs comp_def Let_def right_diff_distrib distrib_left mult.left_commute[of "real t" 2] split: if_splits; linarith)
    next
      case False
      then have "real t * (2 * real (vol Z)) \<le> real t * real (vol Q)"
        using of_nat_mono[OF not_less[THEN iffD1, OF False], where 'a=real]
        by (intro mult_left_mono) simp_all
      then show ?thesis using False rest nn
        by (simp add: y zs comp_def Let_def right_diff_distrib distrib_left mult.left_commute[of "real t" 2] split: if_splits; linarith)
    qed
  qed
qed


context band_csr
begin

abbreviation "batch_plan X t A \<equiv> residual_plan X t (8*t) A"
abbreviation "batch_exact X t A \<equiv> leaves (deep_exact A (batch_plan X t A))"
abbreviation "batch_kids X t A \<equiv> deep_children A (batch_plan X t A)"
definition targets where
  "targets X t A = batch_targets G.vol (G.vol X) t (batch_exact X t A) (batch_kids X t A)"

lemma targets_mass:
  assumes A: "A \<subseteq> V"
  shows "sum_list (map (\<lambda>Z. G.vol (Z \<inter> R)) (targets X t A)) \<le> G.vol (A \<inter> R)"
proof -
  have "sum_list (map (\<lambda>Z. G.vol (Z \<inter> R)) (batch_exact X t A)) =
      sum_list (map G.vol (leaves (deep_exact (A \<inter> R) (batch_plan X t A))))"
    using exact_intersect[of R A "batch_plan X t A"] by (simp flip: exact_intersect add: comp_def)
  also have "\<dots> = G.vol (A \<inter> R)"
    unfolding G.vol_def by (rule exact_partition_mass) (use G.finite_sub[OF A] in simp)
  finally show ?thesis unfolding targets_def by (rule order_trans[OF batch_subset_mass order_eq_refl])
qed

theorem target_compact:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and hit: "Z \<in> set (targets X t A)"
  shows "Z \<subseteq> A \<and> G.vol X < 2^(t+1) * G.vol Z \<and>
    (\<exists>u. directed_balls.compact_at (walk_radius E c X) D u Z)"
proof -
  have AV: "A \<subseteq> V" using A X by blast
  have ai: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  interpret C: residual_division X G.vol t "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
       (meson subset_trans X budget_trial_ok)
  let ?ls = "frontier (C.divide_residual (8*t) A None)"
  obtain Q e where data: "(Q,e) \<in> set (batch_kids X t A)" "Z \<subseteq> Q"
    "G.vol X < 2^t * G.vol Q" "G.vol Q < 2 * G.vol Z"
    using batch_target_origin[OF hit[unfolded targets_def] deep_exact_in_children[OF subset_refl]] by blast
  have eq: "map fst (batch_kids X t A) = map fst ?ls"
    using residual_plan_post[where X=X and depth_bits=t and k="8*t", OF AV ai]
    unfolding C.divide_residual_def by blast
  have "Q \<in> set (map fst ?ls)" unfolding eq[symmetric] using data(1) by force
  then obtain q where q: "(Q,q) \<in> set ?ls" by auto
  note leaves = C.residual_leaves[where k="8*t" and j=0 and s=None, OF A]
  have all: "\<forall>(Q,q)\<in>set ?ls. Q \<subseteq> A \<and> (G.vol X < 2^t * G.vol Q \<longrightarrow>
    (\<exists>u. q = Some u \<and> u \<in> Q \<and> directed_balls.compact_at (walk_radius E c X) D u Q))"
    by (rule leaves) (use G.vol_mono[OF A X] in simp_all)
  obtain u where Q: "Q \<subseteq> A" "directed_balls.compact_at (walk_radius E c X) D u Q"
    using bspec[OF all q] data(3) by auto
  have "2^t * G.vol Q \<le> 2^t * (2 * G.vol Z)" by (intro mult_le_mono2 less_imp_le data(4))
  from less_le_trans[OF data(3) this] have large: "G.vol X < 2^(t+1) * G.vol Z"
    by (simp add: mult_ac)
  show ?thesis using large Q data(2)
    unfolding directed_balls.compact_at_def[OF walk_radius_directed] by blast
qed

theorem tolerate_frontier:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and t: "t \<le> L"
    and stop: "tolerate (G.vol X) t (G.vol A) (sum_list (map G.vol (targets X t A)))"
  shows "real t * real (G.vol A) \<le> 4 * node_credit (G.vol X) d G.vol (batch_kids X t A)
      + real (G.vol X)"
proof -
  let ?ks = "batch_kids X t A"
  let ?C = "sum_list (map G.vol (targets X t A))"
  let ?P = "node_credit (G.vol X) d G.vol ?ks"
  let ?ex = "real (sum_list (map (G.vol \<circ> fst) ?ks)) - real (G.vol A)"
  have AV: "A \<subseteq> V" using A X by blast
  have ai: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  have exact: "sum_list (map G.vol (batch_exact X t A)) = G.vol A"
    unfolding G.vol_def by (rule exact_partition_mass[OF G.finite_sub[OF AV]])
  have le: "?C \<le> G.vol A" unfolding targets_def by (rule order_trans[OF batch_subset_mass order_eq_refl[OF exact]])
  have ok: "G.vol Q \<le> G.vol X \<and> 1 \<le> e \<and> e \<le> d \<and> (\<forall>Z\<subseteq>Q. G.vol Z \<le> G.vol Q)"
    if "(Q,e) \<in> set ?ks" for Q e
  proof -
    have Q: "Q \<subseteq> A" "1 \<le> e" "e \<le> d"
      using residual_plan_post[where X=X and depth_bits=t and k="8*t", OF AV ai] that by blast+
    have QV: "Q \<subseteq> V" using Q AV by blast
    show ?thesis using G.vol_mono[OF subset_trans[OF Q(1) A] X] Q(2,3) G.vol_mono[OF _ QV] by blast
  qed
  have price: "real t * (real (G.vol A) - real ?C) \<le> ?P + real t * ?ex"
    using batch_complement[where t=t and zs="batch_exact X t A",
      OF deep_exact_in_children[OF subset_refl] ok] by (simp only: exact targets_def)
  have pad: "?ex \<le> ?P/(9*real L)"
    using residual_frontier_payment(2)[where depth_bits=t and k="8*t", OF X A ai]
    by (simp only: real_sum_list comp_def)
  have pos: "0 < real L" using G.L_pos by simp
  have pay: "9 * real L * ?ex \<le> ?P" using pad pos by (simp add: field_simps)
  have mult: "real t * ?ex \<le> ?P" if "0 \<le> ?ex"
    by (intro order_trans[OF _ pay] mult_right_mono[OF _ that]) (use t in linarith)
  have smaller: "0 \<le> real t * (real (G.vol A) - real ?C)"
    by (intro mult_nonneg_nonneg) (use le in simp_all)
  have "real t * (real (G.vol A) - real ?C) \<le> 2*?P"
  proof (cases "0 \<le> ?ex")
    case True then show ?thesis using price mult[OF True] by linarith
  next
    case False then have "real t * ?ex \<le> 0" by (intro mult_nonneg_nonpos) simp_all
    then show ?thesis using price smaller by linarith
  qed
  moreover have "real t * real (G.vol A) \<le> 2 * (real t * (real (G.vol A) - real ?C)) + real (G.vol X)"
  proof -
    have m: "2 * (real t * real ?C) \<le> real t * real (G.vol A) \<or>
        real t * real ?C \<le> real (G.vol X)"
    proof (cases "2 * ?C \<le> G.vol A")
      case True
      from of_nat_mono[OF mult_le_mono2[OF True, of t], where 'a=real]
      show ?thesis by (simp only: of_nat_mult of_nat_numeral mult.left_commute[of "real t" 2]; blast)
    next
      case False
      then have "t * ?C \<le> G.vol X" using stop by (simp add: tolerate_def)
      from of_nat_mono[OF this, where 'a=real] show ?thesis by (simp only: of_nat_mult; blast)
    qed
    then show ?thesis using smaller unfolding right_diff_distrib by linarith
  qed
  ultimately show ?thesis unfolding right_diff_distrib by linarith
qed

end

end
