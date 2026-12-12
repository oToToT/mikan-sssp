section \<open>Joining the two batched endings to the common merge executor\<close>
theory Batch_Shape
  imports Batch_Heavy "Mikan_Deep.Deep_Recursion"
begin

lemma path_requests:
  assumes "cut_path ok A cs R"
  shows "set (deep_children A (path_plan cs A d)) =
    insert (R,d) ((\<lambda>K. (K,d)) ` set (path_pads cs A))"
  using assms
proof (induction cs arbitrary: A)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  have tail: "cut_path ok (after_wide_cut A (Some z)) cs R" using Cons.prems by simp
  obtain h r out p where z: "z = (h,r,out,p)" by (cases z) auto
  show ?case using Cons.IH[OF tail] by (cases out) (auto simp: z)
qed

context band_csr
begin

definition batch_inner where
 "batch_inner X e = (case batch_end X e of
      None \<Rightarrow> residual_band_node X (2^e) (batch_rest X e)
    | Some T \<Rightarrow> seed_node (batch_rest X e) T)"

definition batch_shape where
  "batch_shape X e = Deep_Frontier (batch_inner X e) (batch_wide X e)"

abbreviation "batch_child X K k \<equiv>
   K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d \<and> call_inv E c K k \<and>
   (8*G.vol K \<le> 7*G.vol X \<or> 2*k \<le> d)"

lemma mixed_child:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and hit: "(K,k) \<in> set (node_kids (residual_band_node X (2^e) A))"
  shows "batch_child X K k"
proof -
  let ?t = "(2::nat)^e"
  have AV: "A \<subseteq> V" using A X by blast
  have call: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  interpret C: residual_division X G.vol ?t "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  let ?ls = "frontier (C.divide_residual (8*?t) A None)"
  have h: "(K,k) \<in> set (batch_kids X ?t A)" using hit
    by (simp only: residual_band_node_def deep_band_node_def band_node.sel)
  note plan = residual_plan_children[where X=X and depth_bits="?t" and k="8*?t", OF AV call]
  have data: "K \<subseteq> A" "1 \<le> k" "k \<le> d" "call_inv E c K k" using plan h by blast+
  have map: "batch_kids X ?t A = map (frontier_child d) ?ls"
    using plan unfolding C.divide_residual_def by blast
  obtain q where q: "(K,q) \<in> set ?ls" "k = (if q = None then d else d div 2)"
    using h unfolding map by force
  have smaller: "8*G.vol K \<le> 7*G.vol X \<or> 2*k \<le> d"
  proof (cases "q=None")
    case False
    have "k = d div 2" using q(2) by (simp only: if_not_P[OF False])
    then show ?thesis by arith
  next
    case True
    have leaves: "\<forall>(Q,z)\<in>set ?ls. Q \<subseteq> A \<and> (G.vol X < 2^?t * G.vol Q \<longrightarrow>
        (\<exists>u. z = Some u \<and> u \<in> Q \<and> directed_balls.compact_at (walk_radius E c X) D u Q))"
      by (rule C.residual_leaves[where j=0, OF A]) (use G.vol_mono[OF A X] in simp_all)
    have small: "2^?t * G.vol K \<le> G.vol X" using bspec[OF leaves q(1)] True by auto
    have "(2::nat)^1 \<le> 2^?t" by (rule power_increasing) simp_all
    then have bits: "(2::nat) \<le> 2^?t" by simp
    have "2*G.vol K \<le> G.vol X" by (rule order_trans[OF mult_le_mono1[OF bits] small])
    then show ?thesis by arith
  qed
  show ?thesis using data A smaller by blast
qed

lemma batch_inner_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d"
  shows "node_domain (batch_inner X e) = batch_rest X e"
    "band_lawful E c d (batch_inner X e)"
    "\<forall>(K,k)\<in>set (node_kids (batch_inner X e)). batch_child X K k"
    "(\<Sum>(K,k)\<leftarrow>node_kids (batch_inner X e). Phi (real L) (batch_v K) (real k)) \<le>
       batch_phi (batch_rest X e)"
proof -
  let ?R = "batch_rest X e"
  have RX: "?R \<subseteq> X" by (rule batch_wide_plan(2)[OF X inv M e])
  have RV: "?R \<subseteq> V" using RX X by blast
  have ri: "call_inv E c ?R d" by (rule call_inv_mono[OF inv RX G.finite_sub[OF X] order_refl])
  have all: "node_domain (batch_inner X e) = ?R \<and> band_lawful E c d (batch_inner X e) \<and>
    (\<forall>(K,k)\<in>set (node_kids (batch_inner X e)). batch_child X K k) \<and>
    (\<Sum>(K,k)\<leftarrow>node_kids (batch_inner X e). Phi (real L) (batch_v K) (real k)) \<le> batch_phi ?R"
  proof (cases "batch_end X e")
    case None
    show ?thesis unfolding batch_inner_def None option.case
      apply (rule conjI[OF residual_band_node_lawful(1)[OF RV ri]])
      apply (rule conjI[OF residual_band_node_lawful(2)[OF RV ri]])
      apply (rule conjI)
       apply (rule ballI, unfold case_prod_unfold, rule mixed_child[OF X inv RX], simp)
      using residual_band_conservation[where X=X and depth_bits="2^e", OF RV ri]
      by (simp only: case_prod_unfold map_map comp_def fst_conv snd_conv)
  next
    case (Some T)
    have heavy: "heavy_seed X ?R T" using batch_output(2)[OF X inv M e] unfolding Some option.case .
    note post = seed_node_post[OF X RX heavy inv scale]
    have each: "batch_child X K k" if "(K,k) \<in> set (node_kids (seed_node ?R T))" for K k
    proof -
      have K: "batch_child ?R K k" using post(3) that by auto
      have le: "G.vol ?R \<le> G.vol X" by (rule G.vol_mono[OF RX X])
      show ?thesis using K RX le by (elim conjE; intro conjI; (assumption | blast | arith))
    qed
    show ?thesis unfolding batch_inner_def Some option.case
      using post each by (intro conjI post(1,2); (assumption | blast | force))
  qed
  from all show "node_domain (batch_inner X e) = ?R" "band_lawful E c d (batch_inner X e)"
    "\<forall>(K,k)\<in>set (node_kids (batch_inner X e)). batch_child X K k"
    "(\<Sum>(K,k)\<leftarrow>node_kids (batch_inner X e). Phi (real L) (batch_v K) (real k)) \<le> batch_phi ?R"
    by blast+
qed

end


context band_csr
begin

lemma batch_requests_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d"
    and mem: "(K,k) \<in> set (deep_requests (batch_shape X e))"
  shows "batch_child X K k"
proof -
  note inner = batch_inner_post[OF X inv M e scale]
  note path = batch_output(1)[OF X inv M e]
  have hit: "(K,k) \<in> set (node_kids (batch_inner X e)) \<or>
      (K,k) \<in> (\<lambda>P. (P,d)) ` set (batch_pads X e)"
    using mem by (simp add: batch_shape_def batch_wide_def deep_band_node_def inner(1)
      path_requests[OF path]; blast)
  from hit show ?thesis
  proof
    assume h: "(K,k) \<in> set (node_kids (batch_inner X e))"
    show ?thesis using bspec[OF inner(3) h] by simp
  next
    assume "(K,k) \<in> (\<lambda>P. (P,d)) ` set (batch_pads X e)"
    then have pad: "K \<in> set (batch_pads X e)" "k=d" by auto
    have small: "K \<subseteq> X" "8*G.vol K \<le> 7*G.vol X"
      using bspec[OF conjunct1[OF path_payments[OF X M subset_refl path]] pad(1)] by blast+
    have call: "call_inv E c K d" by (rule call_inv_mono[OF inv small(1) G.finite_sub[OF X] order_refl])
    show ?thesis using small call diam by (simp add: pad(2))
  qed
qed

theorem batch_shape_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d"
  shows "deep_shape_ok E c X d (batch_shape X e) \<and>
    (\<forall>(K,k)\<in>set (deep_requests (batch_shape X e)).
      call_inv E c K k \<and> K \<subseteq> X \<and> 1 \<le> k \<and> G.vol K+k < G.vol X+d)"
proof (rule conjI)
  have dom: "node_domain (batch_wide X e) = X" by (simp add: batch_wide_def deep_band_node_def)
  show "deep_shape_ok E c X d (batch_shape X e)"
    using batch_inner_post(1,2)[OF X inv M e scale] batch_wide_plan(2)[OF X inv M e]
      batch_wide_lawful[OF X inv M e] dom by (simp add: batch_shape_def)
  have each: "call_inv E c K k \<and> K \<subseteq> X \<and> 1 \<le> k \<and> G.vol K+k < G.vol X+d"
    if h: "(K,k) \<in> set (deep_requests (batch_shape X e))" for K k
  proof -
    note child = batch_requests_post[OF X inv M e scale h]
    have vol: "G.vol K \<le> G.vol X" by (rule G.vol_mono[OF conjunct1[OF child] X])
    show ?thesis using child vol M by (elim conjE; intro conjI; (assumption | arith))
  qed
  show "\<forall>(K,k)\<in>set (deep_requests (batch_shape X e)).
      call_inv E c K k \<and> K \<subseteq> X \<and> 1 \<le> k \<and> G.vol K+k < G.vol X+d"
    by (rule ballI, unfold case_prod_unfold, rule each, simp)
qed

end

end
