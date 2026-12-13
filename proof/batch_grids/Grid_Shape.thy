section \<open>Joining the residual and wide plans\<close>
theory Grid_Shape
  imports Grid_Output
begin

context grid_csr
begin

definition cap_node where
  "cap_node X t A = deep_band_node A (grid_plan X t A)
     cap_skin cap_peel (128*cap_shells) (512*Gr.N0)"

lemma grid_counts_pos: "0 < Gr.N0" "0 < Gr.G0" "0 < Gr.G1" "0 < Gr.H1"
  by (simp_all add: less_max_iff_disj)

lemma cap_node_lawful:
  assumes A: "A \<subseteq> V" and inv: "call_inv E c A d"
  shows "node_domain (cap_node X t A) = A"
    "band_lawful E c d (cap_node X t A)"
proof -
  show "node_domain (cap_node X t A) = A" by (simp add: cap_node_def deep_band_node_def)
  have plan: "deep_plan_ok E c cap_skin A (grid_plan X t A)" using cap_flat_post[OF assms] by blast
  have pos: "0 < 4*Gr.N0" "0 < cap_shells" using grid_counts_pos by simp_all
  have outer: "2*d \<le> Suc (512*Gr.N0) * Suc cap_peel"
    using round_cap[OF pos(1) B.D_lower] by (simp only: cap_width(2); simp)
  show "band_lawful E c d (cap_node X t A)" unfolding cap_node_def
    by (rule deep_band_lawful[OF plan _ round_cap[OF pos(2) B.D_lower] outer]) simp
qed

lemma cap_node_conservation:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "(\<Sum>(K,e)\<leftarrow>node_kids (cap_node X depth_bits P). Phi L (G.vol K) e) \<le> Phi L (G.vol P) d"
  unfolding cap_node_def deep_band_node_def band_node.sel by (rule cap_conservation[OF P inv])

lemma grid_heavy:
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and big: "heavy_seed X P T"
  shows "G.vol P \<le> 8*G.vol (set_ball P T out D)"
proof -
  have "G.vol X < 4*G.vol (set_ball P T out D)" using big unfolding heavy_seed_def by blast
  then show ?thesis using G.vol_mono[OF P X] by arith
qed

lemma grid_seed_node_post:
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and big: "heavy_seed X P T"
    and inv: "call_inv E c X d"
  shows "node_domain (Wide.thin_node P T) = P"
    "band_lawful E c d (Wide.thin_node P T)"
    "B.kids_ok P (node_kids (Wide.thin_node P T))"
proof -
  obtain u where u: "directed_balls.compact_at (walk_radius E c X) D u T"
    using big unfolding heavy_seed_def by blast
  have pos: "G.vol X < 4 * G.vol (set_ball P T True D)" using big unfolding heavy_seed_def by blast
  have ne: "P \<noteq> {}"
  proof
    assume "P = {}"
    then have "set_ball P T True D = {}" using seeded_balls.ball_sub[where E=E and c=c and U=P and S=T and outward=True and r=D] by auto
    then show False using pos by (simp add: G.vol_def)
  qed
  show "node_domain (Wide.thin_node P T) = P" "band_lawful E c d (Wide.thin_node P T)"
    "B.kids_ok P (node_kids (Wide.thin_node P T))"
    using Wide.thin_post[OF X P ne grid_heavy[OF X P big] u inv grid_scale] by blast+
qed

definition grid_inner where
 "grid_inner X e = (case grid_end X e of
      None \<Rightarrow> cap_node X (2^e) (grid_rest X e)
    | Some T \<Rightarrow> Wide.thin_node (grid_rest X e) T)"

abbreviation "grid_narrow_rounds \<equiv> 512*(Gr.G0*Gr.He)"

definition grid_residual_layers where
  "grid_residual_layers X e = (case grid_end X e of
      None \<Rightarrow> []
    | Some T \<Rightarrow> [middle_layer (grid_inner X e) (Wide.thin_plan (grid_rest X e) T)
        Wide.narrow_peel grid_narrow_rounds])"

lemma narrow_ratio: "Wide.narrow_peel = D div (4*(Gr.G0*Gr.He))"
proof -
  have "B.hS = (4*(Gr.G0*Gr.He))*Gr.Gi"
    by (simp only: Wide.length Gr.nested_widths(3) mult_ac)
  then show ?thesis by (simp only: Gr.thin_seed \<open>B.hS = (4*(Gr.G0*Gr.He))*Gr.Gi\<close>; simp)
qed

lemma grid_residual_lawful:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  shows "layers_ok E c d (node_kids (grid_inner X e))
    (band_union (node_outer (grid_inner X e))) (grid_residual_layers X e)"
proof (cases "grid_end X e")
  case None
  then show ?thesis by (simp add: grid_residual_layers_def)
next
  case (Some T)
  have RX: "grid_rest X e \<subseteq> X" by (rule grid_wide_plan(2)[OF X inv M e])
  have heavy: "heavy_seed X (grid_rest X e) T"
    using grid_output(2)[OF X inv M e] unfolding Some option.case .
  note plan = Wide.thin_plan_children(1)[OF subset_trans[OF RX X] grid_heavy[OF X RX heavy]]
  have n: "0 < 4*(Gr.G0*Gr.He)" by simp
  have lim: "2*d \<le> Suc grid_narrow_rounds * Suc Wide.narrow_peel"
    using round_cap[OF n B.D_lower] by (simp only: narrow_ratio; simp)
  show ?thesis unfolding grid_residual_layers_def Some option.case grid_inner_def
      middle_layer_def Wide.thin_node_def deep_band_node_def band_node.sel
    by (rule deep_layer_lawful[OF plan layer_pieces_sub lim]) simp
qed

definition grid_shape where
  "grid_shape X e = Deep_Frontier (grid_inner X e) (grid_residual_layers X e) (grid_wide X e) [grid_middle X e]"

abbreviation "grid_child X K k \<equiv>
   K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d \<and> call_inv E c K k \<and>
   (8*G.vol K \<le> 7*G.vol X \<or> 2*k \<le> d)"

lemma grid_mixed_child:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and hit: "(K,k) \<in> set (node_kids (cap_node X (2^e) A))"
  shows "grid_child X K k"
proof -
  let ?t = "(2::nat)^e"
  have AV: "A \<subseteq> V" using A X by blast
  have call: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  interpret C: residual_division X G.vol ?t "cap_skin" E c
    "directed_balls.compact_at (walk_radius E c X) D" "cap_children"
    by (rule cap_residual_contract[OF X inv])
  let ?ls = "frontier (C.divide_residual (8*?t) A None)"
  have h: "(K,k) \<in> set (grid_kids X ?t A)" using hit
    by (simp only: cap_node_def deep_band_node_def band_node.sel)
  note plan = cap_flat_children[where X=X and depth_bits="?t" and k="8*?t", OF AV call]
  have data: "K \<subseteq> A" "1 \<le> k" "k \<le> d" "call_inv E c K k" using plan h by blast+
  have map: "grid_kids X ?t A = map (frontier_child d) ?ls"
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

lemma grid_inner_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  shows "node_domain (grid_inner X e) = grid_rest X e"
    "band_lawful E c d (grid_inner X e)"
    "\<forall>(K,k)\<in>set (node_kids (grid_inner X e)). grid_child X K k"
    "(\<Sum>(K,k)\<leftarrow>node_kids (grid_inner X e). Phi (real L) (batch_v K) (real k)) \<le>
       batch_phi (grid_rest X e)"
proof -
  let ?R = "grid_rest X e"
  have RX: "?R \<subseteq> X" by (rule grid_wide_plan(2)[OF X inv M e])
  have RV: "?R \<subseteq> V" using RX X by blast
  have ri: "call_inv E c ?R d" by (rule call_inv_mono[OF inv RX G.finite_sub[OF X] order_refl])
  have all: "node_domain (grid_inner X e) = ?R \<and> band_lawful E c d (grid_inner X e) \<and>
    (\<forall>(K,k)\<in>set (node_kids (grid_inner X e)). grid_child X K k) \<and>
    (\<Sum>(K,k)\<leftarrow>node_kids (grid_inner X e). Phi (real L) (batch_v K) (real k)) \<le> batch_phi ?R"
  proof (cases "grid_end X e")
    case None
    show ?thesis unfolding grid_inner_def None option.case
      apply (rule conjI[OF cap_node_lawful(1)[OF RV ri]])
      apply (rule conjI[OF cap_node_lawful(2)[OF RV ri]])
      apply (rule conjI)
       apply (rule ballI, unfold case_prod_unfold, rule grid_mixed_child[OF X inv RX], simp)
      using cap_node_conservation[where X=X and depth_bits="2^e", OF RV ri]
      by (simp only: case_prod_unfold map_map comp_def fst_conv snd_conv)
  next
    case (Some T)
    have heavy: "heavy_seed X ?R T" using grid_output(2)[OF X inv M e] unfolding Some option.case .
    note post = grid_seed_node_post[OF X RX heavy inv]
    have each: "grid_child X K k" if "(K,k) \<in> set (node_kids (Wide.thin_node ?R T))" for K k
    proof -
      have K: "grid_child ?R K k" using post(3) that by auto
      have le: "G.vol ?R \<le> G.vol X" by (rule G.vol_mono[OF RX X])
      show ?thesis using K RX le by (elim conjE; intro conjI; (assumption | blast | arith))
    qed
    show ?thesis unfolding grid_inner_def Some option.case
      using post each by (intro conjI post(1,2); (assumption | blast | force))
  qed
  from all show "node_domain (grid_inner X e) = ?R" "band_lawful E c d (grid_inner X e)"
    "\<forall>(K,k)\<in>set (node_kids (grid_inner X e)). grid_child X K k"
    "(\<Sum>(K,k)\<leftarrow>node_kids (grid_inner X e). Phi (real L) (batch_v K) (real k)) \<le> batch_phi ?R"
    by blast+
qed

lemma grid_requests_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
    and mem: "(K,k) \<in> set (deep_requests (grid_shape X e))"
  shows "grid_child X K k"
proof -
  note inner = grid_inner_post[OF X inv M e]
  note path = grid_output(1)[OF X inv M e]
  have hit: "(K,k) \<in> set (node_kids (grid_inner X e)) \<or>
      (K,k) \<in> (\<lambda>P. (P,d)) ` set (grid_pads X e)"
    using mem by (simp add: grid_shape_def grid_wide_def deep_band_node_def inner(1)
      path_requests[OF path]; blast)
  from hit show ?thesis
  proof
    assume h: "(K,k) \<in> set (node_kids (grid_inner X e))"
    show ?thesis using bspec[OF inner(3) h] by simp
  next
    assume "(K,k) \<in> (\<lambda>P. (P,d)) ` set (grid_pads X e)"
    then have pad: "K \<in> set (grid_pads X e)" "k=d" by auto
    have small: "K \<subseteq> X" "8*G.vol K \<le> 7*G.vol X"
      using bspec[OF conjunct1[OF grid_path_payments[OF X M subset_refl path]] pad(1)] by blast+
    have call: "call_inv E c K d" by (rule call_inv_mono[OF inv small(1) G.finite_sub[OF X] order_refl])
    show ?thesis using small call diam by (simp add: pad(2))
  qed
qed

theorem grid_shape_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  shows "deep_shape_ok E c X d (grid_shape X e) \<and>
    (\<forall>(K,k)\<in>set (deep_requests (grid_shape X e)).
      call_inv E c K k \<and> K \<subseteq> X \<and> 1 \<le> k \<and> G.vol K+k < G.vol X+d)"
proof (rule conjI)
  have dom: "node_domain (grid_wide X e) = X" by (simp add: grid_wide_def deep_band_node_def)
  show "deep_shape_ok E c X d (grid_shape X e)"
    using grid_inner_post(1,2)[OF X inv M e] grid_wide_plan(2)[OF X inv M e]
      grid_wide_lawful[OF X inv M e] grid_middle_lawful[OF X inv M e] grid_residual_lawful[OF X inv M e] dom by (simp add: grid_shape_def)
  have each: "call_inv E c K k \<and> K \<subseteq> X \<and> 1 \<le> k \<and> G.vol K+k < G.vol X+d"
    if h: "(K,k) \<in> set (deep_requests (grid_shape X e))" for K k
  proof -
    note child = grid_requests_post[OF X inv M e h]
    have vol: "G.vol K \<le> G.vol X" by (rule G.vol_mono[OF conjunct1[OF child] X])
    show ?thesis using child vol M by (elim conjE; intro conjI; (assumption | arith))
  qed
  show "\<forall>(K,k)\<in>set (deep_requests (grid_shape X e)).
      call_inv E c K k \<and> K \<subseteq> X \<and> 1 \<le> k \<and> G.vol K+k < G.vol X+d"
    by (rule ballI, unfold case_prod_unfold, rule each, simp)
qed

abbreviation "grid_requests X e \<equiv> deep_requests (grid_shape X e)"
abbreviation "grid_inner_requests X e \<equiv> node_kids (grid_inner X e)"

lemma grid_request_sum:
  fixes f :: "nat set \<Rightarrow> nat \<Rightarrow> 'a::comm_monoid_add"
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  shows "(\<Sum>(K,k)\<leftarrow>grid_requests X e. f K k) =
      (\<Sum>(K,k)\<leftarrow>grid_inner_requests X e. f K k) + (\<Sum>K\<leftarrow>grid_pads X e. f K d)"
proof -
  let ?R = "grid_rest X e" and ?cs = "grid_cuts X e"
  let ?ks = "deep_children X (path_plan ?cs X d)"
  let ?ft = "\<lambda>K. if K = ?R then 0 else f K d"
  note path = grid_output(1)[OF X inv M e]
  have eq: "snd x = d" if "x \<in> set ?ks" for x
    using that unfolding path_requests[OF path] by auto
  have ne: "K \<noteq> ?R" if "K \<in> set (grid_pads X e)" for K
    using bspec[OF conjunct1[OF grid_path_payments[OF X M subset_refl path]] that] by blast
  have "(\<Sum>(K,k)\<leftarrow>filter (\<lambda>x. fst x \<noteq> ?R) ?ks. f K k) = (\<Sum>x\<leftarrow>filter (\<lambda>x. fst x \<noteq> ?R) ?ks. ?ft (fst x))"
    by (rule arg_cong[where f=sum_list], rule map_cong[OF refl]) (use eq in \<open>auto simp: case_prod_unfold\<close>)
  also have "\<dots> = (\<Sum>x\<leftarrow>?ks. ?ft (fst x))" by (rule sum_list_map_filter) simp
  also have "\<dots> = (\<Sum>K\<leftarrow>grid_pads X e. ?ft K)"
    using wide_pad_sum[where select=read_cut and cs="?cs" and A=X and d=d and f="?ft"]
    unfolding case_prod_unfold cut_path_result(2)[OF path] by simp
  also have "\<dots> = (\<Sum>K\<leftarrow>grid_pads X e. f K d)"
    by (rule arg_cong[where f=sum_list], rule map_cong[OF refl]) (use ne in simp)
  finally show ?thesis
    by (simp only: grid_shape_def deep_requests.simps grid_wide_def deep_band_node_def
      band_node.sel grid_inner_post(1)[OF assms] map_append sum_list_append)
qed

theorem grid_kids_ok:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  shows "B.kids_ok X (grid_requests X e)"
proof (intro conjI)
  let ?R = "grid_rest X e" and ?cs = "grid_cuts X e"
  note inner = grid_inner_post[OF assms]
  note path = grid_output(1)[OF X inv M e]
  note sum = grid_request_sum[OF assms]
  have RX: "?R \<subseteq> X" by (rule cut_path_result(1)[OF path])
  have RV: "?R \<subseteq> V" using RX X by blast
  show "\<forall>(K,k)\<in>set (grid_requests X e). K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d \<and>
      (8*G.vol K \<le> 7*G.vol X \<or> 2*k \<le> d) \<and> call_inv E c K k"
    using grid_requests_post[OF assms] by force
  have inner_mass: "G.vol ?R \<le> (\<Sum>(K,k)\<leftarrow>grid_inner_requests X e. G.vol K)"
    by (rule lawful_covers[OF RV inner(1,2)])
  have cover: "G.vol X \<le> (\<Sum>(K,k)\<leftarrow>deep_children X (path_plan ?cs X d). G.vol K)"
    using divider.padded_mass[OF deep_plan_padded[OF grid_wide_plan(1)[OF X inv M e]] X]
    by (simp only: map_map comp_def case_prod_unfold)
  have split: "(\<Sum>(K,k)\<leftarrow>deep_children X (path_plan ?cs X d). G.vol K) =
        G.vol ?R + (\<Sum>K\<leftarrow>grid_pads X e. G.vol K)"
    using wide_pad_sum[where select=read_cut and cs="?cs" and A=X and d=d and f=G.vol]
    unfolding cut_path_result(2)[OF path] .
  show "G.vol X \<le> (\<Sum>(K,k)\<leftarrow>grid_requests X e. G.vol K)"
    unfolding sum[where f="\<lambda>K k. G.vol K"]
    by (rule order_trans[OF cover[unfolded split] add_le_mono1[OF inner_mass]])
  have Xne: "X \<noteq> {}" using M by (auto simp: G.vol_def)
  have rest: "batch_phi ?R \<le> batch_v ?R * batch_density X"
    by (rule thin_pad_potential[OF _ _ G.log_vol_le[OF X Xne] order_refl G.vol_mono[OF RX X]])
      (use diam G.L_pos in simp_all)
  have price: "batch_v X * batch_density X = batch_phi X" by (simp add: density_def Phi_def mult_ac)
  note paid = conjunct2[OF conjunct2[OF conjunct2[OF grid_path_payments[OF X M subset_refl path]]]]
  show "(\<Sum>(K,k)\<leftarrow>grid_requests X e. Phi (real L) (batch_v K) (real k)) \<le> batch_phi X"
    unfolding sum[where f="\<lambda>K k. Phi (real L) (batch_v K) (real k)"]
    using paid[unfolded price] rest inner(4) by linarith
qed

end

end
