section \<open>Credit and conservation for the combined list of requests\<close>
theory Batch_Kids
  imports Batch_Shape Batch_Charges
begin

context band_csr
begin

abbreviation "batch_requests X e \<equiv> deep_requests (batch_shape X e)"
abbreviation "inner_requests X e \<equiv> node_kids (batch_inner X e)"

lemma batch_request_sum:
  fixes f :: "nat set \<Rightarrow> nat \<Rightarrow> 'a::comm_monoid_add"
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d"
  shows "(\<Sum>(K,k)\<leftarrow>batch_requests X e. f K k) =
      (\<Sum>(K,k)\<leftarrow>inner_requests X e. f K k) + (\<Sum>K\<leftarrow>batch_pads X e. f K d)"
proof -
  let ?R = "batch_rest X e" and ?cs = "batch_cuts X e"
  let ?ks = "deep_children X (path_plan ?cs X d)"
  let ?ft = "\<lambda>K. if K = ?R then 0 else f K d"
  note path = batch_output(1)[OF X inv M e]
  have eq: "snd x = d" if "x \<in> set ?ks" for x
    using that unfolding path_requests[OF path] by auto
  have ne: "K \<noteq> ?R" if "K \<in> set (batch_pads X e)" for K
    using bspec[OF conjunct1[OF path_payments[OF X M subset_refl path]] that] by blast
  have "(\<Sum>(K,k)\<leftarrow>filter (\<lambda>x. fst x \<noteq> ?R) ?ks. f K k) = (\<Sum>x\<leftarrow>filter (\<lambda>x. fst x \<noteq> ?R) ?ks. ?ft (fst x))"
    by (rule arg_cong[where f=sum_list], rule map_cong[OF refl]) (use eq in \<open>auto simp: case_prod_unfold\<close>)
  also have "\<dots> = (\<Sum>x\<leftarrow>?ks. ?ft (fst x))" by (rule sum_list_map_filter) simp
  also have "\<dots> = (\<Sum>K\<leftarrow>batch_pads X e. ?ft K)"
    using wide_pad_sum[where select=read_cut and cs="?cs" and A=X and d=d and f="?ft"]
    unfolding case_prod_unfold cut_path_result(2)[OF path] by simp
  also have "\<dots> = (\<Sum>K\<leftarrow>batch_pads X e. f K d)"
    by (rule arg_cong[where f=sum_list], rule map_cong[OF refl]) (use ne in simp)
  finally show ?thesis
    by (simp only: batch_shape_def deep_requests.simps batch_wide_def deep_band_node_def
      band_node.sel batch_inner_post(1)[OF assms] map_append sum_list_append)
qed

lemma lawful_covers:
  assumes P: "P \<subseteq> V" and dom: "node_domain nd = P" and law: "band_lawful E c d nd"
  shows "G.vol P \<le> (\<Sum>(K,k)\<leftarrow>node_kids nd. G.vol K)"
proof -
  have ref: "\<exists>t. padded_refinement E c t P (map fst (node_kids nd))"
    using dom law by (cases nd) (auto simp: band_lawful_def)
  then obtain t where pad: "padded_refinement E c t P (map fst (node_kids nd))" by blast
  show ?thesis using divider.padded_mass[OF pad P] by (simp only: map_map comp_def case_prod_unfold)
qed

theorem batch_kids_ok:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d"
  shows "B.kids_ok X (batch_requests X e)"
proof (intro conjI)
  let ?R = "batch_rest X e" and ?cs = "batch_cuts X e"
  note inner = batch_inner_post[OF assms]
  note path = batch_output(1)[OF X inv M e]
  note sum = batch_request_sum[OF assms]
  have RX: "?R \<subseteq> X" by (rule cut_path_result(1)[OF path])
  have RV: "?R \<subseteq> V" using RX X by blast
  show "\<forall>(K,k)\<in>set (batch_requests X e). K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d \<and>
      (8*G.vol K \<le> 7*G.vol X \<or> 2*k \<le> d) \<and> call_inv E c K k"
    using batch_requests_post[OF assms] by force
  have inner_mass: "G.vol ?R \<le> (\<Sum>(K,k)\<leftarrow>inner_requests X e. G.vol K)"
    by (rule lawful_covers[OF RV inner(1,2)])
  have cover: "G.vol X \<le> (\<Sum>(K,k)\<leftarrow>deep_children X (path_plan ?cs X d). G.vol K)"
    using divider.padded_mass[OF deep_plan_padded[OF batch_wide_plan(1)[OF X inv M e]] X]
    by (simp only: map_map comp_def case_prod_unfold)
  have split: "(\<Sum>(K,k)\<leftarrow>deep_children X (path_plan ?cs X d). G.vol K) =
        G.vol ?R + (\<Sum>K\<leftarrow>batch_pads X e. G.vol K)"
    using wide_pad_sum[where select=read_cut and cs="?cs" and A=X and d=d and f=G.vol]
    unfolding cut_path_result(2)[OF path] .
  show "G.vol X \<le> (\<Sum>(K,k)\<leftarrow>batch_requests X e. G.vol K)"
    unfolding sum[where f="\<lambda>K k. G.vol K"]
    by (rule order_trans[OF cover[unfolded split] add_le_mono1[OF inner_mass]])
  have Xne: "X \<noteq> {}" using M by (auto simp: G.vol_def)
  have rest: "batch_phi ?R \<le> batch_v ?R * batch_density X"
    by (rule thin_pad_potential[OF _ _ G.log_vol_le[OF X Xne] order_refl G.vol_mono[OF RX X]])
      (use diam G.L_pos in simp_all)
  have price: "batch_v X * batch_density X = batch_phi X" by (simp add: density_def Phi_def mult_ac)
  note paid = conjunct2[OF conjunct2[OF conjunct2[OF path_payments[OF X M subset_refl path]]]]
  show "(\<Sum>(K,k)\<leftarrow>batch_requests X e. Phi (real L) (batch_v K) (real k)) \<le> batch_phi X"
    unfolding sum[where f="\<lambda>K k. Phi (real L) (batch_v K) (real k)"]
    using paid[unfolded price] rest inner(4) by linarith
qed

end

end
