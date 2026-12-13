section \<open>A local division with stopping parameter one\<close>
theory Small_Grid
  imports "Mikan_Batch_Grids.Grid_Work"
begin

context grid_csr
begin

abbreviation "small_node X \<equiv> cap_node X 1 X"

lemma small_kids:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "B.kids_ok X (node_kids (small_node X))"
proof -
  have each: "grid_child X K k" if mem: "(K,k) \<in> set (node_kids (small_node X))" for K k
    by (rule grid_mixed_child[where e=0, OF X inv subset_refl]) (simp only: power_0 mem)
  have ks: "\<forall>(K,k)\<in>set (node_kids (small_node X)). K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d \<and>
      (8*G.vol K \<le> 7*G.vol X \<or> 2*k \<le> d) \<and> call_inv E c K k"
    using each by force
  have cover: "G.vol X \<le> (\<Sum>(K,k)\<leftarrow>node_kids (small_node X). G.vol K)"
    by (rule lawful_covers[OF X cap_node_lawful[OF X inv]])
  have phi: "(\<Sum>(K,k)\<leftarrow>node_kids (small_node X). Phi L (G.vol K) k) \<le> Phi L (G.vol X) d"
    by (rule cap_node_conservation[OF X inv])
  show ?thesis by (rule conjI[OF ks], rule conjI[OF cover], use phi in \<open>simp only: case_prod_unfold map_map comp_def fst_conv snd_conv\<close>)
qed

definition small_bill where
  "small_bill X = merge_bill G.vol (small_node X)
    + 2*b*(grid_division_searches X 1 X + Gr.tn * G.vol X)"

theorem small_node_price:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  defines "C \<equiv> node_credit (G.vol X) d G.vol (node_kids (small_node X))"
  shows "real (small_bill X) + 17 * real (G.vol X) \<le> 2^25 * real L * C"
proof -
  let ?N = "Gr.N0" and ?g = "real Gr.G0" and ?M = "real (G.vol X)"
  let ?Y = "?g*C/(4*real L)" and ?Z = "C/(9*real L)"
  let ?u = "merge_units ?g (real ?N) ?M ?Y ?Z"
  have mass: "?M \<le> 8*C" unfolding C_def by (rule B.kids_credit[OF X small_kids[OF X inv]])
  have pos: "0 \<le> C" using mass by linarith
  have lim: "inner_limit (small_node X) = 128*(4*Gr.G0*?N)" "outer_limit (small_node X) = 512*?N"
    by (simp_all add: cap_node_def deep_band_node_def)
  have pp: "0 \<le> ?Y" "0 \<le> ?Z" using pos by simp_all
  have price: "real (merge_bill G.vol (small_node X)) \<le> 513*?u"
    unfolding C_def
    by (rule priced_merge[OF grid_counts_pos(1,2) cap_node_bill[where depth_bits=1, OF X subset_refl inv,
      unfolded lim] pp[unfolded C_def] _ order_refl order_refl order_refl]) simp
  have l: "0 < real L" using B.params_pos(6) by simp
  have width: "Gr.G0^2 \<le> L" unfolding L_band
    by (simp add: power_mult[symmetric] power_increasing)
  have ok: "1 * ?g^2 \<le> real L" using of_nat_mono[OF width, where 'a=real] by simp
  have paid: "1 * ?u \<le> 25 * real ?N * C"
  proof (rule grid_merge_payment[OF l _ _ pos _ _ order_refl order_refl ok])
    show "1 \<le> ?g" by simp
    show "0 \<le> real ?N" by simp
    show "(0::real) < 1" by simp
    show "1 * ?M \<le> 12 * C" using mass pos by linarith
  qed
  have count: "real ?N * C \<le> 384 * real L * C"
    by (rule mult_right_mono[OF _ pos]) (use of_nat_mono[OF Gr.local_count, where 'a=real] in \<open>simp add: L_band\<close>)
  have mm: "real (merge_bill G.vol (small_node X)) \<le> 513 * 25 * 384 * real L * C"
    using price paid count by linarith
  have t: "max 1 Gr.tn = Gr.tn" by simp
  have q: "real (grid_division_searches X 1 X + Gr.tn * G.vol X) \<le> 540 * real Gr.tn * ?M"
    using cap_tree_allowance[where depth_bits=1, OF X inv subset_refl]
    unfolding grid_division_searches_def t
    by (simp only: of_nat_add of_nat_mult of_nat_numeral mult.assoc;
        use mult_nonneg_nonneg[of "real Gr.tn" ?M] in \<open>simp; linarith\<close>)
  have p: "real b * real (grid_division_searches X 1 X + Gr.tn * G.vol X) \<le> real L * (540 * (8*C))"
  proof -
    have fit: "real b * real Gr.tn \<le> real L"
      using of_nat_mono[OF Gr.rate_bounds(4), where 'a=real] by (simp add: L_band)
    have "real b * real (grid_division_searches X 1 X + Gr.tn * G.vol X) \<le>
        real b * (540 * real Gr.tn * ?M)" by (rule mult_left_mono[OF q]) simp
    also have "\<dots> = real b * real Gr.tn * (540 * ?M)" by algebra
    also have "\<dots> \<le> real L * (540 * (8*C))"
      by (rule mult_mono[OF fit mult_left_mono[OF mass]]) simp_all
    finally show ?thesis .
  qed
  have ml: "?M \<le> real L * (8*C)"
    using mult_right_mono[of 1 "real L" "8*C"] B.params_pos(6) pos mass by (simp; linarith)
  show ?thesis using mm ml p pos l mult_nonneg_nonneg[OF less_imp_le[OF l] pos]
    unfolding small_bill_def of_nat_add of_nat_mult of_nat_numeral by (simp add: power_numeral; linarith)
qed

end

end
