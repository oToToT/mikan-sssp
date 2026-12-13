section \<open>Pricing the two pairs of merges on different grids\<close>
theory Grid_Work
  imports Grid_Shape
begin

context grid_csr
begin

theorem cap_node_bill:
  fixes depth_bits :: nat and nd :: band_node
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and inv: "call_inv E c P d"
  defines "nd \<equiv> cap_node X depth_bits P"
    and "C \<equiv> node_credit (G.vol X) d G.vol (node_kids nd)"
  shows "real (merge_bill G.vol nd) \<le>
    real (Suc (inner_limit nd))*(2*(real Gr.G0*C/(4*real L))+C/(9*real L)) +
    real (Suc (outer_limit nd))*(2*real (G.vol P)+real Gr.G0*C/(4*real L))"
proof -
  let ?plan = "cap_flat X depth_bits (8*depth_bits) P"
  let ?w = "cap_peel"
  have PV: "P \<subseteq> V" by (rule subset_trans[OF P X])
  have plan: "deep_plan_ok E c (cap_skin) P ?plan"
    using cap_flat_post[OF PV inv, where X=X and depth_bits=depth_bits and k="8*depth_bits"] by blast
  have kids: "node_kids nd = deep_children P ?plan" by (simp add: nd_def cap_node_def deep_band_node_def)
  note pays = cap_frontier_payment[where X=X and depth_bits=depth_bits and k="8*depth_bits", OF X P inv]
  have peel: "real (B.peel_mass ?w P ?plan) \<le> real Gr.G0*C/(4*real L)"
    and pad: "(\<Sum>x\<leftarrow>deep_children P ?plan. real (G.vol (fst x)))-real (G.vol P) \<le> C/(9*real L)"
    using pays unfolding C_def kids by simp_all
  have inner: "inner_limit nd = 128 * cap_shells" and outer: "outer_limit nd = 512 * Gr.N0"
    by (simp_all add: nd_def cap_node_def deep_band_node_def)
  show ?thesis
    apply (subst inner, subst outer)
    unfolding nd_def cap_node_def by (rule B.deep_merge_bill_real_bound[OF PV plan peel pad])
qed

abbreviation "grid_credit X e \<equiv> node_credit (G.vol X) d G.vol (grid_requests X e)"
abbreviation "grid_inner_credit X e \<equiv> node_credit (G.vol X) d G.vol (grid_inner_requests X e)"
abbreviation "grid_merges X e \<equiv> merge_bill G.vol (grid_inner X e) + merge_bill G.vol (grid_wide X e)"

lemma grid_credit_parts:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  shows "grid_credit X e = grid_inner_credit X e + grid_wide_credit X e"
    "0 \<le> grid_inner_credit X e" "0 \<le> grid_wide_credit X e"
proof -
  show "grid_credit X e = grid_inner_credit X e + grid_wide_credit X e" by (rule grid_request_sum[OF assms])
  note inner = grid_inner_post(3)[OF assms]
  have nn: "0 \<le> size_diameter_credit (batch_v X) (real d) (batch_v K) (real k)"
    if mem: "(K,k) \<in> set (grid_inner_requests X e)" for K k
  proof -
    have data: "K \<subseteq> X" "1 \<le> k" "k \<le> d" using bspec[OF inner mem] by simp_all
    have "real 0 * batch_v K \<le> size_diameter_credit (batch_v X) (real d) (batch_v K) (real k)"
      by (rule stage_credit[where j=0]) (use G.vol_mono[OF data(1) X] data in auto)
    then show ?thesis by simp
  qed
  show "0 \<le> grid_inner_credit X e"
    by (rule sum_list_nonneg) (auto split: prod.splits intro: nn)
  note path = grid_output(1)[OF X inv M e]
  have sub: "K \<subseteq> X" if "K \<in> set (grid_pads X e)" for K
    using bspec[OF conjunct1[OF grid_path_payments[OF X M subset_refl path]] that] by blast
  show "0 \<le> grid_wide_credit X e"
    by (rule sum_list_nonneg) (auto intro: B.credit_nonneg[OF sub X])
qed

abbreviation "grid_accepted_mass X e \<equiv> (if grid_end X e = None then batch_v (grid_rest X e) else 0)"

lemma grid_accepted_price:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and cap: "2^e \<le> L"
  shows "real ((2::nat)^e) * grid_accepted_mass X e \<le> 4*grid_credit X e + batch_v X"
proof -
  let ?R = "grid_rest X e"
  note cr = grid_credit_parts[OF X inv M e]
  show ?thesis
  proof (cases "grid_end X e")
    case None
    have a: "grid_accepts X e ?R" using grid_output(2)[OF X inv M e] unfolding None option.case .
    have eq: "grid_inner_requests X e = grid_kids X (2^e) ?R"
      by (simp only: grid_inner_def None option.case cap_node_def deep_band_node_def band_node.sel)
    have le: "grid_inner_credit X e \<le> grid_credit X e" unfolding cr(1) using cr(3) by simp
    show ?thesis unfolding if_P[OF None]
      by (rule order_trans[OF grid_tolerate_frontier[OF X inv grid_wide_plan(2)[OF X inv M e] cap a]
          add_right_mono[OF mult_left_mono[OF le[unfolded eq]]]]) simp
  next
    case (Some T)
    show ?thesis using cr(2,3) by (simp add: Some cr(1))
  qed
qed

theorem grid_merges_bill:
  fixes C :: real and e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  defines "C \<equiv> grid_credit X e"
  shows "real (grid_merges X e) \<le>
    513 * (merge_units (real Gr.G0) (real Gr.N0) (grid_accepted_mass X e)
       (real Gr.G0*C/(4*real L)) (C/(9*real L)) +
       merge_units (real Gr.G1) (real (grid_count e + Gr.H1)) (batch_v X)
       (real Gr.G1*C/(6*real L)) (C/(12*real L)))"
proof -
  let ?R = "grid_rest X e"
  let ?G = "real Gr.G1" and ?J = "grid_count e" and ?N = "Gr.N0" and ?H = "Gr.H1"
  let ?Y = "real Gr.G0*C/(4*real L)" and ?Z = "C/(9*real L)"
  let ?P = "?G*C/(6*real L)" and ?Q = "C/(12*real L)"
  let ?r = "merge_units (real Gr.G0) (real ?N) (grid_accepted_mass X e) ?Y ?Z"
  let ?h = "merge_units ?G (real ?H) (batch_v X) ?P ?Q"
  note cp = grid_credit_parts[OF X inv M e]
  have ci: "grid_inner_credit X e \<le> C" and cw: "grid_wide_credit X e \<le> C" and pos: "0 \<le> C"
    unfolding C_def cp(1) using cp(2,3) by linarith+
  have nn: "0 \<le> ?Y" "0 \<le> ?Z" "0 \<le> ?P" "0 \<le> ?Q" using pos by simp_all
  have j: "0 < ?J" by (simp add: capped_count_def)
  have lim: "inner_limit (grid_wide X e) = 128*(4*Gr.G1*?J)" "outer_limit (grid_wide X e) = 512*?J"
    by (simp_all add: grid_wide_def deep_band_node_def)
  have wide: "real (merge_bill G.vol (grid_wide X e)) \<le> 513 * merge_units ?G (real ?J) (batch_v X) ?P ?Q"
    by (rule priced_merge[OF j grid_counts_pos(3) grid_wide_bill[OF X inv M e, unfolded lim] nn(3,4)])
       (simp, rule divide_right_mono[OF mult_left_mono[OF cw]], simp_all,
        rule divide_right_mono[OF cw], simp)
  have RX: "?R \<subseteq> X" by (rule grid_wide_plan(2)[OF X inv M e])
  have bill: "real (merge_bill G.vol (grid_inner X e)) \<le> 513*?r + 513*?h"
  proof (cases "grid_end X e")
    case None
    let ?node = "cap_node X (2^e) ?R"
    have ri: "call_inv E c ?R d" by (rule call_inv_mono[OF inv RX G.finite_sub[OF X] order_refl])
    have lim: "inner_limit ?node = 128*(4*Gr.G0*?N)" "outer_limit ?node = 512*?N"
      by (simp_all add: cap_node_def deep_band_node_def)
    have nd: "grid_inner X e = ?node" by (simp add: grid_inner_def None)
    have price: "real (merge_bill G.vol ?node) \<le> 513*?r"
      unfolding if_P[OF None]
      by (rule priced_merge[OF grid_counts_pos(1,2) cap_node_bill[where depth_bits="2^e", OF X RX ri,
          unfolded lim] nn(1,2)]) (simp, rule divide_right_mono[OF mult_left_mono[OF ci[unfolded nd]]], simp_all,
          rule divide_right_mono[OF ci[unfolded nd]], simp)
    have "0 \<le> 513*?h" unfolding merge_units_def by (intro mult_nonneg_nonneg add_nonneg_nonneg nn; simp)
    then show ?thesis unfolding nd using price by linarith
  next
    case (Some T)
    have heavy: "heavy_seed X ?R T" using grid_output(2)[OF X inv M e] unfolding Some option.case .
    have le: "batch_v ?R \<le> batch_v X" using G.vol_mono[OF RX X] by simp
    have mass: "batch_v X \<le> 8*C" unfolding C_def
      by (rule B.kids_credit[OF X grid_kids_ok[OF X inv M e]])
    have price: "real (merge_bill G.vol (Wide.thin_node ?R T)) \<le> 513*?h"
      by (rule priced_merge[OF grid_counts_pos(4,3)
          Wide.thin_node_bill[OF subset_trans[OF RX X] grid_heavy[OF X RX heavy] order_trans[OF le mass]]
          nn(3,4) _ order_refl order_refl le]) simp
    have "0 \<le> 513*?r" unfolding merge_units_def by (intro mult_nonneg_nonneg add_nonneg_nonneg nn; simp add: Some)
    then show ?thesis using price by (simp only: grid_inner_def Some option.case; linarith)
  qed
  have eq: "merge_units ?G (real (?J+?H)) (batch_v X) ?P ?Q =
      ?h + merge_units ?G (real ?J) (batch_v X) ?P ?Q"
    by (simp only: of_nat_add merge_units_def algebra_simps)
  show ?thesis unfolding of_nat_add[of "merge_bill G.vol (grid_inner X e)"] eq
    using wide bill by (simp only: distrib_left; linarith)
qed

end

subsection \<open>Search and merge charges of the computed split\<close>

context grid_csr
begin

abbreviation "grid_division_work X e \<equiv>
    sum_list (map (grid_division_searches X (2^e)) (grid_pass_list X e))"

text \<open>The merge terms use the actual plans. The search term prices
the allowed volume of all divisions and reserves a linear allowance
for the wide searches and preliminary passes. Turning these charges
into an instruction count requires a timed refinement of the searches.\<close>

definition grid_work where
  "grid_work X e = real (grid_merges X e) +
     2 * real b * (real (grid_division_work X e) + 32*batch_v X)"

theorem grid_work_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "grid_work X Gr.e \<le> 25283682 * real b * real Gr.G1 * grid_credit X Gr.e"
proof -
  let ?C = "grid_credit X Gr.e"
  let ?R = "grid_accepted_mass X Gr.e"
  let ?D = "real (grid_division_work X Gr.e)"
  have e: "2 \<le> Gr.tau" using Gr.depth(2) by arith
  have cap: "Gr.tau \<le> L" unfolding L_band by (rule Gr.depth(3))
  have nn: "0 \<le> batch_v X" by simp
  have size: "batch_v X \<le> 8*?C" by (rule B.kids_credit[OF X grid_kids_ok[OF X inv M e]])
  have tol: "real Gr.tau * ?R \<le> 4*?C + batch_v X" by (rule grid_accepted_price[OF X inv M e cap])
  have spent: "?D \<le> 4*128*(8*real Gr.tau)*(143/128)*batch_v X"
  proof -
    have "?D \<le> 4 * real 60 * real (8*Gr.tau) * (143/128) * batch_v X"
      by (rule grid_divisions(4)[OF X inv])
    also have "\<dots> \<le> 4*128*(8*real Gr.tau)*(143/128)*batch_v X"
      by (simp only: of_nat_mult of_nat_numeral; intro mult_right_mono; simp)
    finally show ?thesis .
  qed
  have count: "grid_count Gr.e = Gr.J1" by (simp only: L_band)
  note merges = grid_merges_bill[OF X inv M e, unfolded count]
  show ?thesis unfolding grid_work_def
    by (rule order_trans[OF add_right_mono[OF merges] Gr.grid_call_price[OF nn size tol _ _ _ _ spent]])
       (simp_all only: L_band order_refl)
qed

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms grid_csr.grid_shape_post grid_csr.grid_work_bound})
  then () else error "Unexpected oracle in the two-grid split"
\<close>

end
