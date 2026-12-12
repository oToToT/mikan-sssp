section \<open>Combining the two pairs of merges\<close>
theory Batch_Merges
  imports Batch_Seed_Bill
begin

definition merge_units where
  "merge_units G N M P Z = N*(2*M+P)+N*G*(2*P+Z::real)"

lemma priced_merge:
  fixes n g :: nat and cost P Z M P' Z' M' :: real
  assumes n: "0 < n" and g: "0 < g"
    and bill: "cost \<le> real (Suc (128*(4*g*n)))*(2*P+Z) + real (Suc (512*n))*(2*M+P)"
    and pos: "0 \<le> P'" "0 \<le> Z'" "0 \<le> M'"
    and larger: "P \<le> P'" "Z \<le> Z'" "M \<le> M'"
  shows "cost \<le> 513 * merge_units (real g) (real n) M' P' Z'"
proof -
  have one: "1 \<le> g*n" using n g by simp
  have "real (Suc (128*(4*g*n))) \<le> real (513*g*n)"
    using one by (simp only: of_nat_le_iff; simp add: algebra_simps; arith)
  then have i: "real (Suc (128*(4*g*n))) \<le> 513*real n*real g" by (simp add: mult_ac)
  have "real (Suc (512*n)) \<le> real (513*n)" using n by (simp only: of_nat_le_iff; arith)
  then have o': "real (Suc (512*n)) \<le> 513*real n" by simp
  have "cost \<le> real (Suc (128*(4*g*n)))*(2*P'+Z') + real (Suc (512*n))*(2*M'+P')"
    by (rule order_trans[OF bill], intro add_mono mult_left_mono) (use larger in linarith)+
  then show ?thesis unfolding merge_units_def
    by (rule merge_work_from_round_limits[OF _ i o' pos])
qed

lemma combine_merge_units:
  fixes A B g n h j m r y x p z :: real
  assumes wide: "B \<le> 513 * merge_units g j m p z"
    and other: "A \<le> 513 * merge_units g n r y x + 513 * merge_units g h m p z"
    and nn: "0 \<le> h" "0 \<le> j" "0 \<le> m"
  shows "A+B \<le> 513 * batch_merge_units n (j+h) g m r y x p z"
proof -
  have "A+B \<le> 513 * merge_units g n r y x + 513 * merge_units g h m p z + 513 * merge_units g j m p z"
    by (rule add_mono[OF other wide])
  also have "\<dots> \<le> 513 * batch_merge_units n (j+h) g m r y x p z"
    using mult_nonneg_nonneg[OF nn(1,3)] mult_nonneg_nonneg[OF nn(2,3)]
    by (simp only: merge_units_def batch_merge_units_def algebra_simps; linarith)
  finally show ?thesis .
qed

context band_csr
begin

abbreviation "batch_credit X e \<equiv> node_credit (G.vol X) d G.vol (batch_requests X e)"
abbreviation "inner_credit X e \<equiv> node_credit (G.vol X) d G.vol (inner_requests X e)"
abbreviation "batch_merges X e \<equiv> merge_bill G.vol (batch_inner X e) + merge_bill G.vol (batch_wide X e)"

lemma credit_parts:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d"
  shows "batch_credit X e = inner_credit X e + wide_credit X e"
    "0 \<le> inner_credit X e" "0 \<le> wide_credit X e"
proof -
  show "batch_credit X e = inner_credit X e + wide_credit X e" by (rule batch_request_sum[OF assms])
  note inner = batch_inner_post(3)[OF assms]
  have nn: "0 \<le> size_diameter_credit (batch_v X) (real d) (batch_v K) (real k)"
    if mem: "(K,k) \<in> set (inner_requests X e)" for K k
  proof -
    have data: "K \<subseteq> X" "1 \<le> k" "k \<le> d" using bspec[OF inner mem] by simp_all
    have "real 0 * batch_v K \<le> size_diameter_credit (batch_v X) (real d) (batch_v K) (real k)"
      by (rule stage_credit[where j=0]) (use G.vol_mono[OF data(1) X] data in auto)
    then show ?thesis by simp
  qed
  show "0 \<le> inner_credit X e"
    by (rule sum_list_nonneg) (auto split: prod.splits intro: nn)
  note path = batch_output(1)[OF X inv M e]
  have sub: "K \<subseteq> X" if "K \<in> set (batch_pads X e)" for K
    using bspec[OF conjunct1[OF path_payments[OF X M subset_refl path]] that] by blast
  show "0 \<le> wide_credit X e"
    by (rule sum_list_nonneg) (auto intro: B.credit_nonneg[OF sub X])
qed

end


context band_csr
begin

abbreviation "accepted_mass X e \<equiv> (if batch_end X e = None then batch_v (batch_rest X e) else 0)"

lemma accepted_price:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d" and cap: "2^e \<le> L"
  shows "real ((2::nat)^e) * accepted_mass X e \<le> 4*batch_credit X e + batch_v X"
proof -
  let ?R = "batch_rest X e"
  note cr = credit_parts[OF X inv M e scale]
  show ?thesis
  proof (cases "batch_end X e")
    case None
    have a: "accepts X e ?R" using batch_output(2)[OF X inv M e] unfolding None option.case .
    have eq: "inner_requests X e = batch_kids X (2^e) ?R"
      by (simp only: batch_inner_def None option.case residual_band_node_def deep_band_node_def band_node.sel)
    have le: "inner_credit X e \<le> batch_credit X e" unfolding cr(1) using cr(3) by simp
    show ?thesis unfolding if_P[OF None]
      by (rule order_trans[OF tolerate_frontier[OF X inv batch_wide_plan(2)[OF X inv M e] cap a]
          add_right_mono[OF mult_left_mono[OF le[unfolded eq]]]]) simp
  next
    case (Some T)
    show ?thesis using cr(2,3) by (simp add: Some cr(1))
  qed
qed

end


context band_csr
begin

theorem batch_merges_bill:
  fixes C :: real and e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and scale: "16*D \<le> d" and b: "6 \<le> b"
  defines "C \<equiv> batch_credit X e"
  shows "real (batch_merges X e) \<le>
    513 * batch_merge_units (real B.bN) (real (batch_count e + B.bH)) (real B.bG)
      (batch_v X) (accepted_mass X e) (real B.bG*C/(4*real L)) (C/(9*real L))
      (real B.bG*C/(6*real L)) (C/(12*real L))"
proof -
  let ?R = "batch_rest X e"
  let ?G = "real B.bG" and ?J = "batch_count e" and ?N = "B.bN" and ?H = "B.bH"
  let ?Y = "?G*C/(4*real L)" and ?Z = "C/(9*real L)"
  let ?P = "?G*C/(6*real L)" and ?Q = "C/(12*real L)"
  let ?r = "merge_units ?G (real ?N) (accepted_mass X e) ?Y ?Z"
  let ?h = "merge_units ?G (real ?H) (batch_v X) ?P ?Q"
  note cp = credit_parts[OF X inv M e scale]
  have ci: "inner_credit X e \<le> C" and cw: "wide_credit X e \<le> C" and pos: "0 \<le> C"
    unfolding C_def cp(1) using cp(2,3) by linarith+
  have nn: "0 \<le> ?Y" "0 \<le> ?Z" "0 \<le> ?P" "0 \<le> ?Q" using pos by simp_all
  have j: "0 < ?J" by (simp add: capped_count_def)
  have lim: "inner_limit (batch_wide X e) = 128*(4*B.bG*?J)" "outer_limit (batch_wide X e) = 512*?J"
    by (simp_all add: batch_wide_def deep_band_node_def)
  have wide: "real (merge_bill G.vol (batch_wide X e)) \<le> 513 * merge_units ?G (real ?J) (batch_v X) ?P ?Q"
    by (rule priced_merge[OF j B.params_pos(1) batch_wide_bill[OF X inv M e, unfolded lim] nn(3,4)])
       (simp, rule divide_right_mono[OF mult_left_mono[OF cw]], simp_all,
        rule divide_right_mono[OF cw], simp)
  have RX: "?R \<subseteq> X" by (rule batch_wide_plan(2)[OF X inv M e])
  have bill: "real (merge_bill G.vol (batch_inner X e)) \<le> 513*?r + 513*?h"
  proof (cases "batch_end X e")
    case None
    let ?node = "residual_band_node X (2^e) ?R"
    have ri: "call_inv E c ?R d" by (rule call_inv_mono[OF inv RX G.finite_sub[OF X] order_refl])
    have h: "B.bH \<le> B.bN" by (rule B.residual_grid_order[OF b])
    have hs: "B.hS \<le> B.bS" unfolding B.hS_def B.bS_def by (rule mult_le_mono2[OF h])
    have lim: "inner_limit ?node = 128*(4*B.bG*?N)" "outer_limit ?node = 512*?N"
      by (simp_all only: residual_band_node_def deep_band_node_def band_node.sel max_absorb1[OF h]
          max_absorb1[OF hs, unfolded B.bS_def] B.bS_def)
    have nd: "batch_inner X e = ?node" by (simp add: batch_inner_def None)
    have price: "real (merge_bill G.vol ?node) \<le> 513*?r"
      unfolding if_P[OF None]
      by (rule priced_merge[OF B.params_pos(2,1) residual_band_bill[where depth_bits="2^e", OF X RX ri,
          unfolded lim] nn(1,2)]) (simp, rule divide_right_mono[OF mult_left_mono[OF ci[unfolded nd]]], simp_all,
          rule divide_right_mono[OF ci[unfolded nd]], simp)
    have "0 \<le> 513*?h" unfolding merge_units_def by (intro mult_nonneg_nonneg add_nonneg_nonneg nn; simp)
    then show ?thesis unfolding nd using price by linarith
  next
    case (Some T)
    have heavy: "heavy_seed X ?R T" using batch_output(2)[OF X inv M e] unfolding Some option.case .
    have le: "batch_v ?R \<le> batch_v X" using G.vol_mono[OF RX X] by simp
    have mass: "batch_v X \<le> 8*C" unfolding C_def
      by (rule B.kids_credit[OF X batch_kids_ok[OF X inv M e scale]])
    have price: "real (merge_bill G.vol (seed_node ?R T)) \<le> 513*?h"
      by (rule priced_merge[OF B.params_pos(4,1) seed_node_bill[OF X RX heavy order_trans[OF le mass]]
          nn(3,4) _ order_refl order_refl le]) simp
    have "0 \<le> 513*?r" unfolding merge_units_def by (intro mult_nonneg_nonneg add_nonneg_nonneg nn; simp add: Some)
    then show ?thesis using price by (simp only: batch_inner_def Some option.case; linarith)
  qed
  show ?thesis unfolding of_nat_add by (rule combine_merge_units[OF wide bill]) simp_all
qed

end

end
