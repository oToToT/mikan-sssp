section \<open>Charges for actual recursive calls over CSR rows\<close>
theory Batch_Rows_Bill
  imports Batch_Node
begin

context word_rows
begin

definition batch_node_bill where
  "batch_node_bill c X d = band_csr.batch_work masses bandL N st to eid (costs c)
    edges c (d div 32) d (\<lambda>_ h. h) bandb X (batch_exponent bandb)"

definition batch_call_work where
  "batch_call_work c s = (if children s \<noteq> [] then batch_node_bill c (piece s) (dpar s)
    else if batch_enabled (piece s) then 17*real (region_mass (piece s))
    else (7*2^25)*real batch_tau*real bandL*real (region_mass (piece s)))"

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma batch_fallback_trace_paid:
  assumes b: "6 \<le> bandb" and small: "\<not> batch_enabled X"
    and X: "X \<subseteq> V" "X \<noteq> {}" and inc: "call_inv edges c X inc" "1 \<le> inc"
  shows "tsum (call_work c) (snd (band_trace c k X inc)) \<le>
    batch_call_work c (Call X (min inc (4*card X)) [])"
proof -
  have actual: "tsum (call_work c) (band_calls c k X inc) \<le>
      (7*2^25)*real batch_tau*real bandL*real (region_mass X)"
    by (rule batch_fallback_bill[where c=c, OF _ b small X inc]) (rule low)
  have eq: "tsum (call_work c) (snd (band_trace c k X inc)) = tsum (call_work c) (band_calls c k X inc)"
    by (rule band_trace_bill[where c=c, OF _ X(1) inc(2,1)]) (rule low)
  show ?thesis unfolding eq batch_call_work_def using actual small by (simp del: of_nat_sum)
qed

lemma batch_node_facts:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d \<le> 4*card X" and active: "batch_enabled X"
  defines "ks \<equiv> deep_requests (batch_shape_at c X d)"
  shows "batch_node_bill c X d \<le>
      5441680*real bandL/(real bandb*real batch_tau)*node_credit (region_mass X) d region_mass ks"
    "\<forall>(K,k)\<in>set ks. K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d"
    "region_mass X \<le> (\<Sum>(K,k)\<leftarrow>ks. region_mass K)"
    "(\<Sum>(K,k)\<leftarrow>ks. Phi (real bandL) (real (region_mass K)) (real k)) \<le> Phi (real bandL) (real (region_mass X)) (real d)"
    "real (region_mass X) \<le> 8 * node_credit (region_mass X) d region_mass ks"
proof -
  have "card X \<le> N" using card_mono[OF _ X(1)] by simp
  then have dn: "d \<le> 4*N" using d(2) by linarith
  have csr: "csr_regions V masses bandL N st to eid (costs c) edges c d (\<lambda>_ h. h)"
    by (rule band_search_context[OF low d(1) dn])
  interpret B: band_csr V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h" bandb
    by (rule band_csr.intro[OF csr], rule band_csr_axioms.intro)
      (simp_all add: band_levels_def band_bits_def deep_division_grid)
  note shape = batch_shape_at_def[of c X d]
  have vol: "recursion.vol ((!) masses) = region_mass"
    by (simp add: recursion.vol_def[OF band_recursion, abs_def])
  have b: "6 \<le> bandb" using active unfolding batch_enabled_def by simp
  have M: "0 < B.G.vol X" using B.G.vol_pos[OF X] by simp
  have scale: "16*(d div 32) \<le> d" by presburger
  have "(2::nat)^1 \<le> 2^batch_exponent bandb"
    by (rule power_increasing) (use batch_exponent_choice(1)[OF b] in auto)
  then have e: "2 \<le> batch_tau" by simp
  note kids = B.batch_kids_ok[OF X(1) inv M e scale]
  show "batch_node_bill c X d \<le>
      5441680*real bandL/(real bandb*real batch_tau)*node_credit (region_mass X) d region_mass ks"
    unfolding batch_node_bill_def
    by (rule B.batch_work_bound[OF X(1) inv M scale b, unfolded vol, folded shape ks_def])
  show "real (region_mass X) \<le> 8 * node_credit (region_mass X) d region_mass ks"
    by (rule B.B.kids_credit[OF X(1) kids, unfolded vol, folded shape ks_def])
  show "\<forall>(K,k)\<in>set ks. K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d"
    using conjunct1[OF kids, unfolded vol, folded shape ks_def] by force
  show "region_mass X \<le> (\<Sum>(K,k)\<leftarrow>ks. region_mass K)"
    by (rule conjunct1[OF conjunct2[OF kids], unfolded vol, folded shape ks_def])
  show "(\<Sum>(K,k)\<leftarrow>ks. Phi (real bandL) (real (region_mass K)) (real k)) \<le> Phi (real bandL) (real (region_mass X)) (real d)"
    by (rule conjunct2[OF conjunct2[OF kids], unfolded vol, folded shape ks_def])
qed

end

end

end
