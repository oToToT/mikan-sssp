section \<open>Charges for actual recursive calls over CSR rows\<close>
theory Grid_Rows_Bill
  imports Grid_Tree
begin

context word_rows
begin

definition grid_node_bill where
  "grid_node_bill c X d = grid_csr.grid_work masses bandL N st to eid (costs c)
    edges c (d div 32) d (\<lambda>_ h. h) bandb X (grid_exponent bandb)"

definition grid_call_work where
  "grid_call_work c s = (if children s \<noteq> [] then grid_node_bill c (piece s) (dpar s)
    else if grid_enabled (piece s) then 17*real (region_mass (piece s))
    else (7*2^25)*real grid_tau*real bandL*real (region_mass (piece s)))"

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma grid_fallback_trace_paid:
  assumes small: "\<not> grid_enabled X"
    and X: "X \<subseteq> V" "X \<noteq> {}" and incoming: "call_inv edges c X incoming" "1 \<le> incoming"
  shows "Recursion_Cost.tsum (call_work c) (snd (band_trace c k X incoming)) \<le>
    grid_call_work c (Call X (min incoming (4*card X)) [])"
proof -
  have actual: "Recursion_Cost.tsum (call_work c) (band_calls c k X incoming) \<le>
      (7*2^25)*real grid_tau*real bandL*real (region_mass X)"
    by (rule grid_fallback_bill[where c=c, OF _ small X incoming]) (rule low)
  have eq: "Recursion_Cost.tsum (call_work c) (snd (band_trace c k X incoming)) = Recursion_Cost.tsum (call_work c) (band_calls c k X incoming)"
    by (rule band_trace_bill[where c=c, OF _ X(1) incoming(2,1)]) (rule low)
  show ?thesis unfolding eq grid_call_work_def using actual small by (simp del: of_nat_sum)
qed

lemma grid_node_facts:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d \<le> 4*card X" and active: "grid_enabled X"
  defines "ks \<equiv> deep_requests (grid_shape_at c X d)"
  shows "grid_node_bill c X d \<le>
      25283682*real bandb*real grid_factor*node_credit (region_mass X) d region_mass ks"
    "\<forall>(K,k)\<in>set ks. K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d"
    "region_mass X \<le> (\<Sum>(K,k)\<leftarrow>ks. region_mass K)"
    "(\<Sum>(K,k)\<leftarrow>ks. Phi (real bandL) (real (region_mass K)) (real k)) \<le> Phi (real bandL) (real (region_mass X)) (real d)"
    "real (region_mass X) \<le> 8 * node_credit (region_mass X) d region_mass ks"
proof -
  interpret B: grid_csr V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h" bandb
    by (rule grid_context[OF low X(1) d])
  note shape = grid_shape_at_def[of c X d]
  have vol: "recursion.vol ((!) masses) = region_mass"
    by (simp add: recursion.vol_def[OF band_recursion, abs_def])
  have M: "0 < B.G.vol X" using B.G.vol_pos[OF X] by simp
  have e: "2 \<le> grid_tau" using B.Gr.depth(2) by arith
  note kids = B.grid_kids_ok[OF X(1) inv M e]
  show "grid_node_bill c X d \<le>
      25283682*real bandb*real grid_factor*node_credit (region_mass X) d region_mass ks"
    unfolding grid_node_bill_def
    by (rule B.grid_work_bound[OF X(1) inv M, unfolded vol, folded shape ks_def])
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
