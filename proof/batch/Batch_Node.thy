section \<open>Charging the computed split\<close>
theory Batch_Node
  imports Batch_Merges Batch_Tree
begin

context band_csr
begin

abbreviation "batch_division_work X e \<equiv>
    sum_list (map (division_searches X (2^e)) (pass_list X e))"

text \<open>The division term counts the search allowances in all trees,
  including discarded ones. The mass allowance is for the wide searches
  and preliminary passes. The two merge terms use the actual plans.
  Operation counts for implementing the searches are a separate question.\<close>

definition batch_work where
  "batch_work X e = real (batch_merges X e) +
     2 * real (((2::nat)^b)^4) * (real (batch_division_work X e) + 32*batch_v X)"

theorem batch_work_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and scale: "16*D \<le> d" and b: "6 \<le> b"
  defines "e \<equiv> batch_exponent b"
  shows "batch_work X e \<le> 5441680 * real L / (real b * real ((2::nat)^e)) * batch_credit X e"
proof -
  note choice = batch_exponent_choice[OF b, folded e_def]
  interpret K: batch_parameters b e "2^b" L B.bG "2^e"
    by (rule batch_parameters.intro[OF b choice(1) refl L_band B.bG_def refl choice(2,3)])
  have e: "2 \<le> (2::nat)^e" using K.tau_large by arith
  have cap: "(2::nat)^e \<le> L" proof -
    have "1 * (2::nat)^e \<le> b * 2^e" by (rule mult_le_mono1) (use b in simp)
    then show ?thesis using K.batch_grid_budget(2) by arith
  qed
  have mass: "batch_v X \<le> 8*batch_credit X e"
    by (rule B.kids_credit[OF X batch_kids_ok[OF X inv M e scale]])
  have h: "B.bH = 24*((2::nat)^b)^6" by (rule K.batch_heavy_grid(1)[folded B.bH_def])
  note merged = batch_merges_bill[OF X inv M e scale b, unfolded h B.bN_def]
  have nn: "0 \<le> batch_v X" "0 \<le> batch_credit X e" using mass by linarith+
  show ?thesis unfolding batch_work_def
    by (rule order_trans[OF add_right_mono[OF merged] K.batch_call_price[OF nn
        accepted_price[OF X inv M e scale cap] mass order_refl order_refl order_refl order_refl
        batch_divisions(4)[where e=e, OF X inv]]])
qed

end

end
