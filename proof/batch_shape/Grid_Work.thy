section \<open>Search and merge charges of the computed split\<close>
theory Grid_Work
  imports Grid_Merges
begin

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
