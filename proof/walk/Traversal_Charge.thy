section \<open>Paying jointly for searches and copying the peels\<close>
theory Traversal_Charge
  imports Walk_Call "Mikan_Batch_Grids.Search_Reserve"
begin

text \<open>The search uses twelve shares of the node credit and the
  untrimmed peels use one more. The same reserve covers both since
  13 times 143/128 is less than 18.\<close>

lemma work_drop:
  fixes M G L C D W :: real
  assumes L: "0 < L" and G: "0 \<le> G" and D: "0 \<le> D"
    and bill: "W \<le> 20*M + 13*(G*C/(6*L))"
    and credit: "C \<le> (143/128)*D"
  shows "W \<le> 20*M + (3*G/L)*D"
proof -
  have "13*C \<le> 18*D" using credit D by linarith
  then have "G*(13*C) \<le> G*(18*D)" by (rule mult_left_mono[OF _ G])
  then have "13*(G*C/(6*L)) \<le> (3*G/L)*D" using L by (simp add: field_simps; linarith)
  then show ?thesis using bill by linarith
qed

context band_csr
begin

lemma cap_work_charge:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and scale: "32*D\<le>d"
  shows "real (local_work P) \<le>
      20*real (G.vol P) + 13*(real Gr.G0 * node_credit (G.vol P) d G.vol (deep_children P (cap_plan P))/(6*real L))"
  using chain_pay[OF P inv scale subset_refl collection_valid[OF P]]
  by (simp only: cap_plan_def cap_allowance_def of_nat_add distrib_left; linarith)

lemma local_reserve_step:
  assumes P: "P \<subseteq> V" "P\<noteq>{}" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
  defines "ks \<equiv> deep_children P (cap_plan P)"
  shows "real (local_work P) + (\<Sum>(K,e)\<leftarrow>ks. search_reserve K e) \<le>
    20 * real (G.vol P) + search_reserve P d"
proof -
  let ?F = "\<lambda>(K,e). reconstruction_price (real L) (real (G.vol K)) (real e)"
  let ?D = "?F (P,d) - sum_list (map ?F ks)"
  let ?r = "3 * real Gr.G0 / real L"
  have kids: "B.kids_ok P ks" using cap_plan_post[OF P(1) inv scale] by (simp only: ks_def; blast)
  note credit = plan_split_price[OF P kids]
  have a: "real (G.vol P) \<le> (\<Sum>x\<leftarrow>ks. real (G.vol (fst x)))"
    using kids by (simp add: case_prod_unfold flip: real_sum_list)
  have nn: "0 \<le> 12*real L*((\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P))"
    by (intro mult_nonneg_nonneg diff_ge_0_iff_ge[THEN iffD2] a) simp_all
  have drop: "0 \<le> ?D" by (rule order_trans[OF nn credit(2)])
  have pay: "real (local_work P) \<le> 20*real (G.vol P) + ?r*?D"
    by (rule work_drop[OF _ _ drop cap_work_charge[OF P(1) inv scale, folded ks_def] credit(1)])
       (use G.L_pos in simp_all)
  show ?thesis using pay by (simp only: case_prod_unfold sum_list_const_mult right_diff_distrib fst_conv snd_conv; linarith)
qed

end

end
