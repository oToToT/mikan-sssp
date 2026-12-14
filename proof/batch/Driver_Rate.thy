section \<open>Closing the cost of the residual loop\<close>
theory Driver_Rate
  imports Batch_Driver_Bill
begin

context nested_word_ram
begin

abbreviation "driver_rate \<equiv> 80000000 * Gr.tn"
abbreviation "driver_limit X \<equiv> driver_rate * G.vol X"
abbreviation "used_divisions X \<equiv> div_bill X (build_price Gr.tn)"

lemma driver_coeff:
  "build_rate Gr.tn \<le> 18003000 * Gr.tn"
  "2*seed_rate+491 \<le> 702491 * Gr.tn"
  using Gr.nested_balance(1) by (simp only: distrib_right distrib_left mult_Suc mult.assoc max.idem; linarith)+

lemma driver_bill_closed:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "enabled X"
  shows "driver_bill X (build_price Gr.tn) \<le> driver_limit X"
proof -
  let ?As = "grid_pass_list X Gr.en"
  let ?S = "Gr.tn"
  let ?n = "G.vol X"
  have p: "1 \<le> ?n" by (rule order_trans[OF _ M]) simp
  have m: "?S \<le> ?S * ?n" using mult_le_mono2[OF p, of ?S] by simp
  have e: "Suc j \<le> (2::nat)^j" for j by (induction j, simp, subst power_Suc, linarith)
  have len: "Suc (3*Gr.en) \<le> 4*(?S * ?n)" using e[of Gr.en] m by linarith
  have bill: "sum_list (map (build_price Gr.tn) zs) =
    build_rate Gr.tn * sum_list (map G.vol zs) + 47*length zs" for zs
  proof (induction zs)
    case Nil then show ?case by simp
  next
    case (Cons a zs)
    show ?case unfolding list.map sum_list.Cons length_Cons Cons.IH
      by (simp only: distrib_left mult_Suc_right add_ac)
  qed
  have a: "build_rate Gr.tn * sum_list (map G.vol ?As) \<le> 18003000 * ?S * (4*?n)"
    by (rule mult_le_mono[OF driver_coeff(1) grid_divisions(3)[OF X inv]])
  have c: "(2*seed_rate+491)*(4*?n) \<le> 702491*?S*(4*?n)" by (rule mult_le_mono1[OF driver_coeff(2)])
  have eq: "x*?S*(4*?n) = x*(4*(?S*?n))" for x by (simp only: mult_ac)
  have calc: "u+47*l+v+321*j+1 \<le> 80000000*i"
    if "u \<le> 18003000*(4*i)" "v \<le> 702491*(4*i)" "j \<le> 4*i" "l \<le> j" "1 \<le> i"
    for u v l j i :: nat using that by linarith
  have pos: "1 \<le> ?S * ?n" using m e[of Gr.en] by linarith
  show ?thesis unfolding bill mult.assoc[of 80000000]
    by (rule calc[OF a[unfolded eq] c[unfolded eq] len grid_divisions(2)[OF X inv] pos])
qed

theorem wdriver_closed:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "enabled X" and fit: "B < max_snat LENGTH('l)" "n < max_snat LENGTH('l)"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and scratch: "zeroed pa" "zeroed qa"
    and st: "collected n X [] (fst env)" and aux: "auxiliary_ok t (snd env)"
    and work: "build_memory X Gr.tn p w0"
    and budgets: "4*G.vol X \<le> n" "t + 72*G.vol X \<le> B" "p + driver_limit X \<le> B"
  shows "wdriver TYPE('l) (run_depth Gr.tn) (batch_cfg X) (driver_start (length Ps,Ps) pa qa env w0) \<le>
    SPECT (emb (driver_result n X t (build_memory X Gr.tn (p+used_divisions X)))
      (lift_acost (driver_limit X *m Kdriver Kbuild_division)))"
proof -
  note paid = driver_bill_closed[OF X inv M]
  have cap: "p + used_divisions X \<le> B" using paid budgets(3) by linarith
  have div: "division_step X R (run_depth Gr.tn) (wbuild_division TYPE('l)) (build_memory X Gr.tn u)
     (build_memory X Gr.tn (u+build_price Gr.tn R)) (build_price Gr.tn R) Kbuild_division"
    if R: "R \<in> set (grid_pass_list X Gr.en)" and budget: "u + build_price Gr.tn R \<le> B" for R u
  proof -
    have sub: "R \<subseteq> X" by (rule grid_division_trace_bound(4)[OF X inv _ R], rule nested_search_removes, assumption+)
    show ?thesis unfolding division_step_def by (intro allI impI build_division[OF X inv sub fit(1) _ budget], assumption)
  qed
  show ?thesis
    by (rule spec_moreK[OF driver_bound[where mem="build_memory X Gr.tn" and price="build_price Gr.tn",
        OF X inv M fit div ps scratch st aux work budgets(1,2) cap] paid])
qed

lemmas wdriver_closed_llvm = llvm_costed_refinement[OF
  wdriver_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wdriver_closed]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdriver_closed_llvm driver_bill_closed})
  then () else error "Oracle in the complete residual driver"
\<close>

end
end
