section \<open>The deep correction on CSR rows\<close>
theory Deep_Rows
  imports Deep_Constructed "Mikan_Band.Band_Rows"
begin

context word_rows
begin

definition deep_enabled where
  "deep_enabled X \<longleftrightarrow> 6 \<le> bandb \<and> ((2::nat)^bandb)^4 \<le> sum ((!) masses) X"

definition deep_shape_at where
  "deep_shape_at c X d = deep_attempt_context.constructed_shape masses bandL N st to eid (costs c)
      edges c (d div 32) d (\<lambda>_ h. h) bandb X (deep_exponent bandb)"

abbreviation "deep_solve c \<equiv> deep_regions sorted_list_of_set
    (trial_region N (st True) (to True) (eid True) (costs c)) deep_enabled
    (band_regions sorted_list_of_set (trial_region N (st True) (to True) (eid True) (costs c))
      (band_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c)))
    (deep_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c))
    (Suc(volume+4*N)) V (4*N)"

context fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma deep_shape_at_post:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d \<le> 4*card X" and "deep_enabled X"
  shows "deep_shape_ok edges c X d (deep_shape_at c X d) \<and>
    (\<forall>(B,k)\<in>set (deep_requests (deep_shape_at c X d)).
      call_inv edges c B k \<and> B \<subseteq> X \<and> 1 \<le> k \<and>
      recursion.vol ((!) masses) B+k < recursion.vol ((!) masses) X+d)"
proof -
  have "card X \<le> N" using card_mono[OF _ X(1)] by simp
  then have dn: "d \<le> 4*N" using d(2) by linarith
  have csr: "csr_regions V masses bandL N st to eid (costs c) edges c d (\<lambda>_ h. h)"
    by (rule band_search_context; (rule low | rule d(1) | rule dn))
  interpret C: band_csr V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h" bandb
    by (rule band_csr.intro[OF csr], rule band_csr_axioms.intro)
      (simp_all add: band_levels_def band_bits_def deep_division_grid)
  interpret Build: deep_attempt_context V masses bandL N st to eid "costs c" edges c "d div 32" d
       "\<lambda>_ h. h" bandb X "deep_exponent bandb"
    by (rule deep_attempt_context.intro[OF C.band_csr_axioms],
        rule deep_attempt_context_axioms.intro[OF X inv refl])
  show ?thesis unfolding deep_shape_at_def using Build.constructed_shape_post .
qed

interpretation Base: band_region_solver V masses bandL N "st True" "to True" "eid True"
  "st False" "to False" "eid False" "costs c" edges c "band_shape_at c"
proof (rule band_region_solver.intro)
  show "recursion V ((!) masses) bandL" by (rule band_recursion)
  show "pot_ctx N (st True) (to True) (eid True) (st False) (to False) (eid False) (costs c) masses 1 384 edges c"
    by (rule signed_context[OF low])
  show "band_region_solver_axioms V masses N edges c (band_shape_at c)"
  proof (rule band_region_solver_axioms.intro)
    show "V \<subseteq> {..<N}" by simp
    fix X d assume X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
      and d: "2 \<le> d" "d \<le> 4*card X"
    have base: "node_domain (band_shape_at c X d) = X \<and> band_lawful edges c d (band_shape_at c X d) \<and>
      (\<forall>(B,k)\<in>set (node_kids (band_shape_at c X d)).
        call_inv edges c B k \<and> B \<subseteq> X \<and> 1 \<le> k \<and>
        sum ((!) masses) B+k < sum ((!) masses) X+d)"
      using band_layout[where c=c and X=X and d=d] X inv d low by blast
    show "node_domain (band_shape_at c X d) = X \<and> band_lawful edges c d (band_shape_at c X d) \<and>
      (\<forall>(B,k)\<in>set (node_kids (band_shape_at c X d)).
        call_inv edges c B k \<and> B \<subseteq> X \<and> 1 \<le> k \<and>
        recursion.vol ((!) masses) B+k < recursion.vol ((!) masses) X+d)"
      using base by (simp add: recursion.vol_def[OF band_recursion])
  qed
qed

interpretation Solver: deep_region_solver V masses bandL N "st True" "to True" "eid True"
  "st False" "to False" "eid False" "costs c" edges c "band_shape_at c" deep_enabled "deep_shape_at c"
  by (rule deep_region_solver.intro[OF Base.band_region_solver_axioms],
      rule deep_region_solver_axioms.intro, rule deep_shape_at_post)

theorem deep_root_answer: "region_answer edges c V [0..<N] (deep_solve c)"
proof -
  have four: "1 \<le> 4*N" using npos by arith
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have order: "sorted_list_of_set V = [0..<N]" by (simp add: lessThan_atLeast0)
  have fuel: "recursion.vol ((!) masses) V+4*N < Suc(volume+4*N)"
    by (simp add: recursion.vol_def[OF band_recursion])
  show ?thesis using Solver.deep_region_answer[OF subset_refl four inv fuel] by (simp only: order)
qed

end

end

end
