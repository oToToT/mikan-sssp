section \<open>The batched solver on signed edge lists\<close>
theory Batch_Public
  imports Batch_Shape "Mikan_Deep.Deep_Scale_Bill"
begin

context word_rows
begin

definition batch_enabled where
  "batch_enabled X \<longleftrightarrow> 6 \<le> bandb \<and> (2::nat)^(2*2^batch_exponent bandb) \<le> sum ((!) masses) X"

definition batch_shape_at where
  "batch_shape_at c X d = band_csr.batch_shape masses bandL N st to eid (costs c)
      edges c (d div 32) d (\<lambda>_ h. h) bandb X (batch_exponent bandb)"

abbreviation "batch_solve c \<equiv> deep_regions sorted_list_of_set
    (trial_region N (st True) (to True) (eid True) (costs c)) batch_enabled
    (band_regions sorted_list_of_set (trial_region N (st True) (to True) (eid True) (costs c))
      (band_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c)))
    (batch_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c))
    (Suc(volume+4*N)) V (4*N)"

context fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma batch_shape_at_post:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d \<le> 4*card X" and enabled: "batch_enabled X"
  shows "deep_shape_ok edges c X d (batch_shape_at c X d) \<and>
    (\<forall>(B,k)\<in>set (deep_requests (batch_shape_at c X d)).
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
  have b: "6 \<le> bandb" using enabled by (simp add: batch_enabled_def)
  have "(2::nat)^1 \<le> 2^batch_exponent bandb"
    by (rule power_increasing) (use batch_exponent_choice(1)[OF b] in auto)
  then have e: "2 \<le> (2::nat)^batch_exponent bandb" by simp
  show ?thesis unfolding batch_shape_at_def
    by (rule C.batch_shape_post[OF X(1) inv _ e]) (use C.G.vol_pos[OF X] in simp; presburger)+
qed

interpretation BandBase: band_region_solver V masses bandL N "st True" "to True" "eid True"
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

interpretation BatchSolver: deep_region_solver V masses bandL N "st True" "to True" "eid True"
  "st False" "to False" "eid False" "costs c" edges c "band_shape_at c" batch_enabled "batch_shape_at c"
  by (rule deep_region_solver.intro[OF BandBase.band_region_solver_axioms],
      rule deep_region_solver_axioms.intro, rule batch_shape_at_post)

theorem batch_root_answer: "region_answer edges c V [0..<N] (batch_solve c)"
proof -
  have four: "1 \<le> 4*N" using npos by arith
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have order: "sorted_list_of_set V = [0..<N]" by (simp add: lessThan_atLeast0)
  have fuel: "recursion.vol ((!) masses) V+4*N < Suc(volume+4*N)"
    by (simp add: recursion.vol_def[OF band_recursion])
  show ?thesis using BatchSolver.deep_region_answer[OF subset_refl four inv fuel] by (simp only: order)
qed

end


definition batch_correct where
  "batch_correct c =
    (if list_all (\<lambda>z. -2 \<le> z) (costs c) then map_option (!) (done_labels (batch_solve c)) else None)"

lemma batch_oracle_sound:
  assumes got: "batch_correct c = Some p"
  shows "feasible edges c V p"
proof -
  have low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
    using got checked_costs by (auto simp: batch_correct_def split: if_splits)
  obtain ys where a: "batch_solve c = Return ys" "p = (!) ys"
    using got by (cases "batch_solve c"; auto simp: batch_correct_def split: if_splits)
  have "region_answer edges c V [0..<N] (batch_solve c)" by (rule batch_root_answer[OF low])
  then have "valid_region edges c V [0..<N] ys" by (simp only: region_answer_def a mresult.case)
  then show ?thesis by (auto simp: feasible_def valid_region_def a)
qed

lemma batch_oracle_complete:
  assumes r: "restricted edges c" and low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "batch_correct c \<noteq> None"
proof -
  have ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)" unfolding checked_costs by (auto intro: low)
  have ans: "region_answer edges c V [0..<N] (batch_solve c)" by (rule batch_root_answer[OF low])
  show ?thesis using ans r unfolding batch_correct_def
    by (cases "batch_solve c"; simp only: ok if_True region_answer_def mresult.case done_labels.simps option.map option.distinct; blast)
qed

end

context staged_sssp
begin

abbreviation "batch_tagged c \<equiv> (batch_correct c,Call V (4*N) [])"

lemma batch_sound: "batch_tagged c = (Some p,t) \<Longrightarrow> feasible H.G.E c V p"
  using batch_oracle_sound by (simp add: E)
lemma batch_complete:
  "restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (batch_tagged c) \<noteq> None"
  using batch_oracle_complete by (simp add: E)

definition batch_answer where "batch_answer = solve_with_correction batch_tagged"

theorem batch_answer_correct:
  "\<exists>r. batch_answer = Some r \<and> correct_unbounded_shortest_paths N H.input 0 r"
  unfolding batch_answer_def by (rule solve_with_correction_correct[OF batch_sound batch_complete])

end

definition batch_core_answer where "batch_core_answer = solve_from_rows staged_sssp.batch_answer"

definition batch_public where "batch_public = solve_reachable batch_core_answer"

context unbounded_compaction
begin

lemma batch_public_core:
  "\<exists>r. batch_core_answer C (length ns) edgeweight = Some r \<and>
    correct_unbounded_shortest_paths (length ns) C 0 r"
  unfolding batch_core_answer_def
  by (rule solve_from_rows_correct[where solver=staged_sssp.batch_answer, OF staged_sssp.batch_answer_correct])

end

theorem batch_public_correct:
  "(\<exists>r. batch_public n A s = Some r) \<longleftrightarrow> valid_unbounded_input n A s"
  "batch_public n A s = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
  unfolding batch_public_def
  by (rule solve_reachable_correct[OF unbounded_compaction.batch_public_core] | assumption)+

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_public_correct}) then ()
  else error "The batched solver correctness theorem depends on an oracle"
\<close>

end
