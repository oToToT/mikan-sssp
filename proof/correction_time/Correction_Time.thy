section \<open>A time bound for a correction beginning with packed arrays\<close>
theory Correction_Time
  imports "Mikan_Correction.Correction_W"
begin
hide_const (open) Correctness.cost

abbreviation "prepare_steps n m l \<equiv> (71::nat) * n + 28 * m + 2 * l + 103"
definition correction_time where
  "correction_time n m v = scale_time v + 100*storage_units n m v + 200"

context packed_rows
begin
context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int" and TY :: "'l::len2 itself"
  assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> c u v"
    and fit: "work_max c < max_snat LENGTH('l)"
begin

interpretation R: nested_word_ram V masses bandL N st to eid "costs c" edges c "2 div 32" 2 "\<lambda>_ h. h"
    bandb 1 rank_bits rank_bits rank_table level_cache level_cap "TYPE('l)" "work_limit c" row_capacity
  by (rule solver_grid[OF low fit subset_refl order_refl], assumption, use npos in simp)

lemma seeded_initial: "R.usable_rows empty_seed_rows"
  unfolding R.usable_rows_def
  apply (rule exI[where x="replicate N 0"], rule exI[where x=0])
  using npos by (simp add: rows_full add.commute)

lemma prep_valid:
  assumes "layer_clear N L" "R.split_memory 1 W" "R.batch_free 1 U"
  shows "solver_state c 1 (solver_graph c,L,scale_information N volume,short_input c,wide_input c,W,U)"
  unfolding node_memory_def prod.case R.region_data_def
  apply (rule conjI[OF refl], rule conjI[OF assms(1)])
  apply (rule exI[where x=W], rule exI[where x=U])
  apply (rule conjI[OF _ conjI[OF assms(2,3)]])
  by (simp only: scale_information_def row_lengths(5))


lemma prep_bound:
  "wprepare_region TYPE('l) dims source_rows (costs c) level_cache \<le>
    SPECT (emb (solver_state c 1) (lift_acost (prepare_steps N arc_count (Suc level_cap) *m Kcorrection)))"
proof -
  note room = rows_fit[OF fit]
  note pads = costmult_mono_right[OF correction_parts(3)]
  note alloc = costmult_mono_right[OF correction_parts(4)]
  note a = spec_weaken[OF main_rows_bound[OF room] pads]
  note b = spec_weaken[OF short_rows_bound[OF room] pads]
  note s = spec_weaken[OF seed_rows_bound[OF room] pads]
  note g = spec_weaken[OF wide_rows_bound[OF room] pads]
  note l = spec_weaken[OF layer_new[OF R.bucket_fits(1)] alloc]
  have cap: "vq_capacity N row_capacity = vq_capacity N arc_count" unfolding capacity by simp
  have n2: "Suc (Suc N)=N+2" by simp
  note j = spec_weaken[OF R.local_new[unfolded cap] alloc]
  note k = spec_weaken[OF R.batch_new[OF seeded_initial, unfolded cap n2] alloc]
  show ?thesis unfolding wprepare_region_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF a], hypsubst)
     apply (rule spec_bindK[OF b], hypsubst)
     apply (rule spec_bindK[OF s], hypsubst)
     apply (rule spec_bindK[OF g], hypsubst)
     unfolding scale_information_def prod.case
     apply (rule spec_bindK[OF l])
     apply (rule spec_bindK[OF j])
     apply (rule spec_bindK[OF k])
     apply (rule spec_retK[where n=0], rule prep_valid[unfolded scale_information_def], assumption+)
    unfolding capacity distrib_left by linarith
qed

lemma finish_valid:
  assumes mem: "solver_state c p env"
  shows "wfinish_region TYPE('l) N env \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost ((3*N+3) *m Kcorrection)))"
proof -
  obtain g L data where env: "env=(g,L,data)" by (cases env)
  obtain W U where l: "layer_clear N L" and w: "R.split_memory p W" and u: "R.batch_free p U"
      and data: "data=(R.scale_data solver_cutoff,R.local_input,R.batch_input,W,U)"
    using mem unfolding env node_memory_def prod.case R.region_data_def by blast
  note alloc = costmult_mono_right[OF correction_parts(4)]
  note drop = spec_weaken[OF rows_dispose costmult_mono_right[OF correction_parts(3)]]
  show ?thesis unfolding env data wfinish_region_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF drop])
     apply (rule spec_bindK[OF spec_weaken[OF layer_drop[OF R.bucket_fits(1) l] alloc]])
     apply (rule spec_bindK[OF spec_weaken[OF R.local_drop[OF w] alloc]])
     apply (rule spec_weaken[OF R.batch_drop[OF u] alloc])
    by arith
qed

theorem correction_bound:
  "wcorrection TYPE('l) N arc_count volume source_rows (costs c) \<le>
   SPECT (emb (\<lambda>r. mround_result r=grid_solve c)
       (lift_acost (correction_time N arc_count volume *m Kcorrection)))"
proof -
  have fit4: "4 < max_snat LENGTH('l) \<and> 4*N < max_snat LENGTH('l)"
    using solver_ceiling(3)[OF fit] credit_bounds(1)[of c] unfolding distrib_left by linarith
  note sizes = spec_weaken[OF row_sizes[OF rows_fit[OF fit]] costmult_mono_right[OF correction_parts(2)]]
  note vertices = spec_weaken[OF initial_vertices[OF R.bucket_fits(1)] costmult_mono_right[OF correction_parts(6)]]
  show ?thesis unfolding wcorrection_def mop_free_def nres_bind_left_identity
    apply (rule spec_assertK[OF fit4])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF sizes], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF prep_bound])
     apply (rule spec_bindK[OF vertices], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF correction_parts(5)]], hypsubst)
     apply (rule spec_bindK[where b="(3*N+3)+0"])
      apply (rule spec_weaken[OF _ costmult_mono_right[OF correction_parts(1)]])
      apply (rule solver_bound[OF low fit], assumption+)
     subgoal premises m for _ _ _ _ r
     proof -
       obtain vs ok ls w where r: "r=(vs,ok,ls,w)" by (cases r)
       have y: "mround_result (ok,ls)=grid_solve c" "solver_state c (1+scale_time volume) w"
         using m unfolding r prod.case by blast+
       show ?thesis unfolding r prod.case
         by (rule spec_bindK[OF finish_valid[OF y(2)]], rule spec_retK, rule y(1))
     qed
    unfolding correction_time_def distrib_left by linarith
qed

lemmas correction_llvm = llvm_costed_refinement[OF
  wcorrection_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] correction_bound]

ML_val \<open>if null (Thm_Deps.all_oracles @{thms correction_llvm}) then () else error "Oracle"\<close>

end
end

end
