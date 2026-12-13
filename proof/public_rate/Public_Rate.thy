section \<open>The logarithmic time bound in the original input parameters\<close>
theory Public_Rate
  imports "Mikan_Public_Entry.Public_Entry"
begin
hide_const (open) Correctness.cost

lemma one_scale_covers:
  "v * band_levels v \<le> scale_units v" "v \<le> scale_units v"
proof -
  have r: "1 \<le> grid_rate (band_bits v)" by (simp add: grid_rate_def)
  have l: "band_levels v \<le> grid_rate (band_bits v) * band_levels v"
    using mult_le_mono1[OF r, of "band_levels v"] by simp
  have c: "v \<le> 3 * (48000000 + 7 * 2^25) * v" by simp
  show h: "v * band_levels v \<le> scale_units v"
    unfolding scale_units_def by (rule mult_le_mono[OF c l])
  have "v * 1 \<le> v * band_levels v" by (rule mult_le_mono2) (simp add: band_levels_def)
  then show "v \<le> scale_units v" using h by (simp only: mult_1_right; linarith)
qed

lemma last_pass_cost:
  assumes n: "0<n" and vol: "n + m \<le> v"
  shows "tdrun_bound n m \<le> 256 * scale_units v"
proof -
  let ?L = "band_levels v"
  have l: "m+2 \<le> 2 ^ Suc ?L" using band_levels_bound(1)[of v] n vol by simp
  have log: "floor_log (m+2) \<le> ?L+1" using floor_log_le_iff[OF l] by simp
  have a: "2 * m + 1 \<le> 2 * v" using vol n by simp
  have b: "14 * floor_log (m+2) + 32 \<le> 14 * ?L + 46" using log by simp
  have p: "(2 * m + 1) * (14 * floor_log (m + 2) + 32) \<le> 28 * (v * ?L) + 92 * v"
    using mult_le_mono[OF a b] by (simp only: distrib_left mult.assoc; linarith)
  show ?thesis unfolding tdrun_bound_def using n vol p one_scale_covers[of v] by linarith
qed

lemma inside_estimate:
  assumes n: "0<n" and vol: "n + m \<le> v" and k: "bits W \<le> j"
    and size: "storage_units n m v \<le> 260 * (n + m + v + 1)"
  shows "compact_cost n m v W j + 23*n + 52 * m + 35 \<le>
    2^32 * scale_units v * (j+1)"
proof -
  let ?b = "scale_units v"
  have c: "(2::nat)^31 = 2147483648" "(2::nat)^32 = 4294967296" by simp_all
  have nv: "v \<le> ?b" by (rule one_scale_covers)
  have aux: "1 + (1 + ((12 * m + 1) + ((clock_unit * b + clock_entry + 100*u + 200) + ((3*n+1+0)+1)))) + 1 + 1 \<le> 2147483648 * b"
    if h: "u \<le> 260 * (n + m + v + 1)" "v \<le> b" for u b :: nat
    using n vol h(1)[unfolded distrib_left] h(2) by linarith
  have iter: "iteration_cost n m v + 1 \<le> 2^31 * ?b"
    unfolding iteration_cost_def correction_time_def
    unfolding c by (rule aux[OF size nv])
  have extra: "bits W \<le> 2^31 * ?b * j"
  proof -
    have "1 \<le> 2^31 * ?b" using n vol nv unfolding c by linarith
    from mult_le_mono1[OF this, of j] k show ?thesis by (simp only: mult_1; linarith)
  qed
  have t: "j * (iteration_cost n m v + 1) \<le> 2^31 * ?b * j"
    using mult_le_mono2[OF iter, of j] by (simp only: mult.commute)
  show ?thesis unfolding compact_cost_def scales_cost_def
    using last_pass_cost[OF n vol] n vol nv t extra
    by (simp only: c distrib_left mult.assoc mult_1_right; linarith)
qed

context unbounded_compaction
begin

lemma rows_volume: "rN + length C \<le> P.volume"
proof -
  have z: "rst True ! 0 = 0" using P.H.rows by (simp add: csr_def)
  have "sum_list (map (deg (rst True)) [0..<rN]) = rst True ! rN - rst True ! 0"
    by (rule deg_tele) (simp_all add: P.csr)
  also have "\<dots> = length C" by (simp only: z P.csr(3) full_rows(2) diff_zero)
  finally have d: "sum_list (map (deg (rst True)) [0..<rN]) = length C" .
  show ?thesis by (subst P.mass_sum[symmetric]) (simp only: P.masses_def sum_suc_split d le_add1)
qed

lemma inside_nat: "inside_cost \<le> 2^32 * scale_units rvol * (P.round_count+1)"
  unfolding inside_cost_def rvol
  by (rule inside_estimate[OF P.npos rows_volume le_add1 P.units_linear[unfolded length_map]])

lemma empty_price:
  assumes empty: "A = []"
  shows "real inside_cost \<le> 2^88"
proof -
  have len: "length C = 0" using compact_arc_count empty by simp
  have u: "rvol \<le> 1" using compact_volume_count empty by simp
  have b: "grid_bill rvol \<le> 2^52"
  proof -
    have "rvol \<le> 3 * min 0 (1*1) + 1" using u by simp
    then have "grid_bill rvol \<le> real (3 * min 0 (1*1) + 1) * grid_input_rate 1"
      by (rule grid_volume_input[OF order_refl])
    then show ?thesis using grid_input_rate_log[of 1] by (simp add: grid_order_def grid_log_def)
  qed
  have r: "rN \<le> 1" using n_le_arcs len by simp
  have w: "rW \<le> 1" using wb_le empty unfolding weight_bound_def by simp
  have k: "P.round_count+1 \<le> 4"
    using bits_le[of rW] bits_le[of rN] r w by arith
  have kr: "real (P.round_count+1) \<le> 4" using of_nat_mono[OF k, where 'a=real] by simp
  have "real inside_cost \<le> 2^32 * grid_bill rvol * real (P.round_count+1)"
    using of_nat_mono[OF inside_nat, where 'a=real]
    by (simp add: scale_units_real distrib_left del: of_nat_sum)
  also have "\<dots> \<le> 2^32 * (2^52) * 4"
    by (intro mult_mono kr b) (simp_all add: grid_bill_def del: of_nat_sum)
  also have "\<dots> \<le> 2^88" by simp
  finally show ?thesis .
qed

lemma log_rounds:
  "real (P.round_count+1) \<le> 5 * grid_log (real n * real (weight_bound A))"
proof -
  let ?x = "real rN * real rW" and ?y = "real n * real (weight_bound A)"
  have pos: "0 < ?x" using P.npos P.H.G.wpos by simp
  have xy: "?x \<le> ?y" by (intro mult_mono) (use compact_vertex_count wb_le in simp_all)
  have a: "log 2 ?x \<le> log 2 ?y" using pos xy by simp
  have b: "1 \<le> grid_log ?y" "log 2 ?y \<le> grid_log ?y" by (simp_all add: grid_log_def)
  show ?thesis using P.S.rounds_log[unfolded card_lessThan] a b
    by (simp only: of_nat_add of_nat_1; linarith)
qed

lemma inside_log:
  "real inside_cost \<le> 2^90 * (1 + real (min (length A) (n*n)) *
     grid_order n * grid_log (real n * real (weight_bound A)))"
proof -
  let ?m = "min (length A) (n*n)"
  let ?L = "grid_order n"
  let ?J = "grid_log (real n * real (weight_bound A))"
  have p: "0 \<le> ?L" "0 \<le> ?J" by (simp_all add: grid_log_def)
  have q: "0 \<le> real ?m * ?L * ?J" by (intro mult_nonneg_nonneg p) simp
  show ?thesis
  proof (cases "A=[]")
    case True show ?thesis using empty_price[OF True] True by simp
  next
    case False
    have n: "0<n" using valid by arith
    have k: "1 \<le> ?m" using False n by (simp add: Suc_le_eq)
    have m: "real (3 * ?m + 1) \<le> 4 * real ?m"
      using of_nat_mono[OF k, where 'a=real] by (simp only: of_nat_add of_nat_numeral of_nat_mult of_nat_1; linarith)
    have "real inside_cost \<le> 2^32 * grid_bill rvol * real (P.round_count+1)"
      using of_nat_mono[OF inside_nat, where 'a=real]
      by (simp add: scale_units_real distrib_left del: of_nat_sum)
    also have "\<dots> \<le> 2^32 * (real (3 * ?m + 1) * grid_input_rate n) * (5 * ?J)"
      by (intro mult_mono grid_volume_input[OF _ compact_volume_count] log_rounds)
         (use n p in \<open>simp_all add: grid_input_rate_def grid_bill_def del: of_nat_sum\<close>)
    also have "\<dots> \<le> 2^32 * (4 * real ?m * (2^52 * ?L)) * (5 * ?J)"
      by (intro mult_mono m grid_input_rate_log[OF n]) (use p in \<open>simp_all add: grid_input_rate_def\<close>)
    also have "\<dots> = 2^32 * 4 * 2^52 * 5 * (real ?m * ?L * ?J)" by (simp only: mult_ac)
    also have "\<dots> \<le> 2^90 * (1 + real ?m * ?L * ?J)"
      by (rule mult_mono) (use q in simp_all)
    finally show ?thesis .
  qed
qed

end

definition public_growth :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "public_growth n m W = 1 + real n + real m +
     real (min m (n*n)) * grid_order n * grid_log (real n * real W)"

lemma total_time_arithmetic:
  fixes n m t :: nat and z :: real
  assumes a: "real t \<le> 2^90 * (1+z)" and z: "0 \<le> z"
  shows "real (3 * m + 2 + (33*n + 37 * m + 27 + t + 1)) \<le>
    2^91 * (1 + real n + real m + z)"
  using a z by (simp add: distrib_left; linarith)

theorem public_time_log:
  "real (public_time n A s) \<le> 2^91 * public_growth n (length A) (weight_bound A)"
proof -
  let ?z = "real (min (length A) (n*n)) *
     grid_order n * grid_log (real n * real (weight_bound A))"
  have z: "0 \<le> ?z" by (intro mult_nonneg_nonneg) (simp_all add: grid_log_def)
  have "real (search_cost n A s) \<le> 2^90 * (1+?z)"
  proof (cases "valid_unbounded_input n A s")
    case False then show ?thesis using z by (simp add: search_cost_def)
  next
    case True
    obtain ns where c: "unbounded_compaction n A s ns" "\<exists>ord. dfs_data.dfs A s = Some ([],rev ns,ord)"
      by (rule tpub_prepare_ready[OF True]) (blast intro: that)
    obtain ord where d: "dfs_data.dfs A s = Some ([],rev ns,ord)" using c(2) by blast
    show ?thesis unfolding search_cost_def
      by (simp only: True if_True d option.case prod.case rev_rev_ident unbounded_compaction.inside_log[OF c(1)])
  qed
  then show ?thesis unfolding public_time_def public_growth_def by (rule total_time_arithmetic[OF _ z])
qed

definition entry_credits where "entry_credits n A s = public_time n A s *m Kentry"

definition instruction_constant where
  "instruction_constant = 2^91 * real (Sum_any (the_acost Kentry))"

theorem public_instruction_bound:
  "wfR2 (entry_credits n A s)"
  "real (Sum_any (the_acost (entry_credits n A s))) \<le>
     instruction_constant * public_growth n (length A) (weight_bound A)"
proof -
  show "wfR2 (entry_credits n A s)" unfolding entry_credits_def by (rule wfR2_costmult[OF wfR2_Kentry])
  note r = mult_right_mono[OF public_time_log, of "real (Sum_any (the_acost Kentry))"]
  show "real (Sum_any (the_acost (entry_credits n A s))) \<le>
     instruction_constant * public_growth n (length A) (weight_bound A)"
    unfolding entry_credits_def instruction_constant_def sum_credits_mult of_nat_mult
    using r[of n A s] by (simp only: mult_ac of_nat_0_le_iff)
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms entry_llvm grid_public_correct public_instruction_bound})
  then () else error "Oracle in the public instruction bound"\<close>

end
