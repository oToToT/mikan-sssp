section \<open>Correction charges in the original input parameters\<close>
theory Grid_Input
  imports Grid_Scales "Mikan_Deep_RAM.Deep_Input_Bill"
begin

text \<open>The total charge uses the logarithm of the number of vertices
  even when the original edge list contains parallel edges. First bound
  the compact volume and then use its bit length to bound both grids.\<close>

definition grid_input_rate :: "nat \<Rightarrow> real" where
  "grid_input_rate n = (let k = 2 * bits n + 4 in
    3 * (25283682 * real (Suc (bits k)) + 7*2^25) * (256*real k) * sqrt (256*real k))"

lemma grid_volume_input:
  assumes n: "1 \<le> n" and vol: "v \<le> 3 * min m (n*n) + 1"
  shows "grid_bill v \<le> real (3 * min m (n*n) + 1) * grid_input_rate n"
proof -
  let ?k = "2 * bits n + 4" and ?u = "4 * (n*n)"
  let ?b = "band_bits v" and ?L = "band_levels v"
  have vu: "v \<le> ?u" using vol min.cobounded2[of m "n*n"] mult_mono[OF n n] by arith
  have b4: "bits 4 \<le> 3" by (rule bits_le_of_less) simp
  have "bits ?u \<le> bits 4 + (bits n + bits n)" using bits_mult[of 4 "n * n"] bits_mult[of n n] by linarith
  then have bits: "Suc (bits v) \<le> ?k" using b4 bits_mono[OF vu] by linarith
  have m: "bits (bits v - 1) \<le> bits ?k" by (rule bits_mono) (use bits in arith)
  have b: "?b \<le> Suc (bits ?k)" using m unfolding band_bits_def by arith
  have l: "real ?L \<le> 256*real ?k"
    using of_nat_mono[OF order_trans[OF band_levels_le[of v] mult_le_mono2[OF bits]], where 'a=real] by simp
  have eq: "real ((2::nat)^?b)^12 = real ?L * sqrt (real ?L)"
  proof -
    have sq: "real ?L = (real ((2::nat)^?b)^4)^2" by (simp add: band_levels_def power_mult[symmetric])
    have root: "sqrt (real ?L) = real ((2::nat)^?b)^4" by (rule real_sqrt_unique[OF sq[symmetric]]) simp
    show ?thesis by (subst root) (simp add: band_levels_def power_add[symmetric])
  qed
  have le: "real ?L * sqrt (real ?L) \<le> 256*real ?k * sqrt (256*real ?k)"
    by (intro mult_mono l real_sqrt_le_mono) simp_all
  have r: "3 * (25283682*real ?b+7*2^25) * real v \<le>
           3 * (25283682*real (Suc (bits ?k))+7*2^25) * real (3 * min m (n*n) + 1)"
    by (intro mult_mono add_mono order_refl) (use b vol in simp_all)
  show ?thesis unfolding grid_bill_def eq grid_input_rate_def Let_def
    using mult_mono[OF r le] by (simp add: mult_ac)
qed

context unbounded_compaction
begin

interpretation Gs: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

theorem grid_input_correction_charges:
  "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le>
    (log 2 (real n * real (weight_bound A)) + 3) *
     (real (3 * min (length A) (n*n) + 1) * grid_input_rate n)"
proof -
  let ?charge = "grid_bill rvol"
  let ?x = "log 2 (real rN * real rW) + 3"
  let ?y = "log 2 (real n * real (weight_bound A)) + 3"
  have n: "1 \<le> n" using valid by arith
  have nonempty: "0 < rN" using ns(2) by simp
  have w: "0 < rW" by (rule weight_extent(1))
  have pos: "0 < real rN * real rW" using nonempty w by simp
  have mul: "real rN * real rW \<le> real n * real (weight_bound A)"
    by (intro mult_mono) (use compact_vertex_count wb_le in simp_all)
  have xy: "?x \<le> ?y" using pos mul by simp
  have x: "0 \<le> ?x"
  proof -
    have "real 1 * real 1 \<le> real rN * real rW" by (intro mult_mono) (use nonempty w in simp_all)
    then show ?thesis by simp
  qed
  have nn: "0 \<le> ?charge" by (simp add: grid_bill_def del: of_nat_sum)
  have eq: "grid_bill Gs.volume = ?charge" by (simp only: Gs.mass_sum)
  have branch: "(if p then a else b) \<le> c" if "a \<le> c" "b \<le> c"
    for p and a b c :: real using that by (cases p) simp_all
  have "sum_list (map Gs.grid_scale_charge Gs.grid_scales) \<le> ?x * ?charge"
    apply (rule order_trans[OF Gs.grid_all_scale_bills])
    unfolding eq
    by (rule branch, rule mult_nonneg_nonneg[OF x nn], rule mult_right_mono[OF _ nn]) simp
  also have "\<dots> \<le> ?y * (real (3 * min (length A) (n*n) + 1) * grid_input_rate n)"
    by (rule mult_mono[OF xy grid_volume_input[OF n compact_volume_count] order_trans[OF x xy] nn])
  finally show ?thesis .
qed

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.grid_input_correction_charges})
  then () else error "Unexpected oracle in the two-grid correction charges"
\<close>

end
