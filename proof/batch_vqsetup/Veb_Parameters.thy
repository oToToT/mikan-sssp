section \<open>Queue dimensions from the compact graph\<close>
theory Veb_Parameters
  imports "Mikan_Batch_Vqinit.Veb_Init_W" "Mikan_Deep_RAM.Deep_Input_Bill"
begin

text \<open>The tree depends on the compact vertex count N. An extra
  source can add N edges, all of weight zero, and the new sink can
  hold the unused suffix of that row. Neither vertex increases the
  search radius. The record array has space for the initial source
  and one insertion per edge, including the entire reserved row.\<close>

abbreviation "vq_sentinel N \<equiv> (2::nat)^bits N"
abbreviation "vq_capacity (N::nat) m \<equiv> N + m + 1"
abbreviation "vq_words TY N m \<equiv>
  vq_capacity N m < max_snat (len_of TY) \<and>
  3 * vq_sentinel N < max_snat (len_of TY) \<and> 4 < max_snat (len_of TY)"

lemma vq_width:
  assumes "0 < N"
  shows "0 < bits N" "N < vq_sentinel N" "vq_sentinel N \<le> 2*N"
proof -
  show "0 < bits N" by (subst bits_pos[OF assms]) simp
  show "N < vq_sentinel N" by (rule less_two_power_bits)
  show "vq_sentinel N \<le> 2*N" using bits_pow_le[OF assms] by (simp only: power_Suc; arith)
qed

lemma vq_depth_bound:
  assumes n: "N \<le> V"
  shows "bits N \<le> 2^(8 * band_bits V)"
  unfolding band_levels_pow[symmetric] by (rule order_trans[OF Public_RAM.bits_mono[OF n] bits_le_levels])

lemma vq_capacity_rows:
  assumes size: "length row \<le> m"
  shows "length row < vq_capacity N m"
    "length extra = N \<Longrightarrow> length (row @ extra) < vq_capacity N m"
  using size by (simp only: length_append; arith)+

lemma vq_words_cube:
  assumes n: "0 < N" "N \<le> B" and m: "m \<le> B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "vq_words TYPE('l) N m"
  using n m shape_cube_fit(1)[OF fit] vq_width(3)[OF n(1)] by arith

context word_rows
begin

lemma vq_depth: "bits N \<le> 2^(8 * bandb)"
proof (rule vq_depth_bound)
  have "N = sum (\<lambda>_. 1::nat) V" by simp
  also have "\<dots> \<le> volume" by (rule sum_mono) (simp add: masses_def)
  finally show "N \<le> volume" .
qed

end

context band_csr
begin

lemma vq_diameter:
  shows "0 < N" "2*D \<le> N" "2*D < vq_sentinel N"
proof -
  have size: "card V \<le> N" using card_mono[OF finite_lessThan region] by simp
  show "0 < N" "2*D \<le> N" "2*D < vq_sentinel N"
    using size diam D_upper less_two_power_bits[of N] by arith+
qed

lemma vq_depth_at: "bits N \<le> L \<Longrightarrow> bits N \<le> 2^(8*b)"
  by (simp only: L_band power_mult[symmetric] mult.commute[of b 8])

end

context band_ram
begin

lemma vq_machine:
  assumes C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and m: "m \<le> B" "\<And>out. length (to out) \<le> m"
  shows "vq_words TYPE('l) N m"
    "2 * Suc (Suc N) + 1 < max_snat LENGTH('l)"
    "length (to out) < vq_capacity N m"
    "length extra = N \<Longrightarrow> length (to out @ extra) < vq_capacity N m"
    "2*D + mag (cst @ [0]) < max_snat LENGTH('l)"
proof -
  have bound: "N \<le> B" "2*D + mag cst \<le> B" using C unfolding bconst_def by blast+
  show "vq_words TYPE('l) N m" by (rule vq_words_cube[OF vq_diameter(1) bound(1) m(1) fit])
  show "2 * Suc (Suc N) + 1 < max_snat LENGTH('l)" using bound(1) shape_cube_fit(1)[OF fit] by arith
  show "length (to out) < vq_capacity N m"
    "length extra = N \<Longrightarrow> length (to out @ extra) < vq_capacity N m"
    by (rule vq_capacity_rows[OF m(2)])+
  show "2*D + mag (cst @ [0]) < max_snat LENGTH('l)"
    using bound(2) cube_fit(1)[OF fit] by (simp; arith)
qed

end

context unbounded_compaction
begin

lemma vq_compact:
  shows "0 < rN" "rkw \<le> 2^(8 * band_bits rvol)"
    "length (rto out) < vq_capacity rN (length C)"
    "length extra = rN \<Longrightarrow> length (rto out @ extra) < vq_capacity rN (length C)"
proof -
  interpret S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
    by (rule compact_rows(1))
  show "0 < rN" by (rule S.npos)
  show "rkw \<le> 2^(8 * band_bits rvol)" by (rule vq_depth_bound[OF n_le_vol])
  show "length (rto out) < vq_capacity rN (length C)"
    "length extra = rN \<Longrightarrow> length (rto out @ extra) < vq_capacity rN (length C)"
    by (rule vq_capacity_rows[OF len_to])+
qed

lemma vq_public_words:
  assumes W: "wpub_wide TYPE('l::len2) n A"
  shows "vq_words TYPE('l) rN (length C)"
proof -
  note small = wpub_compact_input_sizes
  have fit: "wpub_size n A \<le> wpub_budget n A"
    by (rule le_trans[OF _ wpub_budget_linear]) (use mult_le_mono1[of "1::nat" 512 "wpub_size n A"] in simp)
  have bounds: "rN \<le> wpub_budget n A" "length C \<le> wpub_budget n A"
    by (rule le_trans[OF _ fit], use small(1,2) in arith)+
  show ?thesis by (rule vq_words_cube[OF vq_compact(1) bounds wpub_budget_cube[OF W]])
qed

end

end
