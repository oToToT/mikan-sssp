section \<open>Array storage for the ball queue\<close>
theory Veb_Init_W
  imports Veb_Address_W
begin

subsection \<open>Allocating and freeing a reusable ball queue\<close>

text \<open>The tree and heads have space for all keys. The record
  capacity bounds successful pushes in a single search, including
  its seeds. The search resets the queue without reallocating it.\<close>

lemma vq_record_init[sepref_gen_algo_rules]:
  "GEN_ALGO (snat_const TYPE('l::len2) 0,snat_const TYPE('l) 0) (is_init (wpair_assn TYPE('l)))"
  using is_init_snat2[where 'l='l] by simp

subsection \<open>Queue dimensions from the compact graph\<close>

lemma bits_pow_le: "0 < n \<Longrightarrow> 2 ^ Suc (bits n) \<le> 4 * n"
proof -
  assume n: "0 < n"
  have step: "bits n = Suc (bits n - 1)" using bits_pos[OF n] by simp
  have "2 ^ Suc (bits n) = (4::nat) * 2 ^ (bits n - 1)"
    by (subst step) (simp add: power_Suc mult.assoc[symmetric])
  also have "\<dots> \<le> 4 * n" by (rule mult_le_mono2[OF two_power_bits_le[OF n]])
  finally show ?thesis .
qed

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

end
