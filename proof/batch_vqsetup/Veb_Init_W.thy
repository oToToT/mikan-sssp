section \<open>Array storage for the ball queue\<close>
theory Veb_Init_W
  imports "Mikan_Batch_Vops.Veb_Address_W" "Mikan_Deep_RAM.Deep_Input_Bill"
begin

hide_const (open) Correctness.cost

definition Kflat_copy :: "(char list, nat) acost" where
  "Kflat_copy = (mop_array_nth_cost + mop_array_upd_cost + for_it_cost) + (cost'_narray_new 1 + for_exit_cost)"

lemma wfR2_Kflat_copy: "wfR2 Kflat_copy"
  unfolding Kflat_copy_def for_it_cost_def for_exit_cost_def by simp

lemma Kflat_copy_loop:
  "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy"
  unfolding costmult_one Kflat_copy_def by (rule acost_le_add_right_trans[OF acost_le_refl])

lemma Kflat_copy_alloc:
  "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m Kflat_copy"
proof -
  have D: "for_exit_cost \<le> (n + 1) *m for_exit_cost"
    using costmult_mono_left[of 1 "n+1" for_exit_cost] by (simp add: costmult_one)
  have "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m cost'_narray_new 1 + (n + 1) *m for_exit_cost"
    by (rule acost_add_mono_nat[OF narray_new_K[OF acost_le_refl] D])
  also have "\<dots> = (n + 1) *m (cost'_narray_new 1 + for_exit_cost)"
    by (rule costmult_add_distrib[symmetric])
  also have "\<dots> \<le> (n + 1) *m Kflat_copy"
    unfolding Kflat_copy_def by (rule costmult_mono_right[OF acost_le_add_left])
  finally show ?thesis .
qed

abbreviation "vq_assn T \<equiv> wgs_nat T \<times>\<^sub>a wgs_nat T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a array_assn (wpair_assn T)"

subsection \<open>Allocating and freeing a reusable ball queue\<close>

text \<open>The tree and heads have space for all keys. The record
  capacity bounds successful pushes in a single search, including
  its seeds. The search resets the queue without reallocating it.\<close>

definition wvqinit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqinit TY z w C = doN {
    m \<leftarrow> wveb_space TY w;
    l \<leftarrow> wpub_pow2 TY w;
    a \<leftarrow> nmap TY (snat_assn' TY) 0 m (\<lambda>_. RETURN z);
    h \<leftarrow> mop_array_new (snat_assn' TY) 0 l;
    r \<leftarrow> mop_array_new (wpair_assn TY) (0,0) C;
    RETURN (a,h,0,r) }"

definition wvqfree :: "'l::len2 itself \<Rightarrow> vqueue \<Rightarrow> (unit,ecost) nrest" where
  "wvqfree TY q = (case q of (a,h,n,r) \<Rightarrow> doN {
    mop_free a; mop_free h; mop_free r; RETURN () })"

sepref_register "wvqinit TYPE('l::len2)" "wvqfree TYPE('l::len2)"

lemma vq_record_init[sepref_gen_algo_rules]:
  "GEN_ALGO (snat_const TYPE('l::len2) 0,snat_const TYPE('l) 0) (is_init (wpair_assn TYPE('l)))"
  using is_init_snat2[where 'l='l] by simp

sepref_def wvqinit_impl is "uncurry2 (PR_CONST (wvqinit TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqinit_def nmap_def wfor_def nres_bind_left_identity
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wvqfree_impl is "PR_CONST (wvqfree TYPE('l::len2))"
  :: "(vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wvqfree_def by sepref_solver

definition Kvqinit :: "(char list,nat) acost" where
  "Kvqinit = Kveb + Kflat_copy"

lemma wfR2_Kvqinit: "wfR2 Kvqinit"
  by (simp add: Kvqinit_def wfR2_Kveb wfR2_Kflat_copy)

lemma wvqfree_ret: "wvqfree TYPE('l::len2) q = RETURNT ()"
  by (cases q) (simp add: wvqfree_def mop_free_def nres_bind_left_identity)

lemma wvqfree_spec:
  "wvqfree TYPE('l::len2) q \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost (0 *m Kvqinit)))"
  unfolding wvqfree_ret by (rule spec_retK, rule refl)

lemma vqfill_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
  shows "nmap TYPE('l) (snat_assn' TYPE('l)) 0 n (\<lambda>_. RETURN z) \<le>
    SPECT (emb (\<lambda>r. r = replicate n z) (lift_acost ((2*n+1) *m Kflat_copy)))"
proof -
  let ?xs = "replicate n (z::nat)"
  have M: "sim Kflat_copy (tmap 1 id ?xs) (nmap TYPE('l) (snat_assn' TYPE('l)) 0 n (\<lambda>_. RETURN z))"
  proof (rule tmap_sim[OF length_replicate[symmetric] n, where B="1 *m mop_array_nth_cost"])
    show "RETURNT z \<le> SPECT (emb (\<lambda>r. r=id (?xs!i)) (lift_acost (1 *m mop_array_nth_cost)))"
      if "i < n" for i by (rule spec_retK) (simp add: that)
    show "wfR2 (1 *m mop_array_nth_cost)" by (simp add: costmult_one)
    show "1 *m mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy"
      using Kflat_copy_loop by (simp only: costmult_one)
    show "cost'_narray_new n + for_exit_cost \<le> (n+1) *m Kflat_copy" by (rule Kflat_copy_alloc)
  qed
  show ?thesis using M unfolding sim_def tmap_eq tick_simps by (simp add: mult_2)
qed

lemma wvqinit_spec:
  assumes w: "0 < w" and z: "2^w \<le> z"
    and fit: "3*z < max_snat LENGTH('l::len2)" "4 < max_snat LENGTH('l)"
  shows "wvqinit TYPE('l) z w C \<le> SPECT (emb (\<lambda>q. q = vqinit z w C)
      (lift_acost ((7 * 2^w + C) *m Kvqinit)))"
proof -
  have room: "vfits TYPE('l) z ([]::nat list)" using fit by simp
  have pow: "2^w < max_snat LENGTH('l)" using fit z by linarith
  have fitm: "vspace w < max_snat LENGTH('l)" using vspace_eq[OF w] fit z by linarith
  have work: "Kveb \<le> Kvqinit" and loop: "Kflat_copy \<le> Kvqinit"
    unfolding Kvqinit_def by (rule acost_le_add_right_trans[OF acost_le_refl], rule acost_le_add_left)
  have alloc: "cost'_narray_new 1 \<le> Kvqinit"
    unfolding Kvqinit_def Kflat_copy_def
    by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  note fill = spec_weaken[OF vqfill_spec[OF fitm] costmult_mono_right[OF loop]]
  note space = spec_weaken[OF wveb_space_spec[OF w z room] costmult_mono_right[OF work]]
  note keys = spec_weaken[OF wveb_pow_spec[OF pow] costmult_mono_right[OF work]]
  note new = spec_weaken[OF array_new_spec narray_new_K[OF alloc]]
  show ?thesis unfolding wvqinit_def vqinit_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF space], hypsubst)
     apply (rule spec_bindK[OF keys], hypsubst)
     apply (rule spec_bindK[OF fill], hypsubst)
     apply (rule spec_bindK[OF new], hypsubst)+
     apply (rule spec_retK[where n=0], rule refl)
    using vspace_eq[OF w] by linarith
qed

lemmas wvqinit_llvm =
  llvm_costed_refinement[OF wvqinit_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqinit_spec]

lemmas wvqfree_llvm =
  llvm_costed_refinement[OF wvqfree_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqfree_spec]

ML \<open>
  if null (Thm_Deps.all_oracles @{thms wfR2_Kvqinit wvqinit_llvm wvqfree_llvm})
  then () else error "Unexpected oracle in ball queue initialization"
\<close>

subsection \<open>Queue dimensions from the compact graph\<close>

text \<open>The tree depends on the compact vertex count N. An extra
  source can add N edges, all of weight zero, and the new sink can
  hold the unused suffix of that row. Neither vertex increases the
  search radius. The record array has space for the initial source
  and one insertion per edge, including the entire reserved row.\<close>

lemma bits_pow_le: "0 < n \<Longrightarrow> 2 ^ Suc (bits n) \<le> 4 * n"
proof -
  assume n: "0 < n"
  have step: "bits n = Suc (bits n - 1)" using bits_pos[OF n] by simp
  have "2 ^ Suc (bits n) = (4::nat) * 2 ^ (bits n - 1)"
    by (subst step) (simp add: power_Suc mult.assoc[symmetric])
  also have "\<dots> \<le> 4 * n" by (rule mult_le_mono2[OF two_power_bits_le[OF n]])
  finally show ?thesis .
qed

abbreviation "wpub_size n A \<equiv> n + length A + mag A + 2"
abbreviation "wpub_budget n A \<equiv> (2::nat)^62 * wpub_size n A ^ 4"

definition wpub_wide :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "wpub_wide TY n A \<longleftrightarrow> (2::nat)^189 * wpub_size n A ^ 12 < max_snat LENGTH('l)"

lemma wpub_wide_from_bits:
  assumes W: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "wpub_wide TYPE('l) n A"
proof -
  let ?x = "wpub_size n A"
  let ?b = "bits ?x"
  have X: "?x < (2::nat)^?b" by (rule less_two_power_bits)
  have b: "?x ^ 12 < ((2::nat)^?b) ^ 12"
    by (rule power_strict_mono[OF X]) simp_all
  have "(2::nat)^189 * ?x ^ 12 < 2^189 * (2^?b)^12"
    by (rule mult_strict_left_mono[OF b]) simp
  also have "\<dots> = 2^(189+12*?b)"
    by (simp only: power_mult[symmetric] power_add[symmetric] mult.commute)
  also have "\<dots> \<le> max_snat LENGTH('l)"
    unfolding max_snat_def by (rule power_increasing) (use W in presburger, simp)
  finally show ?thesis unfolding wpub_wide_def .
qed

lemma wpub_budget_linear:
  "512 * wpub_size n A \<le> wpub_budget n A"
proof -
  let ?x = "wpub_size n A"
  have x: "1 \<le> ?x" by simp
  have X: "?x^1 \<le> ?x^4" by (rule power_increasing[OF _ x]) simp
  have Q: "?x \<le> ?x^4" using X by simp
  show ?thesis by (rule mult_le_mono[OF _ Q]) simp_all
qed

lemma wpub_budget_cube:
  assumes W: "wpub_wide TYPE('l::len2) n A"
  shows "(wpub_budget n A + 8) * (wpub_budget n A + 8) * (wpub_budget n A + 8) < max_snat LENGTH('l)"
proof -
  let ?x = "wpub_size n A"
  let ?B = "wpub_budget n A"
  have x1: "1 \<le> ?x" by simp
  have hx: "512*1 \<le> 512 * ?x" by (rule mult_le_mono2[OF x1])
  have "8 \<le> (512*1::nat)" by simp
  then have big: "8 \<le> ?B" by (rule le_trans[OF _ le_trans[OF hx wpub_budget_linear]])
  have D: "?B + 8 \<le> 2 * ?B" unfolding mult_2 by (rule add_left_mono[OF big])
  have "(?B+8) * (?B+8) * (?B+8) \<le> (2*?B)*(2*?B)*(2*?B)"
    by (intro mult_le_mono D)
  also have "\<dots> = (2 * ?B)^3" by (simp add: power3_eq_cube)
  also have "\<dots> = (2^63 * ?x^4)^3" by (simp only: mult.assoc[symmetric]) simp
  also have "\<dots> = (2::nat)^189 * ?x^12" by (simp only: power_mult_distrib power_mult[symmetric]) simp
  also have "\<dots> < max_snat LENGTH('l)" using W unfolding wpub_wide_def .
  finally show ?thesis .
qed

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
  note small = compact_vertex_count compact_arc_count
  have fit: "wpub_size n A \<le> wpub_budget n A"
    by (rule le_trans[OF _ wpub_budget_linear]) (use mult_le_mono1[of "1::nat" 512 "wpub_size n A"] in simp)
  have bounds: "rN \<le> wpub_budget n A" "length C \<le> wpub_budget n A"
    by (rule le_trans[OF _ fit], use small(1,2) in arith)+
  show ?thesis by (rule vq_words_cube[OF vq_compact(1) bounds wpub_budget_cube[OF W]])
qed

end

end
