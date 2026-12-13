section \<open>Computing the batched grid on machine words\<close>
theory Batch_Grid_W
  imports "Mikan_Batch_RAM.Batch_Grid" Batch_Setup_W "Mikan_Deep_LLVM.Deep_Wide_Grid_W"
begin

definition wbatch_grid :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (deep_config,ecost) nrest" where
  "wbatch_grid TY L b e tau D = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 12 < max_snat LENGTH('l) \<and>
       b+b < max_snat LENGTH('l) \<and> b+b+4 < max_snat LENGTH('l) \<and>
       12*L < max_snat LENGTH('l) \<and> e+1 < max_snat LENGTH('l));
     twice \<leftarrow> SPECc2 ''add'' (+) b b;
     exponent \<leftarrow> SPECc2 ''add'' (+) twice 4;
     g \<leftarrow> wpub_pow2 TY exponent;
     x \<leftarrow> SPECc2 ''mul'' (*) 12 L;
     ASSERT (g \<noteq> 0);
     y \<leftarrow> SPECc2 ''udiv'' (div) x g;
     h \<leftarrow> SPECc2 ''add'' (+) e 1;
     ASSERT (h*y < max_snat LENGTH('l) \<and> tau+h*y < max_snat LENGTH('l) \<and>
       tau+h*y+tau < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''mul'' (*) h y;
     j \<leftarrow> SPECc2 ''add'' (+) tau t;
     n \<leftarrow> SPECc2 ''add'' (+) j tau;
     ASSERT (4*n < max_snat LENGTH('l) \<and> 4*n*g < max_snat LENGTH('l) \<and> 4*n \<noteq> 0);
     f \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     den \<leftarrow> SPECc2 ''mul'' (*) f g;
     peel \<leftarrow> SPECc2 ''udiv'' (div) D f;
     RETURN (g,n,den,peel) }"

sepref_register "wbatch_grid TYPE('l::len2)"

sepref_def wbatch_grid_impl is "uncurry4 (PR_CONST (wbatch_grid TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a deep_config_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_grid_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wbatch_grid_simr:
  assumes m: "tmag (tbatch_grid L b e tau D) \<le> B"
    and tau: "0 < tau"
    and fit: "B < max_snat LENGTH('l::len2)" "12 < max_snat LENGTH('l)"
  shows "simr (=) Kwide_grid (tbatch_grid L b e tau D) (wbatch_grid TYPE('l) L b e tau D)"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?g = "(2::nat)^(b+b+4)"
  let ?t = "(e+1) * (12*L div ?g)"
  let ?n = "tau+?t+tau"
  have bounds: "b+b < ?M" "b+b+4 < ?M" "12*L < ?M" "e+1 < ?M" "?g < ?M"
    "?t < ?M" "tau+?t < ?M" "?n < ?M" "4*?n < ?M" "4*?n*?g < ?M"
    using m[unfolded tbatch_grid_def tick_simps tmag_simps mag_simps max.bounded_iff]
    by (intro le_less_trans[OF _ fit(1)], blast)+
  have four: "4 < ?M" using fit(2) by linarith
  have pos: "?g \<noteq> 0" "4*?n \<noteq> 0" using tau by simp_all
  have shift: "b+b+4 < LENGTH('l)" using bounds(5) unfolding max_snat_def by simp
  have K: "cost ''add'' 1 \<le> Kwide_grid" "cost ''shl'' 1 \<le> Kwide_grid"
    "cost ''mul'' 1 \<le> Kwide_grid" "cost ''udiv'' 1 \<le> Kwide_grid"
    unfolding Kwide_grid_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have power: "wpub_pow2 TYPE('l) (b+b+4) \<le>
    SPECT (emb (\<lambda>x. x = ?g) (lift_acost (1 *m Kwide_grid)))"
    unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF shift bounds(5)])
    using specc2_K[OF K(2), of "(<<)" "1::nat" "b+b+4"] by (simp only: wpub_shift_one)
  show ?thesis unfolding simr_def tbatch_grid_def wbatch_grid_def tick_simps
    apply (rule spec_assertK, intro conjI four fit(2) bounds)
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)+
    apply (rule spec_bindK[OF power], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_assertK[OF pos(1)])
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
    apply (rule spec_assertK, intro conjI bounds)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)+
    apply (rule spec_assertK, intro conjI bounds pos)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    by (rule spec_retK) simp
qed

lemmas wbatch_grid_llvm =
  llvm_costed_refinement[OF wbatch_grid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wbatch_grid_simr[unfolded simr_def tbatch_grid_time]]

context band_ram
begin

lemma wbatch_grid_result:
  assumes C: "bconst B" and large: "6 \<le> b" "e = batch_exponent b"
    and T: "0 < T" "T \<le> Tm"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
  defines "n \<equiv> capped_count L B.bG (Suc e)"
  shows "wbatch_grid TYPE('l) L b e (2^e) D \<le>
    SPECT (emb (\<lambda>x. x = (B.bG,n,4*B.bG*n,D div (4*n))) (lift_acost (12 *m Kwide_grid)))"
proof -
  have small: "B < max_snat LENGTH('l)" "12 < max_snat LENGTH('l)"
    using cube_fit(1)[OF fit] shape_cube_fit(2)[OF fit] by linarith+
  have tau: "(0::nat) < 2^e" by simp
  show ?thesis using wbatch_grid_simr[OF tbatch_grid_mag[OF C large T] tau small]
    by (simp only: n_def simr_def tbatch_grid_time tbatch_grid_value eq_commute)
qed

lemmas wbatch_grid_result_llvm =
  llvm_costed_refinement[OF wbatch_grid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbatch_grid_result]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wbatch_grid_llvm wwide_grid_credits wfR2_Kwide_grid
      band_ram.wbatch_grid_result_llvm})
  then () else error "Unexpected oracle in the LLVM batched grid"
\<close>

end
