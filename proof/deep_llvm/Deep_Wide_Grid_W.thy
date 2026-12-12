section \<open>Computing a wide grid on machine words\<close>
theory Deep_Wide_Grid_W
  imports "Mikan_Deep_RAM.Deep_Wide_Grid" Deep_Setup_W "Mikan_Word_Ops.Shape_W"
begin

definition wwide_grid :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (deep_config,ecost) nrest" where
  "wwide_grid TY L b e tau D = doN {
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
       tau+h*y+1 < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''mul'' (*) h y;
     j \<leftarrow> SPECc2 ''add'' (+) tau t;
     n \<leftarrow> SPECc2 ''add'' (+) j 1;
     ASSERT (4*n < max_snat LENGTH('l) \<and> 4*n*g < max_snat LENGTH('l) \<and> 4*n \<noteq> 0);
     f \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     den \<leftarrow> SPECc2 ''mul'' (*) f g;
     peel \<leftarrow> SPECc2 ''udiv'' (div) D f;
     RETURN (g,n,den,peel) }"

sepref_register "wwide_grid TYPE('l::len2)"

sepref_def wwide_grid_impl is "uncurry4 (PR_CONST (wwide_grid TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a deep_config_assn TYPE('l)"
  unfolding PR_CONST_def wwide_grid_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kwide_grid :: "(char list,nat) acost" where
  "Kwide_grid = cost ''add'' 1 + cost ''shl'' 1 + cost ''mul'' 1 + cost ''udiv'' 1"

lemma wfR2_Kwide_grid: "wfR2 Kwide_grid"
  unfolding Kwide_grid_def by simp

lemma wwide_grid_simr:
  assumes m: "tmag (twide_grid L b e tau D) \<le> B"
    and fit: "B < max_snat LENGTH('l::len2)" "12 < max_snat LENGTH('l)"
  shows "simr (=) Kwide_grid (twide_grid L b e tau D) (wwide_grid TYPE('l) L b e tau D)"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?g = "(2::nat)^(b+b+4)"
  let ?t = "(e+1) * (12*L div ?g)"
  let ?n = "tau+?t+1"
  have bounds: "b+b < ?M" "b+b+4 < ?M" "12*L < ?M" "e+1 < ?M" "?g < ?M"
    "?t < ?M" "tau+?t < ?M" "?n < ?M" "4*?n < ?M" "4*?n*?g < ?M"
    using m[unfolded twide_grid_def tick_simps tmag_simps mag_simps max.bounded_iff]
    by (intro le_less_trans[OF _ fit(1)], blast)+
  have four: "4 < ?M" using fit(2) by linarith
  have pos: "?g \<noteq> 0" "4*?n \<noteq> 0" by simp_all
  have shift: "b+b+4 < LENGTH('l)" using bounds(5) unfolding max_snat_def by simp
  have K: "cost ''add'' 1 \<le> Kwide_grid" "cost ''shl'' 1 \<le> Kwide_grid"
    "cost ''mul'' 1 \<le> Kwide_grid" "cost ''udiv'' 1 \<le> Kwide_grid"
    unfolding Kwide_grid_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have power: "wpub_pow2 TYPE('l) (b+b+4) \<le>
    SPECT (emb (\<lambda>x. x = ?g) (lift_acost (1 *m Kwide_grid)))"
    unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF shift bounds(5)])
    using specc2_K[OF K(2), of "(<<)" "1::nat" "b+b+4"] by (simp only: wpub_shift_one)
  show ?thesis unfolding simr_def twide_grid_def wwide_grid_def tick_simps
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

lemmas wwide_grid_llvm =
  llvm_costed_refinement[OF wwide_grid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wwide_grid_simr[unfolded simr_def twide_grid_time]]

lemma wwide_grid_credits:
  "Sum_any (the_acost (12 *m Kwide_grid)) = 48"
  unfolding Kwide_grid_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

context candidate_attempt
begin

lemma wsaved_grid:
  assumes C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
  shows "wwide_grid TYPE('l) L b e (2^e) D \<le>
    SPECT (emb (\<lambda>x. x = (B.bG,wide_count,wide_den,wide_peel)) (lift_acost (12 *m Kwide_grid)))"
proof -
  have pos: "0 < G.vol P" using G.vol_pos[OF P(1,2)] by simp
  have t: "G.vol P \<le> Tm" using G.vol_mono[OF P(1) subset_refl] Tm by linarith
  have small: "B < max_snat LENGTH('l)" "12 < max_snat LENGTH('l)"
    using cube_fit(1)[OF fit] shape_cube_fit(2)[OF fit] by linarith+
  show ?thesis using wwide_grid_simr[OF twide_grid_mag[OF C large pos t] small]
    by (simp only: simr_def twide_grid_time twide_grid_value eq_commute)
qed

lemmas wsaved_grid_llvm =
  llvm_costed_refinement[OF wwide_grid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wsaved_grid]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wwide_grid_llvm wwide_grid_credits wfR2_Kwide_grid
      candidate_attempt.wsaved_grid_llvm})
  then () else error "Unexpected oracle in the LLVM grid"
\<close>

end
