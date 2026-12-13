section \<open>Setting up the queue on the compact graph\<close>
theory Veb_Setup_W
  imports Veb_Parameters
begin

type_synonym vqconfig = "nat \<times> nat \<times> nat \<times> vqueue"
abbreviation "vqconfig_assn TY \<equiv>
  snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a vq_assn TY"

definition vq_config :: "nat \<Rightarrow> nat \<Rightarrow> vqconfig" where
  "vq_config N m = (vq_sentinel N,bits N,vq_capacity N m,
      vqinit (vq_sentinel N) (bits N) (vq_capacity N m))"

definition wvqsetup :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (vqconfig,ecost) nrest" where
  "wvqsetup TY N m = doN {
     w \<leftarrow> wpub_bits TY N;
     z \<leftarrow> wpub_pow2 TY w;
     ASSERT (N + m < max_snat LENGTH('l) \<and> N + m + 1 < max_snat LENGTH('l));
     c \<leftarrow> SPECc2 ''add'' (+) N m;
     C \<leftarrow> SPECc2 ''add'' (+) c 1;
     q \<leftarrow> wvqinit TY z w C;
     RETURN (z,w,C,q) }"

sepref_register "wvqsetup TYPE('l::len2)"
sepref_def wvqsetup_impl is "uncurry (PR_CONST (wvqsetup TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a vqconfig_assn TYPE('l)"
  unfolding PR_CONST_def wvqsetup_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kvqsetup :: "(char list,nat) acost" where
  "Kvqsetup = (3 *m Kpub_bits) + Kvqinit"

lemma wfR2_Kvqsetup: "wfR2 Kvqsetup"
  by (simp add: Kvqsetup_def wfR2_wpub_bits wfR2_Kvqinit)

lemma wvqsetup_spec:
  assumes N: "0 < N" and fit: "vq_words TYPE('l::len2) N m"
  shows "wvqsetup TYPE('l) N m \<le> SPECT (emb (\<lambda>x. x = vq_config N m)
    (lift_acost ((16*N + m + 5) *m Kvqsetup)))"
proof -
  let ?M = "max_snat LENGTH('l)"
  note width = vq_width[OF N]
  have small: "N < ?M" "2 < ?M" "vq_sentinel N < ?M" "N+m < ?M \<and> N+m+1 < ?M"
    using fit by arith+
  have B: "3 *m Kpub_bits \<le> Kvqsetup" and I: "Kvqinit \<le> Kvqsetup" and V: "Kveb \<le> Kvqsetup"
    unfolding Kvqsetup_def Kvqinit_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  note len = spec_weaken[OF wpub_bits_simr[OF small(1,2), unfolded simr_def tbits_val tbits_time]
    costmult_mono_right[OF B]]
  note sentinel = spec_weaken[OF wveb_pow_spec[OF small(3)] costmult_mono_right[OF V]]
  note add = spec_weaken[OF vadd costmult_mono_right[OF V]]
  note init = spec_weaken[OF wvqinit_spec[OF width(1) order_refl conjunct1[OF conjunct2[OF fit]]
    conjunct2[OF conjunct2[OF fit]]] costmult_mono_right[OF I]]
  show ?thesis unfolding wvqsetup_def vq_config_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF len], hypsubst)
     apply (rule spec_bindK[OF sentinel], hypsubst)
     apply (rule spec_assertK[OF small(4)])
     apply (rule spec_bindK[OF add], hypsubst)+
     apply (rule spec_bindK[OF init], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    using bits_le[of N] width(3) by arith
qed

lemmas wvqsetup_llvm =
  llvm_costed_refinement[OF wvqsetup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqsetup_spec]

definition vq_ready :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqconfig \<Rightarrow> bool" where
  "vq_ready TY N m b data \<longleftrightarrow> (case data of (z,w,C,q) \<Rightarrow>
    z = vq_sentinel N \<and> w = bits N \<and> C = vq_capacity N m \<and>
    N < z \<and> w \<le> 2^(8*b) \<and> vq_words TY N m \<and> vqrep z w C q {#} 0)"

lemma wvqsetup_ready:
  assumes n: "0 < N" and fit: "vq_words TYPE('l::len2) N m" and depth: "bits N \<le> 2^(8*b)"
  shows "wvqsetup TYPE('l) N m \<le> SPECT (emb (vq_ready TYPE('l) N m b)
    (lift_acost ((16*N + m + 5) *m Kvqsetup)))"
  by (rule spec_postK[OF wvqsetup_spec[OF n fit]], hypsubst)
    (simp only: vq_ready_def vq_config_def prod.case vq_width(2)[OF n] depth fit
       vqinit_spec[OF vq_width(1)[OF n] order_refl] simp_thms)

context word_rows
begin

lemma wvqsetup_rows:
  assumes fit: "vq_words TYPE('l::len2) N m"
  shows "wvqsetup TYPE('l) N m \<le> SPECT (emb (vq_ready TYPE('l) N m bandb)
    (lift_acost ((16*N + m + 5) *m Kvqsetup)))"
  by (rule wvqsetup_ready[OF npos fit vq_depth])

end

context unbounded_compaction
begin

text \<open>The number of rows of a compact instance is at most one
  plus its arc count. The bound includes the isolated-source case.\<close>

theorem wvqsetup_public:
  assumes W: "wpub_wide TYPE('l::len2) n A"
  shows "wvqsetup TYPE('l) rN (length C) \<le> SPECT
    (emb (vq_ready TYPE('l) rN (length C) (band_bits rvol))
      (lift_acost ((17 * min (length A) (n*n) + 21) *m Kvqsetup)))"
  by (rule spec_moreK[OF wvqsetup_ready[OF vq_compact(1) vq_public_words[OF W] vq_compact(2)]])
    (use n_le_arcs compact_arc_count in arith)

lemmas wvqsetup_public_llvm =
  llvm_costed_refinement[OF wvqsetup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqsetup_public]

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms wfR2_Kvqsetup wvqsetup_llvm word_rows.wvqsetup_rows
      band_ram.vq_machine unbounded_compaction.vq_compact unbounded_compaction.wvqsetup_public_llvm})
  then () else error "Unexpected oracle in the queue parameter bounds"
\<close>

end
