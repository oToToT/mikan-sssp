section \<open>The bit length of the queue key\<close>
theory Veb_Setup_W
  imports Veb_Init_W
begin

text \<open>\<open>tbits\<close> halves in a step of its own and recurses on the half.\<close>

declare tbind_cong [fundef_cong]

fun tbits :: "nat \<Rightarrow> nat tick" where
  "tbits 0 = step 1 0"
| "tbits (Suc x) = do { h \<leftarrow> step 1 (Suc x div 2); b \<leftarrow> tbits h; tret (Suc b) }"

declare tbind_cong [fundef_cong del]

lemma tbits_val: "tval (tbits x) = bits x"
proof (induction x rule: tbits.induct)
  case (2 x)
  have "tval (tbits (Suc x div 2)) = bits (Suc x div 2)" by (rule 2) simp
  then show ?case using bits_pos[of "Suc x"] by simp
qed simp

lemma tbits_time: "ttime (tbits x) = bits x + 1"
proof (induction x rule: tbits.induct)
  case (2 x)
  have "ttime (tbits (Suc x div 2)) = bits (Suc x div 2) + 1" by (rule 2) simp
  then show ?case using bits_pos[of "Suc x"] by simp
qed simp

definition wpub_bits_guard :: "nat \<times> nat \<Rightarrow> (bool,ecost) nrest" where
  "wpub_bits_guard s = (case s of (x,c) \<Rightarrow> SPECc2 ''icmp_slt'' (<) 0 x)"

definition wpub_bits_step :: "'l::len2 itself \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wpub_bits_step TY s = (case s of (x,c) \<Rightarrow> doN {
      ASSERT (2 < max_snat LENGTH('l) \<and> c+1 < max_snat LENGTH('l));
      xn \<leftarrow> SPECc2 ''udiv'' (div) x 2;
      cn \<leftarrow> SPECc2 ''add'' (+) c 1;
      RETURN (xn,cn) })"

definition wpub_bits :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_bits TY x = doN {
      (_,c) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) wpub_bits_guard (wpub_bits_step TY) (x,0);
      RETURN c }"

sepref_register "wpub_bits_step TYPE('l::len2)" "wpub_bits TYPE('l::len2)"

sepref_def wpub_bits_step_impl is "PR_CONST (wpub_bits_step TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_bits_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_bits_impl is "PR_CONST (wpub_bits TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_bits_def wpub_bits_guard_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_bits :: "(char list,nat) acost" where
  "Kpub_bits = (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1)
      + (cost ''udiv'' 1 + cost ''add'' 1)"

lemma Kpub_bits_parts:
  "cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> Kpub_bits"
  "cost ''udiv'' 1 \<le> Kpub_bits" "cost ''add'' 1 \<le> Kpub_bits"
  unfolding Kpub_bits_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_bits: "wfR2 Kpub_bits"
  unfolding Kpub_bits_def by simp

lemma wpub_bits_cond_spec:
  "wpub_bits_guard s \<le> SPECT [(0 < fst s) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]"
  unfolding wpub_bits_guard_def SPECc2_def
  by (cases s) (rule gwp_specifies_I; refine_vcg \<open>-\<close>; simp add: lift_acost_cost one_enat_def lift_acost_zero)

lemma wpub_bits_step_spec:
  assumes F: "2 < max_snat LENGTH('l::len2)" "c+1 < max_snat LENGTH('l)"
  shows "wpub_bits_step TYPE('l) (x,c) \<le> SPECT
     (emb (\<lambda>r. r = (x div 2,Suc c)) (lift_acost (2 *m Kpub_bits)))"
proof -
  have e0: "(2::nat) = 1+(1+0)" by simp
  have e: "2 *m Kpub_bits = (1+(1+0)) *m Kpub_bits" by (rule arg_cong[OF e0])
  show ?thesis unfolding wpub_bits_step_def prod.case e
    apply (rule spec_assertK[OF conjI[OF F(1) F(2)]])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_bits_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_bits_parts(3)]], hypsubst)
    by (rule spec_retK[where n=0]) simp
qed

theorem wpub_bits_simr:
  assumes W: "x < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "simr (=) (3 *m Kpub_bits) (tbits x) (wpub_bits TYPE('l) x)"
proof -
  let ?K = Kpub_bits
  let ?s = "(x,0::nat)"
  let ?I = "\<lambda>(z,c). c + bits z = bits x"
  let ?P = "\<lambda>q. (3 * bits (fst q)) *m ?K"
  let ?C = "cost ''icmp_slt'' 1"
  let ?Q = "?C + cost ''if'' 1 + cost ''call'' 1"
  let ?body = "wpub_bits_step TYPE('l)"
  let ?L = "monadic_WHILEIT (\<lambda>_. True) wpub_bits_guard ?body ?s"
  have L: "?L \<le> SPECT (emb (\<lambda>q. ?I q \<and> \<not>0 < fst q) (lift_acost (?P ?s + ?Q)))"
  proof (rule while_rule[where I="?I" and g="\<lambda>q. 0 < fst q" and E="?P" and Cc="?C" and B="\<lambda>_. 2 *m ?K"])
    show "?I ?s" by simp
    show "wfR2 (?P q)" for q by (rule wfR2_costmult[OF wfR2_Kpub_bits])
    fix q assume inv: "?I q"
    show "wpub_bits_guard q \<le> SPECT [(0 < fst q) \<mapsto> lift_acost ?C]" by (rule wpub_bits_cond_spec)
  next
    fix q assume inv: "?I q" and go: "0 < fst q"
    obtain z c where q: "q = (z,c)" by (cases q)
    let ?q = "(z div 2,Suc c)"
    have pos: "0 < z" using go unfolding q by simp
    have remain: "bits z = Suc (bits (z div 2))" by (rule bits_pos[OF pos])
    have c: "c+1 < max_snat LENGTH('l)"
      using remain bits_le[of x] inv[unfolded q prod.case] W(1) by presburger
    have I': "?I ?q" using inv remain unfolding q by simp
    have C: "?C + 2 *m ?K + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m ?K"
    proof -
      have eq: "(3::nat) = 2+1" by simp
      show ?thesis unfolding eq costmult_add_left costmult_one
        using acost_add_mono_nat[OF acost_le_refl Kpub_bits_parts(1), of "2 *m ?K"] by (simp add: add_ac)
    qed
    have pieces: "3 * bits z = 3 * bits (z div 2) + 3" using remain by presburger
    have eq: "?P q = ?P ?q + 3 *m ?K" unfolding q fst_conv pieces costmult_add_left ..
    have D: "?P ?q + (?C + 2 *m ?K + cost ''if'' 1 + cost ''call'' 1) \<le> ?P q"
      unfolding eq by (rule acost_add_mono_nat[OF acost_le_refl C])
    show "?body q \<le> SPECT (emb (\<lambda>r. ?I r \<and>
         ?P r + (?C + 2 *m ?K + cost ''if'' 1 + cost ''call'' 1) \<le> ?P q) (lift_acost (2 *m ?K)))"
      unfolding q
      apply (rule spec_postK[OF wpub_bits_step_spec[OF W(2) c]])
      using I' D unfolding q by auto
  qed
  have H: "?L \<le> SPECT (emb (\<lambda>q. snd q = bits x) (lift_acost (?P ?s + ?Q)))"
  proof (rule spec_postK[OF L])
    fix q assume i: "?I q \<and> \<not>0 < fst q"
    show "snd q = bits x" using i by (cases q) auto
  qed
  have rate: "?P ?s + ?Q \<le> (3 * bits x + 1) *m ?K"
    unfolding fst_conv costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kpub_bits_parts(1)])
  have R: "wpub_bits TYPE('l) x \<le> SPECT (emb (\<lambda>r. r = bits x) (lift_acost (((3 * bits x + 1)+0) *m ?K)))"
    unfolding wpub_bits_def
    apply (rule spec_bindK[OF spec_weaken[OF H rate]])
    apply (simp only: case_prod_beta)
    by (rule spec_retK[where n=0]) (rule refl)
  show ?thesis unfolding simr_def tbits_val tbits_time costmult_assoc
    by (rule spec_moreK[OF R]) presburger
qed

lemmas wpub_bits_llvm =
  llvm_costed_refinement[OF wpub_bits_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_bits_simr[unfolded simr_def]]

lemma wfR2_wpub_bits: "wfR2 (3 *m Kpub_bits)"
  by (rule wfR2_costmult[OF wfR2_Kpub_bits])

subsection \<open>Setting up the queue on the compact graph\<close>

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
