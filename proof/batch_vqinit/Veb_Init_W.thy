section \<open>Allocating and freeing a reusable ball queue\<close>
theory Veb_Init_W
  imports Veb_Storage_W
begin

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

end
