section \<open>Flat arrays for the next search\<close>
theory Flat_Vertices_W
  imports "Mikan_Local_Call.Local_Call_W"
begin

type_synonym candidate_row = "nat list \<times> nat list \<times> nat"
type_synonym wrows = "(nat list \<times> nat) option list \<times> (nat \<times> nat list) option list"
abbreviation "wrows_assn TY \<equiv> eoarray_assn (vs_assn TY \<times>\<^sub>a snat_assn' TY)
  \<times>\<^sub>a eoarray_assn (snat_assn' TY \<times>\<^sub>a vs_assn TY)"
type_synonym wouter_array = "(nat \<times> nat list) option list"
abbreviation "wouter_array_assn TY \<equiv> eoarray_assn (snat_assn' TY \<times>\<^sub>a vs_assn TY)"

abbreviation "wbcw TY \<equiv> snat_assn' TY"
abbreviation "wbcv TY \<equiv> wgs_nat TY"

type_synonym wflat_vertices = "nat \<times> nat list"

abbreviation "wflat_vertices_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn (snat_assn' TY)"

definition wvs_flat_copy :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (wflat_vertices, ecost) nrest" where
  "wvs_flat_copy TY vs = doN {
    n \<leftarrow> mop_dlen vs;
    out \<leftarrow> nmap TY (snat_assn' TY) 0 n (mop_dnth vs);
    RETURN (n,out) }"

definition wvs_flat_take :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (wflat_vertices, ecost) nrest" where
  "wvs_flat_take TY vs = doN { out \<leftarrow> wvs_flat_copy TY vs; vforget vs; RETURN out }"

sepref_register "wvs_flat_copy TYPE('l::len2)" "wvs_flat_take TYPE('l::len2)"

sepref_def wvs_flat_copy_impl is "PR_CONST (wvs_flat_copy TYPE('l::len2))"
  :: "(vs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wflat_vertices_assn TYPE('l)"
  unfolding PR_CONST_def wvs_flat_copy_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wvs_flat_take_impl is "PR_CONST (wvs_flat_take TYPE('l::len2))"
  :: "(vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wflat_vertices_assn TYPE('l)"
  unfolding PR_CONST_def wvs_flat_take_def
  by sepref

lemma wvs_flat_copy_spec:
  assumes n: "length vs < max_snat LENGTH('l::len2)"
  shows "wvs_flat_copy TYPE('l) vs \<le> SPECT
    (emb (\<lambda>r. r = (length vs,vs)) (lift_acost ((2 * length vs + 1) *m Kflat_copy)))"
proof -
  have M: "simr (=) Kflat_copy (tmap 1 id vs) (nmap TYPE('l) (snat_assn' TYPE('l)) 0 (length vs) (mop_dnth vs))"
  proof (rule tmap_sim[OF refl n, where B=mop_array_nth_cost])
    show "mop_dnth vs i \<le> SPECT (emb (\<lambda>r. r = id (vs ! i)) (lift_acost mop_array_nth_cost))"
      if "i < length vs" for i using stack_nth_spec[OF that] by (simp only: id_apply)
    show "wfR2 mop_array_nth_cost" by simp
    show "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy" by (rule Kflat_copy_loop)
    show "cost'_narray_new (length vs) + for_exit_cost \<le> (length vs + 1) *m Kflat_copy" by (rule Kflat_copy_alloc)
  qed
  have F: "nmap TYPE('l) (snat_assn' TYPE('l)) 0 (length vs) (mop_dnth vs) \<le>
    SPECT (emb (\<lambda>r. r = vs) (lift_acost ((2 * length vs + 1) *m Kflat_copy)))"
    using M unfolding simr_def tmap_eq tick_simps by (simp add: mult_2)
  show ?thesis unfolding wvs_flat_copy_def mop_dlen_bind
    apply (subst add.right_neutral[symmetric, of "(2 * length vs + 1) *m Kflat_copy"])
    apply (rule spec_bind[OF F], hypsubst)
    by (rule Bucket_W.ret_spec)
qed

lemma vforget_ret_flat: "vforget xs = RETURNT ()"
  unfolding vforget_def RETURNT_def by (auto simp: emb'_def fun_eq_iff)

definition Kflat_row :: "(char list, nat) acost" where "Kflat_row = 2 *m Kflat_copy"

lemma wfR2_Kflat_row: "wfR2 Kflat_row"
  unfolding Kflat_row_def by (rule wfR2_costmult[OF wfR2_Kflat_copy])

lemma wvs_flat_take_spec:
  assumes fit: "length vs < max_snat LENGTH('l::len2)"
  shows "wvs_flat_take TYPE('l) vs \<le>
    SPECT (emb (\<lambda>r. r = (length vs,vs)) (lift_acost ((length vs + 1) *m Kflat_row)))"
proof -
  have C: "(2 * length vs + 1) *m Kflat_copy \<le> (length vs + 1) *m Kflat_row"
    unfolding Kflat_row_def costmult_assoc by (rule costmult_mono_left) presburger
  note W = spec_weaken[OF wvs_flat_copy_spec[OF fit] C]
  show ?thesis unfolding wvs_flat_take_def vforget_ret_flat nres_bind_left_identity
    using W by simp
qed

lemmas wvs_flat_take_llvm = llvm_costed_refinement[
  OF wvs_flat_take_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvs_flat_take_spec]

end
