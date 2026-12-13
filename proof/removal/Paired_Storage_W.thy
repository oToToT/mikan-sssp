section \<open>Two peel ranges sharing one owned record array\<close>
theory Paired_Storage_W
  imports Batch_Clear_W
begin

type_synonym offsets4 = "nat \<times> nat \<times> nat \<times> nat"
type_synonym wstored = "bool \<times> (nat \<times> nat) list \<times> offsets4 \<times> offsets4"
abbreviation "offsets4_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"
abbreviation "wstored_assn TY \<equiv> bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a offsets4_assn TY \<times>\<^sub>a offsets4_assn TY"
type_synonym wcut_buffer = "nat \<times> wstored option list"
abbreviation "wcut_buffer_assn TY \<equiv> wbcw TY \<times>\<^sub>a eoarray_assn (wstored_assn TY)"

definition peel_of :: "bool \<Rightarrow> wstored \<Rightarrow> wcut" where
  "peel_of mid t = (case t of (out,ps,v,u) \<Rightarrow> (out,ps,if mid then u else v))"

lemma peel_dir[simp]: "fst (peel_of mid t) = fst t"
  by (cases t) (simp add: peel_of_def)

lemma peel_pts[simp]: "fst (snd (peel_of mid t)) = fst (snd t)"
  by (cases t) (simp add: peel_of_def)

definition Kwide_pass :: "(char list,nat) acost" where
  "Kwide_pass = Ktarget_ops + Ku"

lemma wfR2_Kwide_pass: "wfR2 Kwide_pass"
  by (simp add: Kwide_pass_def wfR2_Ktarget_ops wfR2_Ku)

lemma pass_costs:
  "Ktarget_ops \<le> Kwide_pass" "Ku \<le> Kwide_pass" "cost ''if'' 1 \<le> Kwide_pass"
  "cost ''add'' 1 \<le> Kwide_pass" "mop_array_nth_cost \<le> Kwide_pass" "mop_array_upd_cost \<le> Kwide_pass"
  "cost'_narray_new 1 \<le> Kwide_pass" "for_it_cost \<le> Kwide_pass" "for_exit_cost \<le> Kwide_pass"
  unfolding Kwide_pass_def by (fast intro: target_ops acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition wstore_cut :: "'l::len2 itself \<Rightarrow> wstored \<Rightarrow> wcut_buffer \<Rightarrow> (wcut_buffer,ecost) nrest" where
  "wstore_cut TY z buf = (case buf of (k,a) \<Rightarrow> doN {
     ASSERT (k + 1 < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''add'' (+) k 1;
     a \<leftarrow> mop_oarray_upd a k z;
     RETURN (n,a) })"

sepref_register "wstore_cut TYPE('l::len2)"

sepref_def wstore_cut_impl is "uncurry (PR_CONST (wstore_cut TYPE('l::len2)))"
  :: "(wstored_assn TYPE('l))\<^sup>d *\<^sub>a (wcut_buffer_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcut_buffer_assn TYPE('l)"
  unfolding PR_CONST_def wstore_cut_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

abbreviation "cut_buffer n zs \<equiv> (length zs, map Some zs @ replicate (n-length zs) None)"

lemma wstore_cut_spec:
  assumes free: "length zs < n" and fit: "n < max_snat LENGTH('l::len2)"
  shows "wstore_cut TYPE('l) z (cut_buffer n zs) \<le> SPECT
    (emb (\<lambda>buf. buf = cut_buffer n (zs@[z])) (lift_acost ((1+(1+0)) *m Kwide_pass)))"
proof -
  let ?buf = "map Some zs @ replicate (n-length zs) None"
  have dst: "length zs < length ?buf" "?buf ! length zs = None" using free by (simp_all add: nth_append)
  have space: "length zs+1 < max_snat LENGTH('l)" using fit free by arith
  have eq: "?buf[length zs := Some z] = map Some (zs@[z]) @ replicate (n-length (zs@[z])) None"
  proof -
    have d: "n - length zs = Suc (n - Suc (length zs))" using free by simp
    show ?thesis unfolding d replicate_Suc
      using list_update_length[of "map Some zs" None "replicate (n-Suc (length zs)) None" "Some z"]
      by simp
  qed
  show ?thesis unfolding wstore_cut_def prod.case
    apply (rule spec_assertK[OF space])
    apply (rule spec_bindK[OF specc2_K[OF pass_costs(4)]], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF dst pass_costs(6)]], hypsubst)
    by (rule spec_retK) (simp only: eq; simp)
qed

end
