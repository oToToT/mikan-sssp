section \<open>Popping the last entry of a growable array\<close>
theory Dyn_Stack
  imports "Mikan_Word_Ops.Dyn"
begin

context
  fixes A :: "'a \<Rightarrow> 'c::llvm_rep \<Rightarrow> assn" and z :: 'a
  assumes INIT: "GEN_ALGO z (is_init A)"
begin

abbreviation "stack_raw_assn \<equiv> array_assn A \<times>\<^sub>a (wn_assn :: _ \<Rightarrow> 'l::len2 word \<Rightarrow> _) \<times>\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)"

lemmas pure_A = A_pure[OF INIT]
lemmas free_A = A_free[OF INIT]

definition dlast :: "'a list \<times> nat \<times> nat \<Rightarrow> ('a, ecost) nrest" where
  "dlast s = (case s of (c, n, cap) \<Rightarrow> doN { ASSERT (0 < n); m \<leftarrow> SPECc2 ''sub'' (-) n 1; mop_array_nth c m })"

definition dpop :: "'a list \<times> nat \<times> nat \<Rightarrow> ('a list \<times> nat \<times> nat, ecost) nrest" where
  "dpop s = (case s of (c, n, cap) \<Rightarrow> doN { ASSERT (0 < n); m \<leftarrow> SPECc2 ''sub'' (-) n 1; RETURN (c, m, cap) })"

lemma dlast_spec:
  assumes "0 < n" "n \<le> length c"
  shows "dlast (c, n, cap) \<le> SPECT (emb (\<lambda>v. v = c ! (n - 1)) (lift_acost (cost ''sub'' 1 + mop_array_nth_cost)))"
  unfolding dlast_def SPECc2_def prod.case mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma dpop_spec:
  assumes "0 < n"
  shows "dpop (c, n, cap) \<le> SPECT (emb (\<lambda>y. y = (c, n - 1, cap)) (lift_acost (cost ''sub'' 1)))"
  unfolding dpop_def SPECc2_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_cost one_enat_def)

sepref_register dlast dpop

sepref_def dlast_impl is "dlast"
  :: "(stack_raw_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  supply pure_A[safe_constraint_rules] free_A[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dlast_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def dpop_impl is "dpop"
  :: "(stack_raw_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d \<rightarrow>\<^sub>a (stack_raw_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)"
  supply pure_A[safe_constraint_rules] free_A[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dpop_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemmas dlast_conc = llvm_costed_refinement[OF dlast_impl.refine[to_hnr, unfolded APP_def], OF dlast_spec]

lemmas dpop_conc = llvm_costed_refinement[OF dpop_impl.refine[to_hnr, unfolded APP_def], OF dpop_spec]

lemma dlast_triple0:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes ne: "xs \<noteq> []"
  shows "llvm_htriple ($lift_acost (cost ''sub'' 1 + mop_array_nth_cost) ** hn_ctxt (dyn_assn A) xs si ** \<box>) (dlast_impl si)
     (\<lambda>r. (EXS v. \<up>(v = last xs) ** A v r) ** hn_ctxt (dyn_assn A) xs si ** \<box>)"
proof (rule dyn_read[OF INIT])
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have n: "0 < n" "n \<le> length c" using c ne by auto
  have ne': "take n c \<noteq> []" using n by (cases c) auto
  have "last (take n c) = take n c ! (n - 1)" using last_conv_nth[OF ne'] n by (simp add: min_def)
  then have e: "c ! (n - 1) = last xs" using c n by simp
  show "llvm_htriple ($lift_acost (cost ''sub'' 1 + mop_array_nth_cost) ** hn_ctxt stack_raw_assn (c, n, cap) si ** \<box>)
      (dlast_impl si) (\<lambda>r. (EXS v. \<up>(v = last xs) ** A v r) ** hn_ctxt stack_raw_assn (c, n, cap) si ** \<box>)"
    unfolding sep_conj_empty using dlast_conc[OF n, of cap si] unfolding e .
qed

lemmas dlast_triple = dlast_triple0[unfolded sep_conj_empty]

lemma dpop_triple0:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes ne: "xs \<noteq> []"
  shows "llvm_htriple ($lift_acost (cost ''sub'' 1) ** hn_ctxt (dyn_assn A) xs si ** \<box>) (dpop_impl si)
     (\<lambda>r. (EXS ys. \<up>(ys = butlast xs) ** dyn_assn A ys r) ** hn_invalid (dyn_assn A) xs si ** \<box>)"
proof (rule dyn_modify[OF INIT, where C = "\<lambda>n cap. cost ''sub'' 1" and N = "\<lambda>n cap. n - 1" and CP = "\<lambda>n cap. cap"
    and Q = "\<lambda>c n cap y. y = (c, n - 1, cap)"])
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have n: "0 < n" using c ne by auto
  show "llvm_htriple ($lift_acost (cost ''sub'' 1) ** hn_ctxt stack_raw_assn (c, n, cap) si ** \<box>) (dpop_impl si)
      (\<lambda>r. (EXS y. \<up>(y = (c, n - 1, cap)) ** stack_raw_assn y r) ** hn_invalid stack_raw_assn (c, n, cap) si ** \<box>)"
    unfolding sep_conj_empty by (rule dpop_conc[OF n])
  have "dphi (n - 1) cap \<le> dphi n cap" unfolding dphi_def by (rule costmult_mono_nat) simp
  then show "cost ''sub'' 1 + dphi (n - 1) cap \<le> cost ''sub'' 1 + dphi n cap"
    by (rule acost_add_mono_nat[OF acost_le_refl])
next
  fix c n cap c2 n2 cap2 assume c: "length c = cap" "n \<le> cap" "xs = take n c" and q: "(c2, n2, cap2) = (c, n - 1, cap)"
  then show "n2 = n - 1 \<and> cap2 = cap \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = butlast xs"
    by (auto simp: butlast_take)
qed

lemmas dpop_triple = dpop_triple0[unfolded sep_conj_empty]

end

definition mop_dlast :: "'a list \<Rightarrow> ('a, ecost) nrest" where
  "mop_dlast xs = doN { ASSERT (xs \<noteq> []); SPECT (emb (\<lambda>v. v = last xs) (lift_acost (cost ''sub'' 1 + mop_array_nth_cost))) }"

definition mop_dpop :: "'a list \<Rightarrow> ('a list, ecost) nrest" where
  "mop_dpop xs = doN { ASSERT (xs \<noteq> []); SPECT (emb (\<lambda>ys. ys = butlast xs) (lift_acost (cost ''sub'' 1))) }"

context
  fixes A :: "'a \<Rightarrow> 'c::llvm_rep \<Rightarrow> assn" and z :: 'a
  assumes INIT: "GEN_ALGO z (is_init A)"
begin

lemma dlast_hfref: "(dlast_impl, mop_dlast) \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dlast_def)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dlast_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

lemma dpop_hfref: "(dpop_impl, mop_dpop) \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d \<rightarrow>\<^sub>a dyn_assn A"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dpop_def)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dpop_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

end

sepref_register mop_dlast mop_dpop
lemmas [sepref_fr_rules] = dlast_hfref dpop_hfref

end
