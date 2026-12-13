theory Aligned_Init_W
  imports "Mikan_Batch_Vseed.Veb_Rows_W" "Mikan_Batch_Vqsetup.Veb_Setup_W"
begin

section \<open>Initialising the table in increasing length order\<close>

definition waqfill :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "waqfill TY i g = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     small \<leftarrow> SPECc2 ''icmp_slt'' (<) i 4;
     a \<leftarrow> MIf small (RETURN 1) (doN {
       j \<leftarrow> SPECc2 ''udiv'' (div) i 2;
       h \<leftarrow> mop_array_nth g j;
       ASSERT (2*h < max_snat LENGTH('l));
       SPECc2 ''mul'' (*) 2 h });
     mop_array_upd g i a }"

sepref_register "waqfill TYPE('l::len2)"
sepref_def waqfill_impl is "uncurry (PR_CONST (waqfill TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_nat TYPE('l)"
  unfolding PR_CONST_def waqfill_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition grains_done where
  "grains_done n i g \<longleftrightarrow> length g = n \<and> (\<forall>j<i. g!j = grain j)"

lemma waqfill_spec:
  assumes i: "i<n" and fit: "n < max_snat LENGTH('l::len2)" "4 < max_snat LENGTH('l)"
    and g: "grains_done n i g"
  shows "waqfill TYPE('l) i g \<le> SPECT (emb (grains_done n (Suc i)) (lift_acost (6 *m Kveb)))"
proof -
  have len: "length g=n" using g unfolding grains_done_def by simp
  have ix: "i < length g" "i div 2 < length g" using len i by arith+
  have big: "grain i = 2*(g!(i div 2))" if "\<not> i<4"
  proof -
    have "i div 2 < i" using that by arith
    then have "g!(i div 2)=grain (i div 2)" using g unfolding grains_done_def by blast
    then show ?thesis using grain_double[of i] that by simp
  qed
  have bound: "2*(g!(i div 2)) < max_snat LENGTH('l)" if "\<not> i<4"
    using grain_half[of i] big[OF that] fit i that by arith
  have upd: "grains_done n (Suc i) (g[i:=grain i])"
    using g i unfolding grains_done_def by (auto simp: nth_list_update less_Suc_eq)
  show ?thesis unfolding waqfill_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use fit in arith)
     apply (rule spec_bindK[OF va_lt], hypsubst)
     apply (rule spec_bindK[where P="\<lambda>a. a = grain i"])
      apply (rule vif[where n="1+(1+1)"])
       apply (rule spec_retK, simp add: grain_small)
      apply (rule spec_bindK[OF vdiv], hypsubst)
      apply (rule spec_bindK[OF vnth[OF ix(2)]], hypsubst)
      apply (rule spec_assertK, rule bound, assumption)
      apply (rule spec_postK[OF vmul], hypsubst, rule sym, rule big, assumption)
     apply hypsubst
     apply (rule spec_postK[OF vstore[OF ix(1)]], simp add: upd)
    by simp
qed

definition Kaqinit :: "(char list,nat) acost" where
  "Kaqinit = 6 *m Kveb + for_it_cost + for_exit_cost + cost'_narray_new 1"

lemma wfR2_Kaqinit: "wfR2 Kaqinit"
  unfolding Kaqinit_def using wfR2_costmult[OF wfR2_Kveb, of 6] by (simp add: for_it_cost_def for_exit_cost_def)

lemma aqinit_parts:
  "6 *m Kveb + for_it_cost \<le> Kaqinit"
  "for_exit_cost \<le> Kaqinit" "cost'_narray_new 1 \<le> Kaqinit" "Kveb \<le> Kaqinit"
  unfolding Kaqinit_def
  apply (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  by (rule acost_le_add_right_trans)+ (rule acost_le_scale, simp)

lemma waqtable_spec:
  assumes n: "n < max_snat LENGTH('l::len2)" "4 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 n (waqfill TYPE('l)) (replicate n 0) \<le>
     SPECT (emb (\<lambda>g. g=map grain [0..<n]) (lift_acost ((n+1) *m Kaqinit)))"
proof -
  have loop: "wfor TYPE('l) 0 n (waqfill TYPE('l)) (replicate n 0) \<le>
      SPECT (emb (grains_done n n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n])+1) *m Kaqinit)))"
    by (rule wfor_nrule[OF zero_le n(1), where I="grains_done n" and C="\<lambda>_. 6 *m Kveb"])
       (simp add: grains_done_def, rule wfR2_costmult[OF wfR2_Kveb], rule waqfill_spec[OF _ n],
        assumption+, simp only: costmult_one aqinit_parts, rule aqinit_parts)
  have sum: "sum_list (map (\<lambda>_. 1::nat) ys) = length ys" for ys :: "nat list" by (induction ys) simp_all
  show ?thesis by (rule spec_postK[OF loop[unfolded sum length_upt diff_zero]], rule nth_equalityI)
    (auto simp: grains_done_def)
qed

section \<open>The two reusable workspaces for the local and seeded searches\<close>

text \<open>Use R=N for local searches and R=N+1 for a temporary source.
  Both queues cover z keys. Lengths are clamped before the grain lookup.\<close>

definition waqinit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (vworkspace,ecost) nrest" where
  "waqinit TY z C R = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*z < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''mul'' (*) 2 z;
     g \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     g \<leftarrow> wfor TY 0 n (waqfill TY) g;
     h \<leftarrow> mop_array_new (snat_assn' TY) 0 z;
     r \<leftarrow> mop_array_new (wpair_assn TY) (0,0) C;
     labels \<leftarrow> mop_array_new (sint_assn' TY) 0 R;
     seen \<leftarrow> mop_array_new (snat_assn' TY) 0 R;
     RETURN (labels,seen,(g,0,0,h,0,r),1) }"

definition waqfree :: "'l::len2 itself \<Rightarrow> vworkspace \<Rightarrow> (unit,ecost) nrest" where
  "waqfree TY ws = (case ws of (labels,seen,(g,t,m,h,n,r),epoch) \<Rightarrow> doN {
     mop_free labels; mop_free seen; mop_free g; mop_free h; mop_free r; RETURN () })"

sepref_register "waqinit TYPE('l::len2)" "waqfree TYPE('l::len2)"
sepref_def waqinit_impl is "uncurry2 (PR_CONST (waqinit TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a vworkspace_assn TYPE('l)"
  unfolding PR_CONST_def waqinit_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

sepref_def waqfree_impl is "PR_CONST (waqfree TYPE('l::len2))"
  :: "(vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def waqfree_def by sepref_solver

lemma waqinit_spec:
  assumes fit: "vqfits TYPE('l::len2) z C" and z: "z=2^w"
  shows "waqinit TYPE('l) z C R \<le>
    SPECT (emb (vworkspace_ok R z w C 1) (lift_acost ((5*z+C+2*R+7) *m Kaqinit)))"
proof -
  have len: "2*z < max_snat LENGTH('l)" "4 < max_snat LENGTH('l)" using fit by arith+
  note table = waqtable_spec[OF len]
  note new = spec_weaken[OF array_new_spec narray_new_K[OF aqinit_parts(3)]]
  note mul = spec_weaken[OF vmul costmult_mono_right[OF aqinit_parts(4)]]
  have state: "vworkspace_ok R z w C 1 (replicate R 0,replicate R 0,aqinit z C,1)"
    unfolding vworkspace_ok_def prod.case by (simp add: aqinit_spec[OF z])
  show ?thesis unfolding waqinit_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use fit in arith)
     apply (rule spec_bindK[OF mul], hypsubst)
     apply (rule spec_bindK[OF new], hypsubst)
     apply (rule spec_bindK[OF table], hypsubst)
     apply (rule spec_bindK[OF new], hypsubst)+
     apply (rule spec_retK[where n=0], rule state[unfolded aqinit_def])
    by arith
qed

lemma waqfree_spec:
  "waqfree TYPE('l::len2) ws \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost (0 *m Kaqinit)))"
  unfolding waqfree_def mop_free_def case_prod_beta nres_bind_left_identity
  by (rule spec_retK, rule refl)

lemmas waqinit_llvm =
  llvm_costed_refinement[OF waqinit_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] waqinit_spec]
lemmas waqfree_llvm =
  llvm_costed_refinement[OF waqfree_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] waqfree_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms waqinit_llvm waqfree_llvm wfR2_Kaqinit})
  then () else error "Oracle in initialization or release of the aligned queue"
\<close>

end
