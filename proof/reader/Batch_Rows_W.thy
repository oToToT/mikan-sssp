section \<open>Overwriting a reserved seed row on machine words\<close>
theory Batch_Rows_W
  imports Batch_CSR
begin

definition wseed_slot :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "wseed_slot TY vs off i a = doN {
      v \<leftarrow> mop_array_nth vs i;
      ASSERT (off+i < max_snat LENGTH('l));
      k \<leftarrow> SPECc2 ''add'' (+) off i;
      mop_array_upd a k v }"

definition wseed_install :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    (nat list \<times> nat list \<times> nat list,ecost) nrest" where
  "wseed_install TY vs j N st to mass = doN {
      off \<leftarrow> mop_array_nth st N;
      targets \<leftarrow> wfor TY 0 j (wseed_slot TY vs off) to;
      ASSERT (off+j < max_snat LENGTH('l) \<and> N+1 < max_snat LENGTH('l) \<and> j+1 < max_snat LENGTH('l));
      hi \<leftarrow> SPECc2 ''add'' (+) off j;
      row \<leftarrow> SPECc2 ''add'' (+) N 1;
      starts \<leftarrow> mop_array_upd st row hi;
      debit \<leftarrow> SPECc2 ''add'' (+) j 1;
      weights \<leftarrow> mop_array_upd mass N debit;
      RETURN (starts,targets,weights) }"

sepref_register "wseed_install TYPE('l::len2)"

sepref_def wseed_install_impl is "uncurry5 (PR_CONST (wseed_install TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wgs_nat TYPE('l) \<times>\<^sub>a wgs_nat TYPE('l) \<times>\<^sub>a wgs_nat TYPE('l)"
  unfolding PR_CONST_def wseed_install_def wseed_slot_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kseed_slot :: "(char list,nat) acost" where
  "Kseed_slot = mop_array_nth_cost + (cost ''add'' 1 + mop_array_upd_cost)"
definition Kseed_install :: "(char list,nat) acost" where
  "Kseed_install = Kseed_slot + for_it_cost + for_exit_cost"

lemma wfR2_Kseed_install: "wfR2 Kseed_install"
  unfolding Kseed_install_def Kseed_slot_def for_it_cost_def for_exit_cost_def by simp

lemma wseed_slot_result:
  assumes i: "i < length vs" "i < length extra" and fit: "length base_rows+i < max_snat LENGTH('l::len2)"
  shows "wseed_slot TYPE('l) vs (length base_rows) i (base_rows @ seed_patch vs i extra)
    \<le> SPECT (emb (\<lambda>a. a = base_rows @ seed_patch vs (Suc i) extra) (lift_acost Kseed_slot))"
proof -
  have idx: "length base_rows+i < length (base_rows @ seed_patch vs i extra)" using i by (simp add: seed_patch_def)
  show ?thesis unfolding wseed_slot_def Kseed_slot_def
    apply (rule spec_bind[OF nth_K[OF i(1) acost_le_refl, unfolded costmult_one]], hypsubst)
    apply (rule spec_assertK[OF fit])
    apply (rule spec_bind[OF Array_Costs.specc2_spec], hypsubst)
    using array_upd_spec[OF idx, of "vs!i"] by (simp only: seed_patch_step[OF i])
qed

lemma wseed_copy:
  assumes j: "j \<le> length vs" "j \<le> length extra"
    and fit: "length base_rows+j < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 j (wseed_slot TYPE('l) vs (length base_rows)) (base_rows @ extra)
    \<le> SPECT (emb (\<lambda>a. a = base_rows @ seed_patch vs j extra) (lift_acost ((j+1) *m Kseed_install)))"
proof -
  let ?I = "\<lambda>i a. a = base_rows @ seed_patch vs i extra"
  have lim: "j < max_snat LENGTH('l)" using fit by arith
  have loop: "wfor TYPE('l) 0 j (wseed_slot TYPE('l) vs (length base_rows)) (base_rows @ extra)
    \<le> SPECT (emb (?I j) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<j]) + 1) *m Kseed_install)))"
  proof (rule wfor_nrule[OF zero_le lim, where I="?I" and C="\<lambda>_. Kseed_slot"])
    show "?I 0 (base_rows @ extra)" by (simp add: seed_patch_def)
    show "wfR2 Kseed_slot" by (simp add: Kseed_slot_def)
    show "Kseed_slot + for_it_cost \<le> 1 *m Kseed_install" unfolding Kseed_install_def costmult_one
      by (rule acost_le_add_nat)
    show "for_exit_cost \<le> Kseed_install" unfolding Kseed_install_def by (rule acost_le_add_left)
  next
    fix i a assume "0 \<le> i" and i: "i < j" and a: "?I i a"
    show "wseed_slot TYPE('l) vs (length base_rows) i a \<le> SPECT (emb (?I (Suc i)) (lift_acost Kseed_slot))"
      unfolding a by (rule wseed_slot_result) (use i j fit in arith)+
  qed
  have sum: "sum_list (map (\<lambda>_. 1::nat) ys) = length ys" for ys :: "nat list" by (induction ys) simp_all
  show ?thesis using loop by (simp only: sum length_upt diff_zero)
qed

lemma seed_install_parts: "mop_array_nth_cost \<le> Kseed_install" "cost ''add'' 1 \<le> Kseed_install"
  "mop_array_upd_cost \<le> Kseed_install"
  unfolding Kseed_install_def Kseed_slot_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma seed_put:
  assumes "i < length xs"
  shows "mop_array_upd xs i x \<le> SPECT (emb (\<lambda>r. r = xs[i:=x]) (lift_acost (1 *m Kseed_install)))"
  unfolding costmult_one by (rule spec_weaken[OF array_upd_spec[OF assms] seed_install_parts(3)])

context seed_rows
begin

lemma wseed_install_overwrite:
  assumes j: "j \<le> length vs" "j \<le> N"
    and fit: "length to + N < max_snat LENGTH('l::len2)" "N+1 < max_snat LENGTH('l)"
  shows "wseed_install TYPE('l) vs j N st' to' (mass @ [old,Suc N])
    \<le> SPECT (emb (\<lambda>x. x = (st @ [length to+j,length to+N], to @ seed_patch vs j extra, mass @ [Suc j,Suc N]))
              (lift_acost ((j+7) *m Kseed_install)))"
proof -
  have idx: "N < length st'" "N+1 < length st'" "N < length (mass @ [old,Suc N])" by (simp_all add: csr(1) len(1))
  have hi: "length to+j < max_snat LENGTH('l)" "j+1 < max_snat LENGTH('l)" using j fit by arith+
  have spare: "j \<le> length extra" by (simp only: len(2) j(2))
  note off = nth_K[OF idx(1) seed_install_parts(1), unfolded old_offset[OF order_refl] csr(3)]
  note copy = wseed_copy[OF j(1) spare hi(1)]
  have time: "j+7 = 1 + ((j+1) + (1+(1+(1+(1+(1+0))))))" by arith
  show ?thesis unfolding wseed_install_def time
    apply (rule spec_bindK[OF off], hypsubst)
    apply (rule spec_bindK[OF copy], hypsubst)
    apply (rule spec_assertK, intro conjI hi fit)
    apply (rule spec_bindK[OF specc2_K[OF seed_install_parts(2)]], hypsubst)+
    apply (rule spec_bindK[OF seed_put[OF idx(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF seed_install_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF seed_put[OF idx(3)]], hypsubst)
    apply (rule spec_retK)
    by (simp add: list_update_append csr(1) len(1))
qed

lemmas wseed_install_result = wseed_install_overwrite[where old="Suc count"]

lemmas wseed_install_llvm =
  llvm_costed_refinement[OF wseed_install_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wseed_install_result]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms seed_rows.wseed_install_llvm wfR2_Kseed_install seed_install_mag})
  then () else error "Unexpected oracle in the LLVM source-row update"
\<close>

type_synonym wseed_rows = "nat list \<times> nat list \<times> nat list \<times> nat list \<times> nat list"
abbreviation "wseed_rows_assn TY \<equiv> wgs_nat TY \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a wgs_nat TY
    \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a wgs_nat TY"

definition wseed_rows :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wseed_rows \<Rightarrow> (wseed_rows,ecost) nrest" where
  "wseed_rows TY vs j N rows = (case rows of (st1,to1,st2,to2,mass) \<Rightarrow> doN {
    (s1,t1,one) \<leftarrow> wseed_install TY vs j N st1 to1 mass;
    (s2,t2,two) \<leftarrow> wseed_install TY vs j N st2 to2 one;
    RETURN (s1,t1,s2,t2,two) })"

sepref_register "wseed_rows TYPE('l::len2)"

sepref_def wseed_rows_impl is "uncurry3 (PR_CONST (wseed_rows TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wseed_rows_assn TYPE('l)"
  unfolding PR_CONST_def wseed_rows_def by sepref_solver

context csr_regions
begin

abbreviation "installed_rows a h \<equiv>
  (st True @ [length (to True)+h,length (to True)+N], to True @ a,
   st False @ [length (to False)+h,length (to False)+N], to False @ a, mass @ [Suc h,Suc N])"

theorem change_sources:
  assumes sizes: "length mass = N" "length a = N" "h \<le> N" and spare: "\<And>v. v \<in> set a \<Longrightarrow> v<N"
    and j: "j \<le> length vs" "j \<le> N"
    and fit: "\<And>out. length (to out) + N < max_snat LENGTH('l::len2)" "N+1 < max_snat LENGTH('l)"
  shows "wseed_rows TYPE('l) vs j N (installed_rows a h) \<le>
    SPECT (emb (\<lambda>x. x = installed_rows (seed_patch vs j a) j) (lift_acost ((2*j+14) *m Kseed_install)))"
proof -
  interpret O: seed_rows N "st True" "to True" "eid True" cst mass a h by (rule reserved_rows[OF sizes spare])
  interpret I: seed_rows N "st False" "to False" "eid False" cst mass a h by (rule reserved_rows[OF sizes spare])
  note out = O.wseed_install_result[OF j fit]
  note rev = I.wseed_install_overwrite[where old="Suc j", OF j fit]
  have eq: "2*j+14 = j+7+(j+7+0)" by arith
  show ?thesis unfolding wseed_rows_def prod.case eq
    apply (rule spec_bindK[OF out], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF rev], hypsubst)
    apply (simp only: prod.case)
    by (rule spec_retK, rule refl)
qed

lemmas wseed_rows_llvm =
  llvm_costed_refinement[OF wseed_rows_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] change_sources]

end

end
