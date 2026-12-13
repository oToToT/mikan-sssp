section \<open>Deciding one budgeted trial from the two reader outputs\<close>
theory Veb_Decision_W
  imports "Mikan_Word_Ops.Trial_W" "Mikan_Batch_Capped.Capped_Local"
begin

text \<open>The two traces are separately owned arrays. The original word operation
  \<open>wearly\<close> keeps exactly one of them, including when the answer is heavy
  or the budget is inconclusive. Only a cut uses its four positions.\<close>

definition vside_ok :: "nat set \<Rightarrow> nat \<Rightarrow> nat band_side \<Rightarrow> (nat \<times> nat) list \<Rightarrow> wrs \<Rightarrow> bool" where
  "vside_ok P bud side pts z \<longleftrightarrow>
    length pts \<le> bud \<and> distinct (map snd (map hrec pts)) \<and> set (map snd (map hrec pts)) \<subseteq> P \<and>
    Reader_RAM.rabs (map hrec pts) (zab z) = side"

definition vdecision_ok :: "nat set \<Rightarrow> nat \<Rightarrow> nat band_trial option \<Rightarrow> wtr \<Rightarrow> bool" where
  "vdecision_ok P bud answer x \<longleftrightarrow> map_option rtabs (wtab x) = answer \<and>
     (\<forall>r. wtab x = Some r \<longrightarrow> rsize r \<le> bud \<and> (r \<noteq> RTHeavy \<longrightarrow> rgood P r))"

lemma vdecision_flag:
  "vdecision_ok P bud answer x \<Longrightarrow> fst x \<longleftrightarrow> answer \<noteq> None"
  unfolding vdecision_ok_def wtab_def by (auto split: prod.splits if_splits)

lemma vdecision_abs:
  assumes side1: "vside_ok P bud side1 p1 z1" and side2: "vside_ok P bud side2 p2 z2"
    and d: "wtab x = rearly (map hrec p1) (zab z1) (map hrec p2) (zab z2)"
  shows "vdecision_ok P bud (band_early side1 side2) x"
proof -
  have e: "map_option rtabs (wtab x) = band_early side1 side2"
    unfolding d rearly_abs using side1 side2 unfolding vside_ok_def by simp
  have l: "length (map hrec p1) \<le> bud" "length (map hrec p2) \<le> bud"
    using side1 side2 unfolding vside_ok_def by simp_all
  show ?thesis unfolding vdecision_ok_def
  proof (intro conjI e allI impI)
    fix r assume r: "wtab x = Some r"
    show "rsize r \<le> bud" by (rule rearly_size[OF r[unfolded d] l])
  next
    fix r assume r: "wtab x = Some r" "r \<noteq> RTHeavy"
    show "rgood P r" by (rule rearly_good[OF r(1)[unfolded d] r(2)])
      (use side1 side2 in \<open>auto simp: vside_ok_def\<close>)
  qed
qed

lemma vdecision_spec:
  assumes "vside_ok P bud side1 p1 z1" "vside_ok P bud side2 p2 z2"
  shows "wearly z1 p1 z2 p2 \<le> SPECT (emb (vdecision_ok P bud (band_early side1 side2))
    (lift_acost (cost ''if'' 4)))"
  by (rule spec_postK[OF wearly_spec]) (rule vdecision_abs[OF assms], assumption)

context band_csr
begin

abbreviation "vattempt P U W s bud \<equiv> band_early (cap_side P True U s bud) (cap_side P False W s bud)"

lemma cap_decide_spec:
  assumes "vside_ok P bud (cap_side P True U s bud) p1 z1"
    "vside_ok P bud (cap_side P False W s bud) p2 z2"
  shows "wearly z1 p1 z2 p2 \<le> SPECT (emb (vdecision_ok P bud (vattempt P U W s bud))
    (lift_acost (cost ''if'' 4)))"
  by (rule vdecision_spec[OF assms])

end

text \<open>The remaining number of attempts and current budget suffice for control.
  The value spent is used only in the bound, so the loop stores no running sum.
  The caller drops the retained trace before starting another pair of searches.\<close>

definition vtest :: "nat \<Rightarrow> bool \<Rightarrow> (bool,ecost) nrest" where
  "vtest j f = doN {
     nf \<leftarrow> SPECc1 ''add'' Not f;
     c \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 j;
     SPECc2 ''and'' (\<and>) nf c }"

definition vnext :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "vnext TY T j bud f = MIf f (RETURN (j,bud)) (doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*bud < max_snat LENGTH('l) \<and> 1 \<le> j);
     b2 \<leftarrow> SPECc2 ''mul'' (*) 2 bud;
     k \<leftarrow> SPECc2 ''sub'' (-) j 1;
     le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) b2 T;
     nb \<leftarrow> MIf le (RETURN b2) (RETURN T);
     RETURN (k,nb) })"

definition vdrop :: "wtr \<Rightarrow> (unit,ecost) nrest" where
  "vdrop x = (case x of (f,h,out,pts,a,b,c,d) \<Rightarrow> wforget pts)"

sepref_register vtest "vnext TYPE('l::len2)" vdrop

sepref_def vtest_impl is "uncurry vtest"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding vtest_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def vnext_impl is "uncurry3 (PR_CONST (vnext TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def vnext_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def vdrop_impl is "vdrop"
  :: "(wtr_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding vdrop_def
  by sepref_solver

lemma vtest_spec:
  "vtest j f \<le> SPECT (emb (\<lambda>x. x=(\<not>f \<and> 0<j))
     (lift_acost (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)))"
  unfolding vtest_def SPECc1_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (rule emb_leI) (simp_all add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma vnext_spec:
  assumes "2 < max_snat LENGTH('l::len2)" "2*bud < max_snat LENGTH('l)" "1 \<le> j"
  shows "vnext TYPE('l) T j bud f \<le> SPECT (emb (\<lambda>x. x=(if f then (j,bud) else (j-1,min (2*bud) T)))
     (lift_acost (cost ''if'' 2 + cost ''mul'' 1 + cost ''sub'' 1 + cost ''icmp_sle'' 1)))"
  unfolding vnext_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule emb_leI, simp add: min_def, (unfold lift_acost_propagate lift_acost_cost)?,
    sc_solve, simp add: sym_cost_simps lift_acost_zero)+
  using assms by blast

lemma vdrop_spec: "vdrop x \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding vdrop_def wforget_def by (simp add: lift_acost_zero split: prod.splits)

lemmas vdecision_llvm =
  llvm_costed_refinement[OF wearly_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vdecision_spec]
lemmas vtest_llvm =
  llvm_costed_refinement[OF vtest_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vtest_spec]
lemmas vnext_llvm =
  llvm_costed_refinement[OF vnext_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vnext_spec]
lemmas vdrop_llvm =
  llvm_costed_refinement[OF vdrop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vdrop_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vdecision_llvm vtest_llvm vnext_llvm vdrop_llvm
      band_csr.cap_decide_spec vdecision_flag})
  then () else error "Unexpected oracle in the capped trial decision"
\<close>

end
