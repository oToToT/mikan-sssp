section \<open>A timed LLVM test for storing a restart center\<close>
theory Deep_Center_W
  imports "Mikan_Deep_RAM.Deep_Center" "Mikan_Word_Ops.Shape_W"
begin

definition wdeep_light :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "wdeep_light TY mass pts D T = doN {
     ASSERT (7 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 7*D < max_snat LENGTH('l));
     radius \<leftarrow> SPECc2 ''mul'' (*) 7 D;
     cap \<leftarrow> SPECc2 ''udiv'' (div) T 4;
     (index, weight) \<leftarrow> wadv TY mass pts radius (0,0);
     SPECc2 ''icmp_sle'' (\<le>) weight cap }"

sepref_register "wdeep_light TYPE('l::len2)"

sepref_def wdeep_light_impl is "uncurry3 (PR_CONST (wdeep_light TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wdeep_light_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kdeep_light :: "(char list,nat) acost" where
  "Kdeep_light = Ka + (cost ''mul'' 1 + (cost ''udiv'' 1 + cost ''icmp_sle'' 1))"

lemma wfR2_Kdeep_light: "wfR2 Kdeep_light"
  unfolding Kdeep_light_def using wfR2_Ka by simp

lemma wdeep_light_simr:
  assumes ps: "ps = map hrec pts" and v: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B"
    and fit: "B < max_snat LENGTH('l::len2)"
      "7 < max_snat LENGTH('l)" "7*D < max_snat LENGTH('l)"
  shows "simr (=) Kdeep_light (tdeep_light mass ps D T) (wdeep_light TYPE('l) mass pts D T)"
proof -
  have K: "Ka \<le> Kdeep_light" "cost ''mul'' 1 \<le> Kdeep_light"
      "cost ''udiv'' 1 \<le> Kdeep_light" "cost ''icmp_sle'' 1 \<le> Kdeep_light"
    unfolding Kdeep_light_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have A: "simr (=) Kdeep_light (adv mass ps (7*D) (0,0)) (wadv TYPE('l) mass pts (7*D) (0,0))"
    by (rule simr_mono[OF wadv0_simr[OF ps v B fit(1)] K(1)])
  have four: "4 < max_snat LENGTH('l)" by (rule less_trans[OF _ fit(2)]) simp
  show ?thesis
    unfolding simr_def wdeep_light_def tdeep_light_def tick_simps
    apply (rule spec_assertK[OF conjI[OF fit(2) conjI[OF four fit(3)]]])
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_bindK[OF A[unfolded simr_def]], hypsubst)
    apply (simp only: case_prod_beta)
    by (rule specc2_K[OF K(4)])
qed

lemmas wdeep_light_llvm =
  llvm_costed_refinement[OF wdeep_light_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_light_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdeep_light_llvm wfR2_Kdeep_light})
  then () else error "Unexpected oracle in the timed restart test"
\<close>

end
