section \<open>Testing the mass and diameter thresholds\<close>
theory Walk_Route_W
  imports "Mikan_Clip.Expand_W"
begin

hide_const (open) Correctness.cost

type_synonym seek_config = "local_cfg_words \<times> nat \<times> nat"
type_synonym seek_ws = "seek_config \<times> wrws"
abbreviation "seek_config_assn TY \<equiv> local_cfg_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"
abbreviation "seek_ws_assn TY \<equiv> seek_config_assn TY \<times>\<^sub>a wrws_assn TY"

definition wroute_add :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wroute_add TY mass vs i a = doN {
    v \<leftarrow> mop_dnth vs i;
    m \<leftarrow> mop_array_nth mass v;
    ASSERT (a + m < max_snat LENGTH('l));
    SPECc2 ''add'' (+) a m }"

definition wroute :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (bool \<times> bool,ecost) nrest" where
  "wroute TY mass vs M fuel d e = doN {
    ASSERT (0 < fuel \<and> 2 < max_snat LENGTH('l));
    n \<leftarrow> mop_dlen vs;
    total \<leftarrow> wfor TY 0 n (wroute_add TY mass vs) 0;
    cap \<leftarrow> SPECc2 ''udiv'' (div) M fuel;
    big \<leftarrow> SPECc2 ''icmp_slt'' (<) cap total;
    smallD \<leftarrow> SPECc2 ''icmp_slt'' (<) e d;
    RETURN (big,smallD) }"

sepref_register "wroute_add TYPE('l::len2)" "wroute TYPE('l::len2)"

sepref_def wroute_add_impl is "uncurry3 (PR_CONST (wroute_add TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wroute_add_def
  by sepref_solver

sepref_def wroute_impl is "uncurry5 (PR_CONST (wroute TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wroute_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kroute :: "(char list,nat) acost" where
  "Kroute = (blk_sb + for_it_cost) + for_exit_cost + cost ''udiv'' 1
    + cost ''icmp_slt'' 1"

lemma wfR2_Kroute: "wfR2 Kroute"
  unfolding Kroute_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_sb)

lemma wroute_add_eq: "wroute_add TY mass vs = wsumb TY mass vs"
  unfolding fun_eq_iff wroute_add_def wsumb_def mop_dnth_def mop_array_nth_def
  by (simp add: consume_RETURNT emb'_def fun_upd_def eq_commute)

definition wseek_route :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (bool \<times> bool,ecost) nrest" where
  "wseek_route TY cfg vs e = (case cfg of ((_,_,_,(_,_,_,mass,_,_,_,_,_),_,_,_,d),M,fuel)
    \<Rightarrow> wroute TY mass vs M fuel d e)"

sepref_register "wseek_route TYPE('l::len2)"
sepref_def wseek_route_impl is "uncurry2 (PR_CONST (wseek_route TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wseek_route_def by sepref_solver

lemma wroute_spec:
  assumes fit: "length vs < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and v: "\<forall>i\<in>set vs. i < length mass" and sm: "sum_list (map ((!) mass) vs) < max_snat LENGTH('l)"
    and fuel: "0 < fuel"
  shows "wroute TYPE('l) mass vs M fuel d e \<le> SPECT
     (emb (\<lambda>z. z = (M div fuel < sum_list (map ((!) mass) vs), e<d))
       (lift_acost ((2 * length vs + 1 + (1+(1+(1+0)))) *m Kroute)))"
proof -
  have K: "blk_sb + for_it_cost \<le> Kroute" "for_exit_cost \<le> Kroute"
      "cost ''udiv'' 1 \<le> Kroute" "cost ''icmp_slt'' 1 \<le> Kroute"
    unfolding Kroute_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have pay: "blk_sb + for_it_cost \<le> 2 *m Kroute" "for_exit_cost \<le> 1 *m Kroute"
    by (rule le_nK[OF K(1)], simp, simp only: costmult_one K(2))
  note sum = wsum_simr[OF refl fit(1) v sm pay, unfolded simr_def tick_simps wsum_def]
  show ?thesis unfolding wroute_def mop_dlen_bind wroute_add_eq
    apply (rule spec_assertK[OF conjI[OF fuel fit(2)]])
    apply (rule spec_bindK[OF sum], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    by (rule spec_retK, rule refl)
qed

end
