section \<open>Testing a child in place\<close>
theory Deep_Route_W
  imports Deep_Branch_W "Mikan_Deep_RAM.Deep_Route"
begin

text \<open>The layout stores each child in a growable array. Read its
  length and entries directly. No conversion or copy is needed for this
  test, and the array remains available to the caller.\<close>

definition wroute_add :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wroute_add TY mass vs i a = doN {
    v \<leftarrow> mop_dnth vs i;
    m \<leftarrow> mop_array_nth mass v;
    ASSERT (a + m < max_snat LENGTH('l));
    SPECc2 ''add'' (+) a m }"

definition wroute :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (bool \<times> bool,ecost) nrest" where
  "wroute TY mass vs M fuel d e fk = doN {
    ASSERT (0 < fuel \<and> 2 < max_snat LENGTH('l));
    n \<leftarrow> mop_dlen vs;
    total \<leftarrow> wfor TY 0 n (wroute_add TY mass vs) 0;
    cap \<leftarrow> SPECc2 ''udiv'' (div) M fuel;
    big \<leftarrow> SPECc2 ''icmp_slt'' (<) cap total;
    smallD \<leftarrow> SPECc2 ''icmp_slt'' (<) e d;
    heavy \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
    tagged \<leftarrow> SPECc2 ''and'' (\<and>) smallD heavy;
    RETURN (big,tagged) }"

sepref_register "wroute_add TYPE('l::len2)" "wroute TYPE('l::len2)"

sepref_def wroute_add_impl is "uncurry3 (PR_CONST (wroute_add TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wroute_add_def
  by sepref

sepref_def wroute_impl is "uncurry6 (PR_CONST (wroute TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wroute_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kroute :: "(char list,nat) acost" where
  "Kroute = (blk_sb + for_it_cost) + for_exit_cost + cost ''udiv'' 1
    + cost ''icmp_slt'' 1 + cost ''icmp_eq'' 1 + cost ''and'' 1"

lemma wfR2_Kroute: "wfR2 Kroute"
  unfolding Kroute_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_sb)

lemma wroute_add_eq: "wroute_add TY mass vs = wsumb TY mass vs"
  unfolding fun_eq_iff wroute_add_def wsumb_def mop_dnth_def mop_array_nth_def
  by (simp add: consume_RETURNT emb'_def fun_upd_def eq_commute)

lemma wroute_simr:
  assumes fit: "length vs < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and v: "\<forall>i\<in>set vs. i < length mass" and sm: "sum_list (map ((!) mass) vs) < max_snat LENGTH('l)"
    and fuel: "0 < fuel"
  shows "simr (=) Kroute (rroute mass vs M fuel d e fk)
    (wroute TYPE('l) mass vs M fuel d e fk)"
proof -
  have K: "blk_sb + for_it_cost \<le> Kroute" "for_exit_cost \<le> Kroute"
      "cost ''udiv'' 1 \<le> Kroute" "cost ''icmp_slt'' 1 \<le> Kroute"
      "cost ''icmp_eq'' 1 \<le> Kroute" "cost ''and'' 1 \<le> Kroute"
    unfolding Kroute_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have pay: "blk_sb + for_it_cost \<le> 2 *m Kroute" "for_exit_cost \<le> 1 *m Kroute"
    by (rule le_nK[OF K(1)], simp, rule le_nK[OF K(2)], simp)
  note sum = wsum_simr[OF refl fit(1) v sm pay, unfolded simr_def tick_simps wsum_def]
  show ?thesis
    unfolding simr_def wroute_def mop_dlen_bind wroute_add_eq rroute_def tsum_eq tick_simps
    apply (rule spec_assertK[OF conjI[OF fuel fit(2)]])
    apply (rule spec_bindK[OF sum], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(5)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
    by (rule spec_retK, simp)
qed

lemmas wroute_llvm = llvm_costed_refinement[OF
  wroute_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wroute_simr[unfolded simr_def]]

context band_ram
begin

text \<open>Read the displayed length, child array, flag and center
  directly from the result of the timed split. Each occupied child slot
  supplies a sorted input for the next test.\<close>

lemma branch_table:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and xw: "rws_ok xw"
    and run: "branch_rel RK.K Ps (fk,sc,(nk,no,(ks,t,bi,os,grid_width,bo)),wm) (tval (rbranch Ps xw))"
  shows "nk = length ks" "no = length os" "None \<notin> set ks"
    "\<forall>z\<in>set ks. sorted_wrt (<) (fst (the z))"
    "map (\<lambda>slot. (set (fst (the slot)),child_tag d (snd (the slot)) fk sc)) ks =
      B.division_children budget_trial P"
proof -
  let ?nd = "(ks,t,bi,os,grid_width,bo)"
  let ?out = "map (\<lambda>z. (tagab (fst (the z)), snd (the z))) os"
  note R = run[unfolded branch_rel_def fst_conv snd_conv shrel_full_sized_def prod.case
    shrel_full_def wnode_cards_def wnode_full_def]
  show "nk = length ks" "no = length os" "None \<notin> set ks" using R by simp_all
  have tag: "fst (tval (rbranch Ps xw)) = (if fk=2 then Some sc else None)" using R by simp
  have rel: "shrel RK.K Ps (?nd,wm) (snd (tval (rbranch Ps xw)))" using R by simp
  have node: "fst (snd (tval (rbranch Ps xw))) = RNode Ps (map the ks) t bi ?out grid_width bo"
    using rel unfolding shrel_def split_beta wnab_def by simp
  have sort: "nsorted (fst (snd (tval (rbranch Ps xw))))"
    unfolding branch_projection by (rule rshape_spec(2)[OF P Ps xw])
  show "\<forall>z\<in>set ks. sorted_wrt (<) (fst (the z))" using sort by (simp add: node nsorted_def)
  show "map (\<lambda>slot. (set (fst (the slot)),child_tag d (snd (the slot)) fk sc)) ks =
      B.division_children budget_trial P"
    unfolding branch_children[OF P Ps xw node, symmetric] tag
    by (simp add: child_tag_def comp_def case_prod_unfold cong: if_cong; rule map_cong[OF refl]; auto)
qed

lemma wroute_volume:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and tag: "q = child_tag d e fk sc"
    and C: "bconst B" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and ml: "length mass = N"
  shows "wroute TYPE('l) mass Ps M (2^depth_bits) d e fk \<le>
    SPECT (emb (\<lambda>r. r = (M < 2^depth_bits * G.vol P,q \<noteq> None))
      (lift_acost ((2 * G.vol P + 6) *m Kroute)))"
proof -
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have sum: "sum_list (map ((!) mass) Ps) = G.vol P"
    by (simp only: sum_list_distinct_conv_sum_set[OF dis] Ps(2) G.vol_def)
  have small: "length Ps \<le> G.vol P" "G.vol P \<le> Tm"
    using card_le_vol[OF PN] distinct_card[OF dis] Ps(2) G.vol_mono[OF P subset_refl] Tm by auto
  have bounds: "length Ps < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
      "sum_list (map ((!) mass) Ps) < max_snat LENGTH('l)"
    using small shape_cube_fit[OF fit] bconst_facts(13)[OF C] sum by linarith+
  have valid: "\<forall>i\<in>set Ps. i < length mass" using ml PN Ps(2) by auto
  have fuel: "0 < (2::nat)^depth_bits" by simp
  note W = wroute_simr[OF bounds(1,2) valid bounds(3) fuel, where M=M and d=d and e=e and fk=fk,
    unfolded simr_def rroute_value[OF Ps tag]]
  show ?thesis by (rule spec_moreK[OF W rroute_volume[OF P Ps]])
qed

lemmas wroute_volume_llvm = llvm_costed_refinement[OF
  wroute_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wroute_volume]

theorem wbranch_volume:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ok: "rws_ok (ua, wa, pa, qa, bk, ws)" and wsm: "wsr RK.K wm ws"
    and wm: "wmag B ws" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep ws + ttime (rbranch Ps (ua,wa,pa,qa,bk,ws)) \<le> B"
  shows "wbranch TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
      cst mass btab L b D d B.bG B.bH B.hS B.bS B.lw B.bN N Ps (length Ps)
      (ua,wa,pa,qa,map Some bk,wm) \<le>
    SPECT (emb (\<lambda>z. branch_rel RK.K Ps z (tval (rbranch Ps (ua,wa,pa,qa,bk,ws))))
      (lift_acost ((branch_factor * G.vol P) *m Kshape_sized)))"
  by (rule spec_moreK[OF wbranch_simr[OF P(1) Ps ok wsm wm C fit bt ml bud[unfolded branch_projection],
         unfolded simr_def] rbranch_volume[OF P Ps ok]])

lemmas wbranch_volume_llvm = llvm_costed_refinement[OF
  wbranch_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbranch_volume]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wroute_llvm wfR2_Kroute band_ram.rroute_tree
      band_ram.branch_table band_ram.wroute_volume_llvm band_ram.residual_route_units
      band_ram.wbranch_volume_llvm band_ram.residual_branch_units})
  then () else error "Unexpected oracle in the residual cutoff test"
\<close>

end
