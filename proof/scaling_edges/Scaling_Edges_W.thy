section \<open>Word arithmetic for capped edge costs and the price update\<close>
theory Scaling_Edges_W
  imports "Mikan_Final_Dijkstra.Final_Dijkstra_W"
begin
hide_const (open) Correctness.cost

text \<open>LLVM arithmetic right shift is floor division by a positive power
  of two, including for negative weights. Signed division would round
  toward zero instead.\<close>

definition scale_div_pow2 :: "int \<Rightarrow> nat \<Rightarrow> int" where
  "scale_div_pow2 x j = x div (2::int)^j"

lemma ll_ashr_sint_hfref[sepref_fr_rules]:
  "(uncurry ll_ashr, uncurry (PR_CONST (SPECc2 ''ashr'' scale_div_pow2)))
     \<in> [\<lambda>(x,j). j < LENGTH('l::len2)]\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
        (snat_assn' TYPE('l))\<^sup>k \<rightarrow> sint_assn' TYPE('l)"
  unfolding sint_rel_def sint.assn_is_rel[symmetric] sint.assn_def
    snat_rel_def snat.assn_is_rel[symmetric] snat.assn_def
  unfolding SPECc2_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
  supply [simp] = snat_eq_unat sshiftr_div_2n scale_div_pow2_def
  apply sepref_to_hoare
  apply vcg'
  apply (subst llvm_prim_arith_setup.ll_ashr_simp, assumption)
  apply (vcg'; simp add: snat_eq_unat)
  by defer_slot_dest

type_synonym wscale_inputs = "int list \<times> nat list \<times> nat list \<times> int list"
type_synonym wscale_params = "int \<times> nat \<times> int"
abbreviation "wscale_inputs_assn l \<equiv> mlab_assn l \<times>\<^sub>a mnat_assn l \<times>\<^sub>a mnat_assn l \<times>\<^sub>a mlab_assn l"
abbreviation "wscale_params_assn l \<equiv> sint_assn' l \<times>\<^sub>a snat_assn' l \<times>\<^sub>a sint_assn' l"

definition wscale_cost_at ::
  "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wscale_cost_at TY dat p i = (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap) \<Rightarrow> doN {
    ASSERT ((2::int) \<in> sints LENGTH('l));
    w \<leftarrow> mop_array_nth wl i;
    ASSERT (w*a \<in> sints LENGTH('l));
    wa \<leftarrow> SPECc2 ''mul'' (*) w a;
    ASSERT (j < LENGTH('l));
    wj \<leftarrow> SPECc2 ''ashr'' scale_div_pow2 wa j;
    ASSERT (wj+2 \<in> sints LENGTH('l));
    z \<leftarrow> SPECc2 ''add'' (+) wj (2::int);
    u \<leftarrow> mop_array_nth ef i;
    v \<leftarrow> mop_array_nth et i;
    qu \<leftarrow> mop_array_nth q u;
    qv \<leftarrow> mop_array_nth q v;
    ASSERT (2*qu \<in> sints LENGTH('l) \<and> 2*qv \<in> sints LENGTH('l));
    qu2 \<leftarrow> SPECc2 ''mul'' (*) (2::int) qu;
    qv2 \<leftarrow> SPECc2 ''mul'' (*) (2::int) qv;
    ASSERT (z+qu2 \<in> sints LENGTH('l));
    y \<leftarrow> SPECc2 ''add'' (+) z qu2;
    ASSERT (y-qv2 \<in> sints LENGTH('l));
    x \<leftarrow> SPECc2 ''sub'' (-) y qv2;
    small \<leftarrow> SPECc2 ''icmp_slt'' (<) x cap;
    MIf small (RETURN x) (RETURN cap) })"

definition wscale_cost_write ::
  "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wscale_cost_write TY dat p i a = doN {
     x \<leftarrow> wscale_cost_at TY dat p i; mop_array_upd a i x }"

definition wscale_costs ::
  "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> (int list,ecost) nrest" where
  "wscale_costs TY dat p m = doN {
    a \<leftarrow> mop_array_new (sint_assn' TY) (0::int) m;
    wfor TY 0 m (wscale_cost_write TY dat p) a }"

sepref_register "wscale_cost_at TYPE('l::len2)" "wscale_cost_write TYPE('l::len2)" "wscale_costs TYPE('l::len2)"

sepref_def wscale_cost_at_impl is "uncurry2 (PR_CONST (wscale_cost_at TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wscale_cost_at_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wscale_cost_write_impl is "uncurry3 (PR_CONST (wscale_cost_write TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_cost_write_def
  by sepref

sepref_def wscale_costs_impl is "uncurry2 (PR_CONST (wscale_costs TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_costs_def wfor_def
  apply (rewrite at "mop_array_new _ (\<hole>) _" fold_sint(1))
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition wscale_cap_value ::
  "wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> int" where
  "wscale_cap_value dat p i = (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap) \<Rightarrow>
    min cap (scale_div_pow2 (wl ! i * a) j + 2 + 2 * q ! (ef ! i) - 2 * q ! (et ! i)))"

definition wscale_cost_fit ::
  "nat \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> bool" where
  "wscale_cost_fit l dat p i \<longleftrightarrow>
    (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap) \<Rightarrow>
      let u = ef ! i; v = et ! i; w = wl ! i * a;
          b = scale_div_pow2 w j + 2; qu = 2 * q ! u; qv = 2 * q ! v
      in i < length wl \<and> i < length ef \<and> i < length et
        \<and> u < length q \<and> v < length q \<and> j < l \<and> (2::int) \<in> sints l
        \<and> w \<in> sints l \<and> b \<in> sints l \<and> qu \<in> sints l \<and> qv \<in> sints l
        \<and> b+qu \<in> sints l \<and> b+qu-qv \<in> sints l)"

definition Kscale_edge :: "(char list, nat) acost" where
  "Kscale_edge = mop_array_nth_cost + (mop_array_upd_cost + (cost ''mul'' 1 +
     (cost ''ashr'' 1 + (cost ''add'' 1 + (cost ''sub'' 1 + (cost ''icmp_slt'' 1
       + (cost ''if'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))))))))"

lemma Kscale_edge_parts:
  "mop_array_nth_cost \<le> Kscale_edge"
  "mop_array_upd_cost \<le> Kscale_edge"
  "cost ''mul'' 1 \<le> Kscale_edge"
  "cost ''ashr'' 1 \<le> Kscale_edge"
  "cost ''add'' 1 \<le> Kscale_edge"
  "cost ''sub'' 1 \<le> Kscale_edge"
  "cost ''icmp_slt'' 1 \<le> Kscale_edge"
  "cost ''if'' 1 \<le> Kscale_edge"
  "cost'_narray_new 1 \<le> Kscale_edge"
  "for_it_cost \<le> Kscale_edge"
  "for_exit_cost \<le> Kscale_edge"
  unfolding Kscale_edge_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_edge: "wfR2 Kscale_edge"
  unfolding Kscale_edge_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_cost_at_spec:
  assumes f: "wscale_cost_fit LENGTH('l::len2) dat p i"
  shows "wscale_cost_at TYPE('l) dat p i \<le> SPECT
    (emb (\<lambda>r. r = wscale_cap_value dat p i) (lift_acost (14 *m Kscale_edge)))"
proof -
  obtain wl ef et q a j cap where D: "dat = (wl,ef,et,q)" "p = (a,j,cap)"
    by (cases dat; cases p) auto
  let ?K = Kscale_edge
  let ?w = "wl ! i * a"
  let ?b = "scale_div_pow2 ?w j + 2"
  let ?u = "ef ! i"
  let ?v = "et ! i"
  let ?s = "?b + 2 * q ! ?u"
  let ?x = "?s - 2 * q ! ?v"
  have F: "i < length wl" "i < length ef" "i < length et" "?u < length q" "?v < length q"
    "j < LENGTH('l)" "?w \<in> sints LENGTH('l)" "?b \<in> sints LENGTH('l)"
    "2 * q ! ?u \<in> sints LENGTH('l) \<and> 2 * q ! ?v \<in> sints LENGTH('l)"
    "?s \<in> sints LENGTH('l)" "?x \<in> sints LENGTH('l)" "(2::int) \<in> sints LENGTH('l)"
    using f unfolding D wscale_cost_fit_def prod.case Let_def by blast+
  have M: "MIf (?x < cap) (RETURNT ?x) (RETURNT cap) \<le> SPECT
    (emb (\<lambda>r. r = min cap ?x) (lift_acost ((0+1) *m ?K)))"
    by (rule mif_K[OF _ _ Kscale_edge_parts(8)]; rule spec_retK; simp)
  have E: "(14::nat) = (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(0+1))))))))))))))"
    by presburger
  show ?thesis
    unfolding D wscale_cost_at_def wscale_cap_value_def prod.case
    apply (subst E, rule spec_assertK[OF F(12)])
    apply (rule spec_bindK[OF nth_K[OF F(1) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF F(7)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(3)]], hypsubst)
    apply (rule spec_assertK[OF F(6)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF F(8)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(5)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(2) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(3) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(4) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(5) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF F(9)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(3)]], hypsubst)
    apply (rule spec_assertK[OF F(10)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(5)]], hypsubst)
    apply (rule spec_assertK[OF F(11)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(6)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(7)]], hypsubst)
    by (rule M)
qed

lemma wscale_cost_write_spec:
  assumes F: "wscale_cost_fit LENGTH('l::len2) dat p i" and i: "i < length xs"
  shows "wscale_cost_write TYPE('l) dat p i xs \<le> SPECT
    (emb (\<lambda>r. r = xs[i:=wscale_cap_value dat p i]) (lift_acost (15 *m Kscale_edge)))"
proof -
  have E: "15 = (14 + 1::nat)" by presburger
  show ?thesis
    unfolding wscale_cost_write_def E
    by (rule spec_bindK[OF wscale_cost_at_spec[OF F]], hypsubst,
        rule spec_oneK[OF array_upd_spec[OF i] Kscale_edge_parts(2)])
qed

lemma wscale_costs_simr:
  assumes M: "m < max_snat LENGTH('l::len2)"
    and F: "\<And>i. i < m \<Longrightarrow> wscale_cost_fit LENGTH('l) dat p i"
  shows "simr (=) (2 *m Kscale_edge)
     (step (12 * m + 1) (map (wscale_cap_value dat p) [0..<m]))
     (wscale_costs TYPE('l) dat p m)"
proof -
  let ?K = Kscale_edge
  let ?c = "wscale_cap_value dat p"
  let ?I = "\<lambda>i xs. xs = map ?c [0..<i] @ replicate (m-i) (0::int)"
  let ?A = "replicate m (0::int)"
  have L: "wfor TYPE('l) 0 m (wscale_cost_write TYPE('l) dat p) ?A \<le> SPECT
       (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 16::nat) [0..<m]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le M, where I="?I" and C="\<lambda>_. 15 *m ?K"])
    show "?I 0 ?A" by simp
    show "wfR2 (15 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kscale_edge])
    show "for_exit_cost \<le> ?K" by (rule Kscale_edge_parts(11))
    have "15 *m ?K + for_it_cost \<le> 15 *m ?K + 1 *m ?K"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kscale_edge_parts(10))
    then show "15 *m ?K + for_it_cost \<le> 16 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i xs assume z: "0 \<le> i" "i < m" "?I i xs"
    have I: "i < length xs" using z by simp
    have D: "m-i = Suc (m-Suc i)" using z(2) by presburger
    have U: "?I (Suc i) (xs[i:=?c i])"
      unfolding z(3) D replicate_Suc
      by (simp add: upt_Suc_append list_update_append)
    show "wscale_cost_write TYPE('l) dat p i xs \<le> SPECT (emb (?I (Suc i)) (lift_acost (15 *m ?K)))"
      by (rule spec_postK[OF wscale_cost_write_spec[OF F[OF z(2)] I]]) (hypsubst, rule U)
  qed
  have B: "mop_array_new (sint_assn' TYPE('l)) 0 m \<le> SPECT
      (emb (\<lambda>r. r=?A) (lift_acost ((m+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_edge_parts(9)]])
  have X: "wscale_costs TYPE('l) dat p m \<le> SPECT
      (emb (\<lambda>r. r=map ?c [0..<m]) (lift_acost (((m+1)+(16 * m+1)) *m ?K)))"
    unfolding wscale_costs_def apply (rule spec_bindK[OF B], hypsubst)
    using L by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wscale_cost_at_llvm =
  llvm_costed_refinement[OF wscale_cost_at_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_cost_at_spec]

lemmas wscale_costs_llvm =
  llvm_costed_refinement[OF wscale_costs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_costs_simr[unfolded simr_def]]

lemma wfR2_wscale_costs: "wfR2 (2 *m Kscale_edge)"
  by (rule wfR2_costmult[OF wfR2_Kscale_edge])

text \<open>The potential update is in place. Only positions in the
  completed prefix have been changed when visiting the next vertex.\<close>

definition wscale_price_at ::
  "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wscale_price_at TY ys i q = doN {
     ASSERT ((2::int) \<in> sints LENGTH('l));
     x \<leftarrow> mop_array_nth q i;
     h \<leftarrow> mop_array_nth ys i;
     ASSERT (2*x \<in> sints LENGTH('l));
     t \<leftarrow> SPECc2 ''mul'' (*) (2::int) x;
     ASSERT (t+h \<in> sints LENGTH('l));
     v \<leftarrow> SPECc2 ''add'' (+) t h;
     mop_array_upd q i v }"

definition wscale_price ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wscale_price TY n ys q = wfor TY 0 n (wscale_price_at TY ys) q"

sepref_register "wscale_price_at TYPE('l::len2)" "wscale_price TYPE('l::len2)"

sepref_def wscale_price_at_impl is "uncurry2 (PR_CONST (wscale_price_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_price_at_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wscale_price_impl is "uncurry2 (PR_CONST (wscale_price TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
       *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_price_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kscale_price :: "(char list,nat) acost" where
  "Kscale_price = mop_array_nth_cost + (mop_array_upd_cost +
    (cost ''mul'' 1 + (cost ''add'' 1 + (for_it_cost + for_exit_cost))))"

lemma Kscale_price_parts:
  "mop_array_nth_cost \<le> Kscale_price" "mop_array_upd_cost \<le> Kscale_price"
  "cost ''mul'' 1 \<le> Kscale_price" "cost ''add'' 1 \<le> Kscale_price"
  "for_it_cost \<le> Kscale_price" "for_exit_cost \<le> Kscale_price"
  unfolding Kscale_price_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_price: "wfR2 Kscale_price"
  unfolding Kscale_price_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_price_at_spec:
  assumes J: "i < length q" "i < length ys"
    and F: "(2::int) \<in> sints LENGTH('l::len2)" "2 * q ! i \<in> sints LENGTH('l)"
      "2 * q ! i + ys ! i \<in> sints LENGTH('l)"
  shows "wscale_price_at TYPE('l) ys i q \<le> SPECT
    (emb (\<lambda>r. r = q[i:=2 * q ! i + ys ! i]) (lift_acost (5 *m Kscale_price)))"
proof -
  have E: "(5::nat) = (1+(1+(1+(1+1))))" by presburger
  show ?thesis unfolding wscale_price_at_def E
    apply (rule spec_assertK[OF F(1)])
    apply (rule spec_bindK[OF nth_K[OF J(1) Kscale_price_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF J(2) Kscale_price_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF F(2)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_price_parts(3)]], hypsubst)
    apply (rule spec_assertK[OF F(3)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_price_parts(4)]], hypsubst)
    by (rule spec_oneK[OF array_upd_spec[OF J(1)] Kscale_price_parts(2)])
qed

lemma wscale_price_simr:
  assumes N: "n < max_snat LENGTH('l::len2)" and len: "length q = n" "length ys = n"
    and two: "(2::int) \<in> sints LENGTH('l)"
    and F: "\<And>i. i < n \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)"
      "\<And>i. i < n \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)"
  shows "simr (=) (2 *m Kscale_price)
    (step (3 * n + 1) (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<n]))
    (wscale_price TYPE('l) n ys q)"
proof -
  let ?K = Kscale_price
  let ?f = "\<lambda>i. 2 * q ! i + ys ! i"
  let ?I = "\<lambda>i xs. xs = map ?f [0..<i] @ drop i q"
  have L: "wfor TYPE('l) 0 n (wscale_price_at TYPE('l) ys) q \<le> SPECT
      (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 6::nat) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le N, where I="?I" and C="\<lambda>_. 5 *m ?K"])
    show "?I 0 q" by simp
    show "wfR2 (5 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kscale_price])
    show "for_exit_cost \<le> ?K" by (rule Kscale_price_parts(6))
    have "5 *m ?K + for_it_cost \<le> 5 *m ?K + 1 *m ?K"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kscale_price_parts(5))
    then show "5 *m ?K + for_it_cost \<le> 6 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i xs assume z: "0 \<le> i" "i < n" "?I i xs"
    have x: "i < length xs" using z len by simp
    have y: "i < length ys" using z(2) len(2) by simp
    have Q: "drop i q = q ! i # drop (Suc i) q"
      by (rule Cons_nth_drop_Suc[symmetric]) (use len(1) z(2) in simp)
    have nth: "xs ! i = q ! i" unfolding z(3) by (simp add: nth_append Q)
    have U: "?I (Suc i) (xs[i:=?f i])"
      unfolding z(3) by (subst Q) (simp add: list_update_append upt_Suc_append)
    show "wscale_price_at TYPE('l) ys i xs \<le> SPECT
      (emb (?I (Suc i)) (lift_acost (5 *m ?K)))"
      by (rule spec_postK[OF wscale_price_at_spec[OF x y two F(1)[OF z(2), folded nth] F(2)[OF z(2), folded nth]]])
         (simp only: nth, hypsubst, rule U)
  qed
  have X: "wscale_price TYPE('l) n ys q \<le>
      SPECT (emb (\<lambda>r. r = map ?f [0..<n]) (lift_acost ((6 * n + 1) *m ?K)))"
    unfolding wscale_price_def using L len(1) by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wscale_price_llvm =
  llvm_costed_refinement[OF wscale_price_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_price_simr[unfolded simr_def]]

lemma wfR2_wscale_price: "wfR2 (2 *m Kscale_price)"
  by (rule wfR2_costmult[OF wfR2_Kscale_price])

lemma scale_mag_fits:
  assumes "mag (x::int) \<le> B" "B < max_snat LENGTH('l::len2)"
  shows "x \<in> sints LENGTH('l)"
  by (rule wsints) (use assms in \<open>simp add: abs_less_iff; linarith\<close>)

end
