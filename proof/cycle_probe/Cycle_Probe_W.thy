section \<open>Timed row transformations for testing a smaller threshold\<close>
theory Cycle_Probe_W
  imports "Mikan_Cycle_Price.Cycle_Price" "Mikan_Scale_Step.Scale_Step_W"
begin
hide_const (open) Correctness.cost

type_synonym probe_params = "int \<times> nat \<times> int \<times> int"
abbreviation "probe_params_assn l \<equiv> sint_assn' l \<times>\<^sub>a snat_assn' l \<times>\<^sub>a sint_assn' l \<times>\<^sub>a sint_assn' l"

definition wprobe_edge ::
  "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> probe_params \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wprobe_edge TY dat p i = (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap,t) \<Rightarrow> doN {
    w \<leftarrow> mop_array_nth wl i;
    ASSERT (w*a \<in> sints LENGTH('l));
    wa \<leftarrow> SPECc2 ''mul'' (*) w a;
    ASSERT (j < LENGTH('l));
    wj \<leftarrow> SPECc2 ''ashr'' scale_div_pow2 wa j;
    ASSERT (wj+t \<in> sints LENGTH('l));
    z \<leftarrow> SPECc2 ''add'' (+) wj t;
    u \<leftarrow> mop_array_nth ef i;
    v \<leftarrow> mop_array_nth et i;
    qu \<leftarrow> mop_array_nth q u;
    qv \<leftarrow> mop_array_nth q v;
    ASSERT (z+qu \<in> sints LENGTH('l));
    y \<leftarrow> SPECc2 ''add'' (+) z qu;
    ASSERT (y-qv \<in> sints LENGTH('l));
    x \<leftarrow> SPECc2 ''sub'' (-) y qv;
    small \<leftarrow> SPECc2 ''icmp_slt'' (<) x cap;
    MIf small (RETURN x) (RETURN cap) })"

sepref_register "wprobe_edge TYPE('l::len2)"

sepref_def wprobe_edge_impl is "uncurry2 (PR_CONST (wprobe_edge TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (probe_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wprobe_edge_def
  by sepref

definition probe_value ::
  "wscale_inputs \<Rightarrow> probe_params \<Rightarrow> nat \<Rightarrow> int" where
  "probe_value dat p i = (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap,t) \<Rightarrow>
    min cap (scale_div_pow2 (wl ! i * a) j + t + q ! (ef ! i) - q ! (et ! i)))"

definition probe_fit ::
  "nat \<Rightarrow> wscale_inputs \<Rightarrow> probe_params \<Rightarrow> nat \<Rightarrow> bool" where
  "probe_fit l dat p i \<longleftrightarrow>
    (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap,t) \<Rightarrow>
      let u = ef ! i; v = et ! i; w = wl ! i * a;
          b = scale_div_pow2 w j + t; qu = q ! u; qv = q ! v
      in i < length wl \<and> i < length ef \<and> i < length et
        \<and> u < length q \<and> v < length q \<and> j < l
        \<and> w \<in> sints l \<and> b \<in> sints l
        \<and> b+qu \<in> sints l \<and> b+qu-qv \<in> sints l)"

lemma wprobe_edge_spec:
  assumes f: "probe_fit LENGTH('l::len2) dat p i"
  shows "wprobe_edge TYPE('l) dat p i \<le> SPECT
    (emb (\<lambda>r. r = probe_value dat p i) (lift_acost (12 *m Kscale_edge)))"
proof -
  obtain wl ef et q a j cap t where D: "dat = (wl,ef,et,q)" "p = (a,j,cap,t)"
    by (cases dat; cases p) auto
  let ?K = Kscale_edge
  let ?w = "wl ! i * a"
  let ?b = "scale_div_pow2 ?w j + t"
  let ?u = "ef ! i"
  let ?v = "et ! i"
  let ?s = "?b + q ! ?u"
  let ?x = "?s - q ! ?v"
  have F: "i < length wl" "i < length ef" "i < length et" "?u < length q" "?v < length q"
    "j < LENGTH('l)" "?w \<in> sints LENGTH('l)" "?b \<in> sints LENGTH('l)"
    "?s \<in> sints LENGTH('l)" "?x \<in> sints LENGTH('l)"
    using f unfolding D probe_fit_def prod.case Let_def by blast+
  have M: "MIf (?x < cap) (RETURNT ?x) (RETURNT cap) \<le> SPECT
    (emb (\<lambda>r. r = min cap ?x) (lift_acost ((0+1) *m ?K)))"
    by (rule mif_K[OF _ _ Kscale_edge_parts(8)]; rule spec_retK; simp)
  have E: "(12::nat) = (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(0+1))))))))))))"
    by presburger
  show ?thesis
    unfolding D wprobe_edge_def probe_value_def prod.case
    apply (subst E)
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
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(5)]], hypsubst)
    apply (rule spec_assertK[OF F(10)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(6)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(7)]], hypsubst)
    by (rule M)
qed

definition wprobe_costs where
  "wprobe_costs TY dat par m = nmap TY (sint_assn' TY) 0 m (wprobe_edge TY dat par)"

definition wprobe_double :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wprobe_double TY n q = nmap TY (sint_assn' TY) 0 n (\<lambda>i. doN {
    x \<leftarrow> mop_array_nth q i;
    ASSERT (x+x \<in> sints LENGTH('l));
    SPECc2 ''add'' (+) x x })"

definition wprobe_sum :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wprobe_sum TY n q ys = nmap TY (sint_assn' TY) 0 n (\<lambda>i. doN {
    x \<leftarrow> mop_array_nth q i;
    y \<leftarrow> mop_array_nth ys i;
    ASSERT (x+y \<in> sints LENGTH('l));
    SPECc2 ''add'' (+) x y })"

sepref_register "wprobe_costs TYPE('l::len2)" "wprobe_double TYPE('l::len2)" "wprobe_sum TYPE('l::len2)"

sepref_def wprobe_costs_impl is "uncurry2 (PR_CONST (wprobe_costs TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (probe_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_costs_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)") by sepref_solver

sepref_def wprobe_double_impl is "uncurry (PR_CONST (wprobe_double TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_double_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)") by sepref_solver

sepref_def wprobe_sum_impl is "uncurry2 (PR_CONST (wprobe_sum TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_sum_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)") by sepref_solver

definition map_charge where
  "map_charge B = B + mop_array_upd_cost + for_it_cost + Kflat_copy"

lemma map_charge_wf: "wfR2 B \<Longrightarrow> wfR2 (map_charge B)"
  by (simp add: map_charge_def wfR2_Kflat_copy for_it_cost_def)

lemma map_charge_rule:
  fixes f :: "nat \<Rightarrow> 'a::mag"
  assumes n: "n < max_snat LENGTH('l::len2)" and wf: "wfR2 B"
    and g: "\<And>i. i<n \<Longrightarrow> g i \<le> SPECT (emb (\<lambda>x. x=f i) (lift_acost B))"
  shows "nmap TYPE('l) A d n g \<le> SPECT (emb (\<lambda>x. x=map f [0..<n])
     (lift_acost ((2*n+1) *m map_charge B)))"
proof -
  have run: "simr (=) (map_charge B) (tmap 1 f [0..<n]) (nmap TYPE('l) A d n g)"
  proof (rule tmap_sim[OF _ n _ wf])
    show "n=length [0..<n]" by simp
    show "g i \<le> SPECT (emb (\<lambda>x. x=f ([0..<n]!i)) (lift_acost B))" if i: "i<n" for i
      using g[OF i] i by simp
    show "B + mop_array_upd_cost + for_it_cost \<le> 1 *m map_charge B"
      unfolding map_charge_def costmult_one by (fast intro: acost_le_add_right_trans acost_le_add_left_trans acost_le_refl)
    show "cost'_narray_new n + for_exit_cost \<le> (n+1) *m map_charge B"
      by (rule acost_le_trans_nat[OF Kflat_copy_alloc costmult_mono_right])
         (unfold map_charge_def, fast intro: acost_le_add_left_trans acost_le_refl)
  qed
  show ?thesis using run unfolding simr_def tmap_eq tick_simps by (simp add: mult_2 add_ac)
qed

abbreviation "Kprobe_map \<equiv> map_charge (12 *m Kscale_edge)"
lemma wfR2_Kprobe_map: "wfR2 Kprobe_map"
  by (rule map_charge_wf, rule wfR2_costmult[OF wfR2_Kscale_edge])

context cycle_machine
begin

lemma probe_edge_fit:
  assumes pq: "trial_size i r h p" and i: "i \<le> ccount" and j: "j \<le> ccount" and k: "k<arc_count"
  shows "probe_fit LENGTH('l) (costs w,ef,et,H.price p) (cmult,j,4*int N+4,h-2) k"
proof -
  note ids = arc_ids[OF k]
  let ?x = "costs w!k * cmult"
  let ?b = "scale_div_pow2 ?x j + (h-2)"
  let ?u = "p (ef!k)" and ?v = "p (et!k)"
  have len: "length (costs w) = arc_count" by (simp add: costs_def)
  have c: "mag (costs w!k) \<le> Y" by (rule mag_nth_le[OF sizes(3)]) (simp only: len k)
  have jl: "j < LENGTH('l)" using j cycle_shifts(2) by arith
  note mh = cycle_magnitudes(1)[OF pq i]
  note mu = cycle_magnitudes(2)[OF pq i ids(2)]
  note mv = cycle_magnitudes(2)[OF pq i ids(3)]
  have div: "mag (scale_div_pow2 ?x j) \<le> price_limit"
    unfolding scale_div_pow2_def by (rule order_trans[OF mag_div_int cycle_scaled[OF c]]) simp
  have b: "mag ?b \<le> 2*price_limit+2"
    by (rule order_trans[OF mag_add_le]) (use div mh mag_diff_le[of h 2] in \<open>simp; linarith\<close>)
  have s: "mag (?b+?u) \<le> 3*price_limit+2"
    by (rule order_trans[OF mag_add_le]) (use b mu in linarith)
  have d: "mag (?b+?u-?v) \<le> 4*price_limit+2"
    by (rule order_trans[OF mag_diff_le]) (use s mv in linarith)
  have fit: "?x\<in>sints LENGTH('l)" "?b\<in>sints LENGTH('l)" "?b+?u\<in>sints LENGTH('l)"
       "?b+?u-?v\<in>sints LENGTH('l)"
    by (rule cfits, use b s d cycle_scaled[OF c] in \<open>unfold distrib_left; linarith\<close>)+
  show ?thesis unfolding probe_fit_def prod.case Let_def
    by (simp add: jl k len ends_len ids(2,3) fit)
qed

lemma probe_row:
  assumes pq: "trial_size i r h p" and i: "i \<le> ccount" and j: "j \<le> ccount"
  shows "wprobe_costs TYPE('l) (costs w,ef,et,H.price p) (cmult,j,4*int N+4,h-2) arc_count \<le>
     SPECT (emb (\<lambda>x. x=costs (S.probe_cost j h p)) (lift_acost ((2*arc_count+1) *m Kprobe_map)))"
proof -
  have eq: "map (probe_value (costs w,ef,et,H.price p) (cmult,j,4*int N+4,h-2)) [0..<arc_count] =
        costs (S.probe_cost j h p)"
  proof (unfold costs_def[of "S.probe_cost j h p"], rule map_cong[OF refl])
    fix k assume "k \<in> set [0..<arc_count]"
    then have k: "k<arc_count" by simp
    show "probe_value (costs w,ef,et,H.price p) (cmult,j,4*int N+4,h-2) k =
        S.probe_cost j h p (ef!k) (et!k)"
      by (simp add: probe_value_def S.probe_cost_def S.slack_def S.prefix_def
         scale_div_pow2_def arc_ids(2-4)[OF k] algebra_simps)
  qed
  show ?thesis unfolding wprobe_costs_def eq[symmetric]
    by (rule map_charge_rule[OF fits(5) wfR2_costmult[OF wfR2_Kscale_edge]
        wprobe_edge_spec[OF probe_edge_fit[OF pq i j]]])
qed

lemma probe_double:
  assumes pq: "trial_size i r h p" and i: "i\<le>ccount"
  shows "wprobe_double TYPE('l) N (H.price p) \<le> SPECT (emb (\<lambda>x. x=H.price (\<lambda>u. 2*p u))
    (lift_acost ((2*N+1) *m Kprobe_map)))"
proof (unfold wprobe_double_def, rule map_charge_rule[OF fits(4) wfR2_costmult[OF wfR2_Kscale_edge]])
  fix u assume u: "u<N"
  have l: "u<length (H.price p)" using u by simp
  have a: "H.price p ! u + H.price p ! u \<in> sints LENGTH('l)"
    using cfits_low(2)[OF cycle_magnitudes(2)[OF pq i u]] u by (simp only: mult_2; simp)
  show "doN {x \<leftarrow> mop_array_nth (H.price p) u; ASSERT (x+x \<in> sints LENGTH('l));
          SPECc2 ''add'' (+) x x} \<le> SPECT (emb (\<lambda>x. x=2*p u) (lift_acost (12 *m Kscale_edge)))"
    apply (rule spec_moreK, rule spec_bindK[OF nth_K[OF l Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF a])
    apply (rule spec_postK[OF specc2_K[OF Kscale_edge_parts(5)]])
    apply (simp only: mult_2)
    using u by simp_all
qed

lemma probe_sum:
  assumes pq: "trial_size i r h (\<lambda>u. p u + ys!u)" and i: "i\<le>ccount" and len: "length ys=N"
  shows "wprobe_sum TYPE('l) N (H.price p) ys \<le> SPECT (emb (\<lambda>x. x=H.price (\<lambda>u. p u + ys!u))
    (lift_acost ((2*N+1) *m Kprobe_map)))"
proof (unfold wprobe_sum_def, rule map_charge_rule[OF fits(4) wfR2_costmult[OF wfR2_Kscale_edge]])
  fix u assume u: "u<N"
  have l: "u<length (H.price p)" "u<length ys" using u len by simp_all
  have a: "H.price p ! u + ys!u \<in> sints LENGTH('l)"
    using cfits_low(1)[OF cycle_magnitudes(2)[OF pq i u]] u by simp
  show "doN {x \<leftarrow> mop_array_nth (H.price p) u; y \<leftarrow> mop_array_nth ys u;
          ASSERT (x+y \<in> sints LENGTH('l)); SPECc2 ''add'' (+) x y}
       \<le> SPECT (emb (\<lambda>x. x=p u + ys!u) (lift_acost (12 *m Kscale_edge)))"
    apply (rule spec_moreK, rule spec_bindK[OF nth_K[OF l(1) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF l(2) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF a])
    apply (rule spec_postK[OF specc2_K[OF Kscale_edge_parts(5)]])
    using u by simp_all
qed

end

end
