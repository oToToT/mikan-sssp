section \<open>Testing a compact target against the current remainder\<close>
theory Batch_Intersect_W
  imports "Mikan_Batch_LLVM.Batch_Search_Cost_W"
begin

text \<open>Scan the exact list once. Copy its surviving members into a
  reusable array, remembering the number of valid slots. Accumulate
  the original and surviving masses together. A tie skips the target.\<close>

type_synonym wintersection = "nat \<times> nat \<times> nat \<times> nat list"
abbreviation "wintersection_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a cpnat_assn TY"

definition wtarget_slot :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> wintersection \<Rightarrow> (wintersection,ecost) nrest" where
  "wtarget_slot TY mass ua vs i s = (case s of (u,v,j,a) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth vs i;
     m \<leftarrow> mop_array_nth mass x;
     yes \<leftarrow> mop_array_nth ua x;
     ASSERT (u+m < max_snat LENGTH('l));
     total \<leftarrow> SPECc2 ''add'' (+) u m;
     MIf yes (doN {
       ASSERT (v+m < max_snat LENGTH('l) \<and> j+1 < max_snat LENGTH('l));
       kept \<leftarrow> SPECc2 ''add'' (+) v m;
       k \<leftarrow> SPECc2 ''add'' (+) j 1;
       b \<leftarrow> mop_array_upd a j x;
       RETURN (total,kept,k,b) })
       (RETURN (total,v,j,a)) })"

definition wtarget_scan :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (bool \<times> nat \<times> nat \<times> nat list,ecost) nrest" where
  "wtarget_scan TY mass ua vs z a = doN {
     (u,v,j,b) \<leftarrow> wfor TY 0 z (wtarget_slot TY mass ua vs) (0,0,0,a);
     ASSERT (v+v < max_snat LENGTH('l));
     twice \<leftarrow> SPECc2 ''add'' (+) v v;
     go \<leftarrow> SPECc2 ''icmp_slt'' (<) u twice;
     RETURN (go,v,j,b) }"

sepref_register "wtarget_slot TYPE('l::len2)" "wtarget_scan TYPE('l::len2)"

sepref_def wtarget_slot_impl is "uncurry4 (PR_CONST (wtarget_slot TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wintersection_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wintersection_assn TYPE('l)"
  unfolding PR_CONST_def wtarget_slot_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wtarget_scan_impl is "uncurry4 (PR_CONST (wtarget_scan TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a cpnat_assn TYPE('l)"
  unfolding PR_CONST_def wtarget_scan_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver


definition Ktarget_slot :: "(char list,nat) acost" where
  "Ktarget_slot = Kseed_install + cost ''if'' 1"

lemma slot_parts:
  "mop_array_nth_cost \<le> Ktarget_slot" "cost ''add'' 1 \<le> Ktarget_slot"
  "mop_array_upd_cost \<le> Ktarget_slot" "cost ''if'' 1 \<le> Ktarget_slot"
  unfolding Ktarget_slot_def by (fast intro: seed_install_parts acost_le_add_right_trans acost_le_add_left)+

definition Ktarget :: "(char list,nat) acost" where
  "Ktarget = (8 *m Ktarget_slot) + for_it_cost + for_exit_cost + cost ''add'' 1 + cost ''icmp_slt'' 1"

lemma wfR2_Ktarget_slot: "wfR2 Ktarget_slot" by (simp add: Ktarget_slot_def wfR2_Kseed_install)
lemma wfR2_Ktarget: "wfR2 Ktarget"
  by (simp add: Ktarget_def wfR2_costmult wfR2_Ktarget_slot for_it_cost_def for_exit_cost_def)

lemma target_parts:
  "(8 *m Ktarget_slot) + for_it_cost \<le> Ktarget" "for_exit_cost \<le> Ktarget"
  "cost ''add'' 1 \<le> Ktarget" "cost ''icmp_slt'' 1 \<le> Ktarget"
  unfolding Ktarget_def by (fast intro: acost_le_refl acost_le_add_right_trans acost_le_add_left_trans)+

definition add_target where
  "add_target mass ua x u v j a =
    (if ua!x then (u+mass!x,v+mass!x,j+1,a[j:=x]) else (u+mass!x,v,j,a))"

lemma target_slot:
  assumes i: "i < length vs" and x: "vs!i < length mass" "vs!i < length ua"
    and j: "j < length a" and v: "v \<le> u"
    and fit: "u+mass!(vs!i) < max_snat LENGTH('l::len2)" "j+1 < max_snat LENGTH('l)"
  shows "wtarget_slot TYPE('l) mass ua vs i (u,v,j,a) \<le>
    SPECT (emb (\<lambda>z. z = add_target mass ua (vs!i) u v j a) (lift_acost (8 *m Ktarget_slot)))"
proof -
  have f: "v+mass!(vs!i) < max_snat LENGTH('l)" using fit(1) v by arith
  have upd: "mop_array_upd a j (vs!i) \<le>
      SPECT (emb (\<lambda>r. r = a[j:=vs!i]) (lift_acost (1 *m Ktarget_slot)))"
    by (rule spec_oneK[OF array_upd_spec[OF j] slot_parts(3)])
  have eq: "(8::nat) = 1+(1+(1+(1+((1+(1+(1+0)))+1))))" by simp
  show ?thesis unfolding wtarget_slot_def prod.case
    apply (subst eq)
    apply (rule spec_bindK[OF nth_K[OF i slot_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF x(1) slot_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF x(2) slot_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF fit(1)])
    apply (rule spec_bindK[OF specc2_K[OF slot_parts(2)]], hypsubst)
    apply (rule mif_K[OF _ _ slot_parts(4)])
    apply (rule spec_assertK[OF conjI[OF f fit(2)]])
    apply (rule spec_bindK[OF specc2_K[OF slot_parts(2)]], hypsubst)+
    apply (rule spec_bindK[OF upd], hypsubst)
    by (rule spec_retK; simp only: add_target_def if_True if_False)+
qed

definition target_copy :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "target_copy xs a = xs @ drop (length xs) a"

lemma copy_next:
  assumes len: "length xs < length a"
  shows "(target_copy xs a)[length xs := x] = target_copy (xs@[x]) a"
proof -
  have d: "drop (length xs) a = a!length xs # drop (Suc (length xs)) a"
    by (rule Cons_nth_drop_Suc[OF len, symmetric])
  show ?thesis unfolding target_copy_def d by (simp add: list_update_append)
qed

abbreviation "marked_part ua xs \<equiv> filter ((!) ua) xs"
abbreviation "list_mass mass xs \<equiv> sum_list (map ((!) (mass::nat list)) xs)"

definition partial_target :: "nat list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wintersection" where
  "partial_target mass ua a xs =
    (list_mass mass xs, list_mass mass (marked_part ua xs), length (marked_part ua xs),
      target_copy (marked_part ua xs) a)"

lemma add_slot:
  assumes len: "length xs < length a"
  shows "add_target mass ua x (list_mass mass xs) (list_mass mass (marked_part ua xs))
       (length (marked_part ua xs)) (target_copy (marked_part ua xs) a) = partial_target mass ua a (xs@[x])"
proof -
  have l: "length (marked_part ua xs) < length a" by (rule le_less_trans[OF length_filter_le len])
  show ?thesis by (cases "ua!x") (simp_all add: partial_target_def add_target_def copy_next[OF l])
qed

lemma slot_prefix_mass:
  assumes i: "i < length vs"
  shows "list_mass mass (take i vs) + mass!(vs!i) \<le> list_mass mass vs"
proof -
  have eq: "vs = take i vs @ vs!i # drop (Suc i) vs"
    using id_take_nth_drop[OF i] by simp
  have "list_mass mass vs = list_mass mass (take i vs @ vs!i # drop (Suc i) vs)" by (rule arg_cong[where f="\<lambda>vs. list_mass mass vs", OF eq])
  then show ?thesis by simp
qed

lemma next_slot:
  assumes data: "length vs \<le> length a" "\<forall>x\<in>set vs. x < length mass" "\<forall>x\<in>set vs. x < length ua"
    and fit: "length vs < max_snat LENGTH('l::len2)" "list_mass mass vs < max_snat LENGTH('l)"
    and i: "i < length vs"
  shows "wtarget_slot TYPE('l) mass ua vs i (partial_target mass ua a (take i vs)) \<le>
    SPECT (emb (\<lambda>z. z = partial_target mass ua a (take (Suc i) vs)) (lift_acost (8 *m Ktarget_slot)))"
proof -
  let ?xs = "take i vs" and ?ys = "marked_part ua (take i vs)"
  have x: "vs!i < length mass" "vs!i < length ua" using data(2,3) nth_mem[OF i] by blast+
  have le: "length ?ys \<le> i" using length_filter_le[of "(!) ua" ?xs] by simp
  have sz: "length ?xs < length a" "length ?ys < length a" using le data(1) i by (simp only: length_take; arith)+
  have buffer: "length ?ys < length (target_copy ?ys a)" using sz(2) unfolding target_copy_def by simp
  have cap: "length ?ys+1 < max_snat LENGTH('l)" using fit(1) le i by arith
  note h = target_slot[where u="list_mass mass ?xs" and v="list_mass mass ?ys", OF i x buffer
    sum_list_filter_le_nat le_less_trans[OF slot_prefix_mass[OF i] fit(2)] cap]
  show ?thesis unfolding take_Suc_conv_app_nth[OF i] add_slot[OF sz(1), symmetric]
    by (subst partial_target_def) (rule h)
qed

lemma target_loop:
  assumes data: "length vs \<le> length a" "\<forall>x\<in>set vs. x < length mass" "\<forall>x\<in>set vs. x < length ua"
    and fit: "length vs < max_snat LENGTH('l::len2)" "list_mass mass vs < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 (length vs) (wtarget_slot TYPE('l) mass ua vs) (0,0,0,a) \<le>
    SPECT (emb (\<lambda>z. z = partial_target mass ua a vs) (lift_acost ((length vs + 1) *m Ktarget)))"
proof -
  let ?I = "\<lambda>i z. z = partial_target mass ua a (take i vs)"
  have loop: "wfor TYPE('l) 0 (length vs) (wtarget_slot TYPE('l) mass ua vs) (0,0,0,a) \<le>
    SPECT (emb (?I (length vs)) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<length vs]) + 1) *m Ktarget)))"
  proof (rule wfor_nrule[OF zero_le fit(1), where I="?I" and C="\<lambda>_. 8 *m Ktarget_slot"])
    show "?I 0 (0,0,0,a)" by (simp add: partial_target_def target_copy_def)
    show "wfR2 (8 *m Ktarget_slot)" by (rule wfR2_costmult[OF wfR2_Ktarget_slot])
    show "8 *m Ktarget_slot + for_it_cost \<le> 1 *m Ktarget" by (simp only: costmult_one target_parts(1))
    show "for_exit_cost \<le> Ktarget" by (rule target_parts(2))
  next
    fix i s assume "0 \<le> i" and i: "i < length vs" and s: "?I i s"
    show "wtarget_slot TYPE('l) mass ua vs i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (8 *m Ktarget_slot)))"
      unfolding s by (rule next_slot[OF data fit i])
  qed
  have sum: "sum_list (map (\<lambda>_. 1::nat) ys) = length ys" for ys :: "nat list" by (induction ys) simp_all
  show ?thesis using loop by (simp only: sum length_upt diff_zero take_all order_refl)
qed

definition target_answer where
  "target_answer mass ua a vs =
    (let xs = marked_part ua vs; q = list_mass mass xs in
      (list_mass mass vs < 2*q,q,length xs,target_copy xs a))"

theorem target_scan:
  assumes data: "length vs \<le> length a" "\<forall>x\<in>set vs. x < length mass" "\<forall>x\<in>set vs. x < length ua"
    and fit: "length vs < max_snat LENGTH('l::len2)" "2 * list_mass mass vs < max_snat LENGTH('l)"
  shows "wtarget_scan TYPE('l) mass ua vs (length vs) a \<le>
    SPECT (emb (\<lambda>z. z = target_answer mass ua a vs) (lift_acost ((length vs + 3) *m Ktarget)))"
proof -
  have f: "list_mass mass vs < max_snat LENGTH('l)" using fit(2) by arith
  let ?q = "list_mass mass (marked_part ua vs)"
  have lim: "?q+?q < max_snat LENGTH('l)"
    using sum_list_filter_le_nat[of "(!) mass" "(!) ua" vs] fit(2) by arith
  have eq: "length vs + 3 = length vs + 1 + (1+(1+0))" by arith
  show ?thesis unfolding wtarget_scan_def eq
    apply (rule spec_bindK[OF target_loop[OF data fit(1) f]], hypsubst)
    apply (simp only: partial_target_def prod.case)
    apply (rule spec_assertK[OF lim])
    apply (rule spec_bindK[OF specc2_K[OF target_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF target_parts(4)]], hypsubst)
    by (rule spec_retK) (simp add: target_answer_def Let_def mult_2)
qed

context band_ram
begin

lemma marked_vertices:
  assumes vs: "set vs = Z" and Z: "Z \<subseteq> V" and U: "U = {v. v < Suc (Suc N) \<and> ua!v}"
  shows "set (marked_part ua vs) = Z \<inter> U"
  using vs Z region unfolding U by auto

lemma list_volume:
  assumes vs: "distinct vs" "set vs = Z" and Z: "Z \<subseteq> V" and n: "length mass = N"
  shows "list_mass (mass @ extra_mass) vs = G.vol Z"
proof -
  have "list_mass (mass @ extra_mass) vs = sum ((!) (mass @ extra_mass)) (set vs)"
    using vs(1) by (simp add: sum_list_distinct_conv_sum_set)
  also have "\<dots> = G.vol Z" unfolding vs(2) G.vol_def
    by (rule sum.cong[OF refl]) (use Z region n in \<open>auto simp: nth_append\<close>)
  finally show ?thesis .
qed

lemma target_capacity:
  assumes d: "distinct vs" and v: "set vs = Z" and Z: "Z \<subseteq> V"
  shows "length vs \<le> N" "length vs \<le> G.vol Z"
proof -
  have eq: "length vs = card Z" using d v distinct_card[OF d] by simp
  have z: "Z \<subseteq> {..<N}" using region Z by blast
  show "length vs \<le> N" using card_mono[OF finite_lessThan z] eq by simp
  have "length vs = (\<Sum>v\<in>Z. 1::nat)" using eq by simp
  also have "\<dots> \<le> G.vol Z" unfolding G.vol_def by (rule sum_mono) (rule mass_pos, use z in blast)
  finally show "length vs \<le> G.vol Z" .
qed

theorem target_bound:
  assumes vs: "distinct vs" "set vs = Z" and Z: "Z \<subseteq> V" "0 < G.vol Z"
    and U: "U = {v. v < Suc (Suc N) \<and> ua!v}"
    and n: "length mass = N" "length ua = Suc (Suc N)" "length a = N"
    and C: "bconst B" and fit: "2*B+4 < max_snat LENGTH('l::len2)"
  shows "wtarget_scan TYPE('l) (mass @ extra_mass) ua vs (length vs) a \<le>
    SPECT (emb (\<lambda>x. x = (G.vol Z < 2*G.vol (Z \<inter> U), G.vol (Z \<inter> U),
      length (marked_part ua vs),target_copy (marked_part ua vs) a)) (lift_acost ((4 * G.vol Z) *m Ktarget)))"
proof -
  note cap = target_capacity[OF vs Z(1)]
  have nB: "N \<le> B" using C unfolding bconst_def by blast
  have zB: "G.vol Z \<le> B" by (rule bconst_T1[OF C order_trans[OF G.vol_mono[OF Z(1) subset_refl] Tm]])
  have d: "distinct (marked_part ua vs)" by (rule distinct_filter[OF vs(1)])
  note m = list_volume[where extra_mass=extra_mass, OF vs Z(1) n(1)]
  have s: "list_mass (mass @ extra_mass) (marked_part ua vs) = G.vol (Z \<inter> U)"
    by (rule list_volume[OF d marked_vertices[OF vs(2) Z(1) U] _ n(1)]) (use Z(1) in blast)
  have data: "length vs \<le> length a" "\<forall>x\<in>set vs. x < length (mass @ extra_mass)" "\<forall>x\<in>set vs. x < length ua"
    using cap(1) vs(2) Z(1) region by (auto simp: n)
  have f: "length vs < max_snat LENGTH('l)" "2 * list_mass (mass @ extra_mass) vs < max_snat LENGTH('l)"
    unfolding m using fit zB nB cap(1) by arith+
  have lim: "length vs + 3 \<le> 4 * G.vol Z" using cap(2) Z(2) by arith
  show ?thesis by (rule spec_moreK[OF target_scan[OF data f, unfolded target_answer_def Let_def s m] lim])
qed

lemmas wtarget_scan_llvm =
  llvm_costed_refinement[OF wtarget_scan_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] target_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wtarget_scan_llvm wfR2_Ktarget})
  then () else error "Unexpected oracle in the live target scan"
\<close>

context band_ram
begin

abbreviation "scan_limits X e \<equiv>
  sum_list (map (\<lambda>A. sum_list (map (\<lambda>Z. 4*G.vol Z) (targets X (2^e) A))) (pass_list X e))"

lemma all_scan_limits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "scan_limits X e \<le> 16 * G.vol X"
proof -
  let ?ps = "pass_list X e"
  have sub: "P \<subseteq> X" if "P \<in> set ?ps" for P
    by (rule division_trace_bound(4)[OF X inv _ that], rule seed_search_removes, assumption+)
  have scaled: "sum_list (map (\<lambda>Z. 4*G.vol Z) xs) = 4 * sum_list (map G.vol xs)" for xs
    by (induction xs) (simp_all add: distrib_left)
  have pay: "sum_list (map (\<lambda>Z. 4*G.vol Z) (targets X (2^e) A)) \<le> 4*G.vol A"
    if "A \<in> set ?ps" for A
  proof -
    have bound: "sum_list (map G.vol (targets X (2^e) A)) \<le> G.vol A"
      using targets_mass[where R=UNIV and X=X and t="2^e", OF subset_trans[OF sub[OF that] X]] by simp
    show ?thesis unfolding scaled by (rule mult_le_mono2[OF bound])
  qed
  have "scan_limits X e \<le> sum_list (map (\<lambda>A. 4*G.vol A) ?ps)" by (rule sum_list_mono, rule pay, assumption)
  also have "\<dots> = 4 * sum_list (map G.vol ?ps)" by (rule scaled)
  also have "\<dots> \<le> 4 * (4*G.vol X)" by (rule mult_le_mono2[OF batch_divisions(3)[OF X inv]])
  also have "\<dots> = 16 * G.vol X" by simp
  finally show ?thesis .
qed

end
ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.all_scan_limits})
  then () else error "Unexpected oracle in the total target scan bound"
\<close>
end
