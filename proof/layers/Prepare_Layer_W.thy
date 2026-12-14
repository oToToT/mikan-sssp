section \<open>Preparing the base case of a sequence of merges\<close>
theory Prepare_Layer_W
  imports Layer_Mark_W
begin

hide_const (open) Correctness.cost

subsection \<open>Preparing the marked target regions for the inner restriction\<close>

type_synonym wtgi_row = "nat \<times> nat list"
type_synonym wtgi_out = "cp_children \<times> nat list \<times> wtarget_rows"

abbreviation "wtgi_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a wtarget_assn TY"

text \<open>Target vertex arrays have exact lengths. One scan counts the selected
  vertices and a second fills the reserved slots in input order. Each source
  record is borrowed while its target is prepared and returned to its slot.\<close>

definition wtgi_count_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow>
    nat \<Rightarrow> (nat, ecost) nrest" where
  "wtgi_count_at TY vs mb i c = doN {
     v \<leftarrow> mop_array_nth vs i;
     take \<leftarrow> mop_array_nth mb v;
     MIf take (doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 }) (RETURN c) }"

definition wtgi_fill_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow>
    wtgi_row \<Rightarrow> (wtgi_row, ecost) nrest" where
  "wtgi_fill_at TY vs mb i p = (case p of (c,out) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth vs i;
     take \<leftarrow> mop_array_nth mb v;
     MIf take (doN {
       out \<leftarrow> mop_array_upd out c v;
       ASSERT (c+1 < max_snat LENGTH('l));
       c \<leftarrow> SPECc2 ''add'' (+) c 1;
       RETURN (c,out) }) (RETURN (c,out)) })"

definition wtgi_filter :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow>
    (wtgi_row, ecost) nrest" where
  "wtgi_filter TY vs mb n = doN {
     c \<leftarrow> wfor TY 0 n (wtgi_count_at TY vs mb) 0;
     out \<leftarrow> mop_array_new (snat_assn' TY) 0 c;
     wfor TY 0 n (wtgi_fill_at TY vs mb) (0,out) }"

definition wtgi_at :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wtgi_out \<Rightarrow>
    (wtgi_out, ecost) nrest" where
  "wtgi_at TY mb j t = (case t of (cs,ids,rows) \<Rightarrow> doN {
     ((n,vs,ys),cs) \<leftarrow> mop_oarray_extract cs j;
     target \<leftarrow> wtgi_filter TY vs mb n;
     cs \<leftarrow> mop_oarray_upd cs j (n,vs,ys);
     ids \<leftarrow> mop_array_upd ids j j;
     rows \<leftarrow> mop_oarray_upd rows j target;
     RETURN (cs,ids,rows) })"

definition wtgi :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> bool list \<Rightarrow>
    (wtgi_out, ecost) nrest" where
  "wtgi TY m cs mb = doN {
     ids \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     rows \<leftarrow> mop_oarray_new m;
     wfor TY 0 m (wtgi_at TY mb) (cs,ids,rows) }"

sepref_register "wtgi_count_at TYPE('l::len2)" "wtgi_fill_at TYPE('l::len2)"
  "wtgi_filter TYPE('l::len2)" "wtgi_at TYPE('l::len2)" "wtgi TYPE('l::len2)"

sepref_def wtgi_count_at_impl is "uncurry3 (PR_CONST (wtgi_count_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wtgi_count_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wtgi_fill_at_impl is "uncurry3 (PR_CONST (wtgi_fill_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wtarget_row_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wtarget_row_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_fill_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wtgi_filter_impl is "uncurry2 (PR_CONST (wtgi_filter TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wtarget_row_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_filter_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wtgi_at_impl is "uncurry2 (PR_CONST (wtgi_at TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k
    *\<^sub>a (wtgi_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wtgi_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_at_def by sepref

sepref_def wtgi_impl is "uncurry2 (PR_CONST (wtgi TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d
    *\<^sub>a (array_assn bool1_assn)\<^sup>k \<rightarrow>\<^sub>a wtgi_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>Band Targets Spec\<close>

definition Ktgi0 :: "(char list, nat) acost" where
  "Ktgi0 = mop_array_nth_cost + (mop_array_upd_cost + (cost ''add'' 1 + (cost ''if'' 1 +
    (for_it_cost + (for_exit_cost + cost'_narray_new 1)))))"

lemma Ktgi0_parts:
  "mop_array_nth_cost \<le> Ktgi0" "mop_array_upd_cost \<le> Ktgi0" "cost ''add'' 1 \<le> Ktgi0"
  "cost ''if'' 1 \<le> Ktgi0" "for_it_cost \<le> Ktgi0" "for_exit_cost \<le> Ktgi0"
  "cost'_narray_new 1 \<le> Ktgi0"
  unfolding Ktgi0_def by kh_le+

lemma wfR2_Ktgi0: "wfR2 Ktgi0"
  unfolding Ktgi0_def for_it_cost_def for_exit_cost_def by simp

lemma wtgi_loop_cost:
  "a *m Ktgi0 + for_it_cost \<le> (a + 1) *m Ktgi0"
  unfolding costmult_add_left costmult_one
  by (rule acost_add_mono_nat[OF acost_le_refl Ktgi0_parts(5)])

lemma wtgi_count_at_spec:
  assumes i: "i < length vs" and v: "vs ! i < length mb"
    and fit: "c+1 < max_snat LENGTH('l::len2)"
  shows "wtgi_count_at TYPE('l) vs mb i c \<le> SPECT
    (emb (\<lambda>r. r = (if mb ! (vs ! i) then c+1 else c)) (lift_acost (4 *m Ktgi0)))"
proof -
  let ?g = "mb ! (vs ! i)"
  let ?P = "\<lambda>r. r = (if ?g then c+1 else c)"
  note K = Ktgi0_parts
  have B: "MIf ?g (doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 }) (RETURN c)
      \<le> SPECT (emb ?P (lift_acost ((1 + 1) *m Ktgi0)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume G: ?g
    show "doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 }
        \<le> SPECT (emb ?P (lift_acost (1 *m Ktgi0)))"
      by (rule spec_assertK[OF fit], rule spec_postK[OF specc2_K[OF K(3)]]) (simp add: G)
  next
    assume "\<not> ?g"
    then show "RETURN c \<le> SPECT (emb ?P (lift_acost (1 *m Ktgi0)))" by (intro spec_retK) simp
  qed
  have E: "1 + (1 + (1 + 1)) = (4::nat)" by simp
  show ?thesis unfolding wtgi_count_at_def E[symmetric]
    apply (rule spec_bindK[OF nth_K[OF i K(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF v K(1)]], hypsubst)
    by (rule B)
qed

lemma wtgi_fill_at_spec:
  assumes i: "i < length vs" and v: "vs ! i < length mb"
    and fit: "c+1 < max_snat LENGTH('l::len2)" and upd: "mb ! (vs ! i) \<Longrightarrow> c < length out"
  shows "wtgi_fill_at TYPE('l) vs mb i (c,out) \<le> SPECT
    (emb (\<lambda>r. r = (if mb ! (vs ! i) then (c+1, out[c:=vs ! i]) else (c,out))) (lift_acost (5 *m Ktgi0)))"
proof -
  let ?g = "mb ! (vs ! i)"
  let ?v = "vs ! i"
  let ?P = "\<lambda>r. r = (if ?g then (c+1,out[c:=?v]) else (c,out))"
  let ?F = "doN { out \<leftarrow> mop_array_upd out c ?v;
     ASSERT (c+1 < max_snat LENGTH('l)); c \<leftarrow> SPECc2 ''add'' (+) c 1; RETURN (c,out) }"
  note K = Ktgi0_parts
  have B: "MIf ?g ?F (RETURN (c,out)) \<le> SPECT (emb ?P (lift_acost ((2 + 1) *m Ktgi0)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume G: ?g
    note U = spec_oneK[OF array_upd_spec[OF upd[OF G]] K(2), of ?v]
    have E: "1 + (1 + 0) = (2::nat)" by simp
    show "?F \<le> SPECT (emb ?P (lift_acost (2 *m Ktgi0)))"
      unfolding E[symmetric]
      apply (rule spec_bindK[OF U], hypsubst)
      apply (rule spec_assertK[OF fit])
      apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
      by (rule spec_retK[where n=0]) (simp add: G)
  next
    assume "\<not> ?g"
    then show "RETURN (c,out) \<le> SPECT (emb ?P (lift_acost (2 *m Ktgi0)))" by (intro spec_retK) simp
  qed
  have E: "1 + (1 + (2 + 1)) = (5::nat)" by simp
  show ?thesis unfolding wtgi_fill_at_def prod.case E[symmetric]
    apply (rule spec_bindK[OF nth_K[OF i K(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF v K(1)]], hypsubst)
    by (rule B)
qed


lemma wtgi_filter_prefix:
  "i < length vs \<Longrightarrow> filter P (take (Suc i) vs) =
    (if P (vs ! i) then filter P (take i vs) @ [vs ! i] else filter P (take i vs))"
  by (simp add: take_Suc_conv_app_nth)

lemma wtgi_filter_take_len:
  "length (filter P (take i vs)) \<le> length (filter P vs)"
proof -
  have E: "filter P (take i vs) @ filter P (drop i vs) = filter P vs"
    by (simp flip: filter_append)
  show ?thesis unfolding E[symmetric] length_append by simp
qed

lemma wtgi_count_for:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  shows "wfor TYPE('l) 0 n (wtgi_count_at TYPE('l) vs mb) 0 \<le> SPECT (emb
    (\<lambda>r. r = length (filter (\<lambda>v. mb ! v) vs)) (lift_acost ((5*n+1) *m Ktgi0)))"
proof -
  let ?P = "\<lambda>i c. c = length (filter (\<lambda>v. mb ! v) (take i vs))"
  have W: "wfor TYPE('l) 0 n (wtgi_count_at TYPE('l) vs mb) 0 \<le> SPECT (emb (?P n)
     (lift_acost ((sum_list (map (\<lambda>_. 5::nat) [0..<n]) + 1) *m Ktgi0)))"
  proof (rule wfor_nrule[OF zero_le fit(2), where I="?P" and C = "\<lambda>_. 4 *m Ktgi0"])
    show "?P 0 0" by simp
    show "wfR2 (4 *m Ktgi0)" by (rule wfR2_costmult[OF wfR2_Ktgi0])
    show "4 *m Ktgi0 + for_it_cost \<le> 5 *m Ktgi0" using wtgi_loop_cost[of 4] by simp
    show "for_exit_cost \<le> Ktgi0" by (rule Ktgi0_parts(6))
  next
    fix i c assume i: "0 \<le> i" "i < n" and c: "?P i c"
    have j: "i < length vs" using i fit by simp
    have v: "vs ! i < length mb" using j V by simp
    have d: "c \<le> i" unfolding c
      by (rule le_trans[OF length_filter_le]) simp
    have size: "c+1 < max_snat LENGTH('l)" using i fit d by linarith
    show "wtgi_count_at TYPE('l) vs mb i c \<le> SPECT (emb (?P (Suc i)) (lift_acost (4 *m Ktgi0)))"
      using wtgi_count_at_spec[OF j v size] unfolding c wtgi_filter_prefix[OF j]
      by (cases "mb ! (vs ! i)") simp_all
  qed
  show ?thesis using W by (simp add: fit(1) sum_list_triv mult.commute)
qed

lemma wtgi_fill_for:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  defines "xs \<equiv> filter (\<lambda>v. mb ! v) vs"
  shows "wfor TYPE('l) 0 n (wtgi_fill_at TYPE('l) vs mb) (0,replicate (length xs) 0) \<le> SPECT
    (emb (\<lambda>r. r = (length xs,xs)) (lift_acost ((6*n+1) *m Ktgi0)))"
proof -
  let ?f = "\<lambda>i. filter (\<lambda>v. mb ! v) (take i vs)"
  let ?n = "length xs"
  let ?out = "\<lambda>i. ?f i @ replicate (?n - length (?f i)) 0"
  let ?P = "\<lambda>i p. p = (length (?f i), ?out i)"
  have W: "wfor TYPE('l) 0 n (wtgi_fill_at TYPE('l) vs mb) (0,replicate ?n 0) \<le> SPECT
      (emb (?P n) (lift_acost ((sum_list (map (\<lambda>_. 6::nat) [0..<n])+1) *m Ktgi0)))"
  proof (rule wfor_nrule[OF zero_le fit(2), where I="?P" and C = "\<lambda>_. 5 *m Ktgi0"])
    show "?P 0 (0,replicate ?n 0)" by simp
    show "wfR2 (5 *m Ktgi0)" by (rule wfR2_costmult[OF wfR2_Ktgi0])
    show "5 *m Ktgi0 + for_it_cost \<le> 6 *m Ktgi0" using wtgi_loop_cost[of 5] by simp
    show "for_exit_cost \<le> Ktgi0" by (rule Ktgi0_parts(6))
  next
    fix i p assume i: "0 \<le> i" "i < n" and p: "?P i p"
    let ?g = "mb ! (vs ! i)"
    let ?c = "length (?f i)"
    have j: "i < length vs" using i fit by simp
    have v: "vs ! i < length mb" using j V by simp
    have d: "?c \<le> i" by (rule le_trans[OF length_filter_le]) simp
    have C: "?c+1 < max_snat LENGTH('l)" using i fit d by linarith
    note step = wtgi_filter_prefix[OF j, of "\<lambda>v. mb ! v"]
    have L: "length (?f (Suc i)) \<le> ?n" unfolding xs_def by (rule wtgi_filter_take_len)
    have N: "?c < length (?out i)" if G: ?g
      using L unfolding step using G by simp
    have U: "(?out i)[?c := vs ! i] = ?out (Suc i)" if G: ?g
    proof -
      have L': "?c < ?n" using L G unfolding step by simp
      have eq: "?n - ?c = Suc (?n - Suc ?c)" using L' by simp
      show ?thesis unfolding eq step using G
        by (simp add: list_update_length)
    qed
    show "wtgi_fill_at TYPE('l) vs mb i p \<le> SPECT (emb (?P (Suc i)) (lift_acost (5 *m Ktgi0)))"
      unfolding p
      apply (rule spec_postK[OF wtgi_fill_at_spec[OF j v C N]])
      by (cases ?g) (simp_all add: U step)
  qed
  show ?thesis using W by (simp add: fit(1) xs_def sum_list_triv mult.commute)
qed

lemma wtgi_filter_spec:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  defines "xs \<equiv> filter (\<lambda>v. mb ! v) vs"
  shows "wtgi_filter TYPE('l) vs mb n \<le> SPECT (emb (\<lambda>r. r = (length xs,xs))
    (lift_acost ((12*n+3) *m Ktgi0)))"
proof -
  note C = wtgi_count_for[OF fit V, folded xs_def]
  note F = wtgi_fill_for[OF fit V, folded xs_def]
  have l: "length xs \<le> n" unfolding xs_def fit(1) by (rule length_filter_le)
  have N: "mop_array_new (snat_assn' TYPE('l)) (0::nat) (length xs)
    \<le> SPECT (emb (\<lambda>r. r = replicate (length xs) 0) (lift_acost ((n+1)*m Ktgi0)))"
    by (rule spec_weaken[OF array_new_spec acost_le_trans_nat[OF narray_new_K[OF Ktgi0_parts(7)]
      costmult_mono_left]]) (use l in simp)
  have e: "(5*n+1)+((n+1)+(6*n+1)) = (12*n+3::nat)" for n by presburger
  show ?thesis unfolding wtgi_filter_def e[symmetric, of n]
    apply (rule spec_bindK[OF C], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    by (rule F)
qed


definition Ktgi_filter :: "(char list, nat) acost" where "Ktgi_filter = 12 *m Ktgi0"

lemma wfR2_Ktgi_filter: "wfR2 Ktgi_filter"
  unfolding Ktgi_filter_def by (rule wfR2_costmult[OF wfR2_Ktgi0])

lemma wtgi_filter_tfilt_simr:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  shows "simr (\<lambda>x y. x = (length y,y)) Ktgi_filter (tfilt (\<lambda>v. mb ! v) vs) (wtgi_filter TYPE('l) vs mb n)"
proof -
  have B: "12*n+3 \<le> (length vs+1)*12" using fit(1) by presburger
  show ?thesis unfolding simr_def tfilt_eq tick_simps Ktgi_filter_def costmult_assoc
    by (rule spec_weaken[OF wtgi_filter_spec[OF fit V] costmult_mono_left[OF B]])
qed

lemmas wtgi_filter_tfilt_llvm =
  llvm_costed_refinement[OF wtgi_filter_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wtgi_filter_tfilt_simr[unfolded simr_def]]

lemma wtgi_at_spec:
  assumes j: "j < length cs" "cs ! j = Some (cp_child_of child)" "j < length ids"
      "j < length rows" "rows ! j = None"
    and n: "length (fst child) < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set (fst child). v < length mb"
  defines "vs \<equiv> filter (\<lambda>v. mb ! v) (fst child)"
  shows "wtgi_at TYPE('l) mb j (cs,ids,rows) \<le> SPECT
    (emb (\<lambda>r. r = (cs, ids[j:=j], rows[j:=Some (length vs,vs)]))
      (lift_acost ((12*length (fst child)+7) *m Ktgi0)))"
proof -
  let ?z = "cp_child_of child"
  let ?cs = "cs[j:=None]"
  let ?n = "length (fst child)"
  note K = Ktgi0_parts
  note GET = spec_oneK[OF cp_extract_spec[OF j(1,2)] K(1), unfolded cp_child_of_def]
  have cj: "j < length ?cs" "?cs ! j = None" using j by simp_all
  have restore: "?cs[j := Some ?z] = cs"
    by (simp only: list_update_overwrite j(2)[symmetric] list_update_id)
  note PUT = upd_K[OF cj K(2), of ?z, unfolded restore cp_child_of_def]
  note F = wtgi_filter_spec[OF refl n V, folded vs_def]
  note U = spec_oneK[OF array_upd_spec[OF j(3)] K(2), of j]
  have e: "1 + ((12*d+3) + (1 + (1 + (1 + 0)))) = (12*d+7::nat)" for d by presburger
  show ?thesis unfolding wtgi_at_def prod.case e[symmetric, of ?n]
    apply (rule spec_bindK[OF GET], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF F], hypsubst)
    apply (rule spec_bindK[OF PUT], hypsubst)
    apply (rule spec_bindK[OF U], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF j(4,5) K(2)]], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: restore[unfolded cp_child_of_def])
qed

lemma wtgi_update_prefix:
  assumes i: "i < length xs"
  shows "(take i xs @ replicate (length xs - i) d)[i := xs ! i] =
       take (Suc i) xs @ replicate (length xs - Suc i) d"
proof -
  have E: "length xs - i = Suc (length xs - Suc i)" using i by simp
  have L: "length (take i xs) = i" using i by simp
  show ?thesis unfolding E take_Suc_conv_app_nth[OF i] replicate_Suc
    using list_update_length[of "take i xs" d "replicate (length xs - Suc i) d" "xs ! i"] L by simp
qed

definition Ktgi :: "(char list, nat) acost" where "Ktgi = 6 *m Ktgi0"

lemma wfR2_Ktgi: "wfR2 Ktgi"
  unfolding Ktgi_def by (rule wfR2_costmult[OF wfR2_Ktgi0])

lemma wtgi_spec:
  assumes m: "m = length srcs" "m < max_snat LENGTH('l::len2)"
    and row: "\<And>z. z \<in> set srcs \<Longrightarrow> length (fst z) < max_snat LENGTH('l)"
      "\<And>z. z \<in> set srcs \<Longrightarrow> \<forall>v\<in>set (fst z). v < length mb"
  shows "wtgi TYPE('l) m (cp_children_of srcs) mb \<le> SPECT
    (emb (\<lambda>r. r = (cp_children_of srcs, map fst (tval (ttgi srcs mb 0)), wtarget_rows (tval (ttgi srcs mb 0))))
      (lift_acost (ttime (ttgi srcs mb 0) *m Ktgi)))"
proof -
  let ?t = "ttgi srcs mb 0"
  let ?cs = "cp_children_of srcs"
  let ?tg = "tval ?t"
  let ?ids = "[0..<m]"
  let ?rows = "wtarget_rows ?tg"
  let ?A = "\<lambda>i. take i ?ids @ replicate (m-i) 0"
  let ?R = "\<lambda>i. take i ?rows @ replicate (m-i) None"
  let ?I = "\<lambda>i t. t = (?cs,?A i,?R i)"
  let ?c = "\<lambda>i. 12 * length (fst (srcs ! i))"
  have ids: "length ?ids = m" by simp
  have tg: "length ?tg = m" by (simp add: ttgi_eq m(1))
  have rows: "length ?rows = m" using tg by simp
  have ID: "map fst ?tg = ?ids"
    by (simp add: ttgi_eq m(1) map_map comp_def)
  have ALL: "wfor TYPE('l) 0 m (wtgi_at TYPE('l) mb) (?cs,replicate m 0,replicate m None) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>i. ?c i+8) [0..<m])+1) *m Ktgi0)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C = "\<lambda>i. (?c i+7) *m Ktgi0"])
    show "?I 0 (?cs,replicate m 0,replicate m None)" by simp
    show "wfR2 ((?c i+7) *m Ktgi0)" for i by (rule wfR2_costmult[OF wfR2_Ktgi0])
    have e: "(d+7)+1 = (d+8::nat)" for d by presburger
    show "(?c i+7) *m Ktgi0 + for_it_cost \<le> (?c i+8) *m Ktgi0" for i
      using wtgi_loop_cost[of "?c i+7"] unfolding e .
    show "for_exit_cost \<le> Ktgi0" by (rule Ktgi0_parts(6))
  next
    fix i t assume i: "0 \<le> i" "i < m" and t: "?I i t"
    let ?z = "srcs ! i"
    let ?vs = "filter (\<lambda>v. mb ! v) (fst ?z)"
    have j: "i < length srcs" using i m by simp
    have Z: "?z \<in> set srcs" using j by simp
    have V: "i < length ?cs" "?cs ! i = Some (cp_child_of ?z)"
      "i < length (?A i)" "i < length (?R i)" "?R i ! i = None"
      using i j ids rows by (simp_all add: nth_append)
    have ix: "i < length ?ids" "i < length ?rows" using ids rows i by simp_all
    have a: "?ids ! i = i" using i by simp
    have b: "?rows ! i = Some (length ?vs,?vs)" using j i m by (simp add: ttgi_eq)
    have A: "(?A i)[i:=i] = ?A (Suc i)" using wtgi_update_prefix[OF ix(1), of 0] unfolding ids a .
    have R: "(?R i)[i:=Some (length ?vs,?vs)] = ?R (Suc i)"
      using wtgi_update_prefix[OF ix(2), of None] unfolding rows b .
    show "wtgi_at TYPE('l) mb i t \<le> SPECT (emb (?I (Suc i)) (lift_acost ((?c i+7) *m Ktgi0)))"
      using wtgi_at_spec[OF V row(1,2)[OF Z]] unfolding t A R .
  qed
  have DA: "?A m = map fst ?tg" using ids by (simp add: ID)
  have DR: "?R m = ?rows" using rows by simp
  have W: "wfor TYPE('l) 0 m (wtgi_at TYPE('l) mb) (?cs,replicate m 0,replicate m None) \<le> SPECT
    (emb (\<lambda>r. r = (?cs, map fst ?tg, ?rows))
      (lift_acost ((sum_list (map (\<lambda>i. ?c i+8) [0..<m])+1) *m Ktgi0)))"
    using ALL unfolding DA DR .
  note B = narray_new_K[OF Ktgi0_parts(7), of m]
  note A = spec_weaken[OF array_new_spec B, of "snat_assn' TYPE('l)" 0]
  note R = spec_weaken[OF oarray_new_spec B]
  have cost: "sum_list (map (\<lambda>i. ?c i+8) [0..<m]) = 12 * sum_list (map (length \<circ> fst) srcs) + 8 * m"
  proof -
    have C: "sum_list (map (\<lambda>x. 12 * length (fst x) + 8) xs) =
       12 * sum_list (map (length \<circ> fst) xs) + 8 * length xs" for xs
      by (induction xs) (simp_all add: algebra_simps)
    show ?thesis using C[of srcs]
      unfolding m(1) sum_upt_nth[of "\<lambda>x. 12 * length (fst x) + 8" srcs] .
  qed
  have time: "ttime ?t = 2 * sum_list (map (length \<circ> fst) srcs) + 4 * m + 1"
    unfolding ttgi_eq tick_simps
    by (simp only: m(1) sum_upt_nth[of "length \<circ> fst" srcs, unfolded comp_apply] diff_zero comp_def)
  have bound: "(m+1) + ((m+1) + (12*S + 8 * m + 1)) \<le> (2*S + 4 * m + 1)*6" for m S :: nat by presburger
  show ?thesis unfolding wtgi_def Ktgi_def costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF R], hypsubst)
     apply (rule W)
    unfolding time cost by (rule bound)
qed

lemma wtgi_simr:
  assumes "m = length srcs" "m < max_snat LENGTH('l::len2)"
    "\<And>z. z \<in> set srcs \<Longrightarrow> length (fst z) < max_snat LENGTH('l)"
    "\<And>z. z \<in> set srcs \<Longrightarrow> \<forall>v\<in>set (fst z). v < length mb"
  shows "simr (\<lambda>x y. x = (cp_children_of srcs, map fst y, wtarget_rows y)) Ktgi
    (ttgi srcs mb 0) (wtgi TYPE('l) m (cp_children_of srcs) mb)"
  unfolding simr_def by (rule wtgi_spec[OF assms])

lemma wtgi_srcs_simr:
  assumes m: "m = length srcs" "m < max_snat LENGTH('l::len2)"
    and N: "length mb = N" "N < max_snat LENGTH('l)"
    and V: "\<forall>z\<in>set srcs. src_ok N z"
  shows "simr (\<lambda>x y. x = (cp_children_of srcs, map fst y, wtarget_rows y)) Ktgi
    (ttgi srcs mb 0) (wtgi TYPE('l) m (cp_children_of srcs) mb)"
proof (rule wtgi_simr[OF m])
  fix z assume "z \<in> set srcs"
  then have z: "src_ok N z" using V by blast
  show "length (fst z) < max_snat LENGTH('l)" by (rule le_less_trans[OF src_len[OF z] N(2)])
  show "\<forall>v\<in>set (fst z). v < length mb" using z N(1) by (auto simp: src_ok_def)
qed

lemma wtgi_target_valid:
  assumes D: "\<forall>z\<in>set srcs. distinct (fst z)"
  shows "\<forall>t\<in>set (tval (ttgi srcs mb 0)). fst t < length srcs \<and> distinct (snd t) \<and>
      set (snd t) \<subseteq> set (fst (srcs ! fst t))"
proof
  fix t assume "t \<in> set (tval (ttgi srcs mb 0))"
  then obtain i where i: "i < length srcs" "t = (i, filter (\<lambda>v. mb ! v) (fst (srcs ! i)))"
    by (auto simp: ttgi_eq)
  have "distinct (fst (srcs ! i))" using i(1) D by simp
  then show "fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    using i by simp
qed

lemmas wtgi_llvm = llvm_costed_refinement[OF wtgi_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wtgi_spec]

subsection \<open>Preparing an inner Band restriction\<close>

type_synonym wbinprep_out =
  "cp_children \<times> wbout_table \<times> bool list \<times> wtgi_row \<times> nat list \<times> wtarget_rows"

abbreviation "wbinprep_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a wbout_assn TY \<times>\<^sub>a array_assn bool1_assn
    \<times>\<^sub>a wtarget_row_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a wtarget_assn TY"

definition wbinprep :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> cp_children \<Rightarrow> wbout_table \<Rightarrow> bool list \<Rightarrow> (wbinprep_out, ecost) nrest" where
  "wbinprep TY Ps np m no cs os mb = doN {
     (os,mb) \<leftarrow> wbmark_none TY True no os mb;
     u \<leftarrow> wtgi_filter TY Ps mb np;
     (cs,ids,tg) \<leftarrow> wtgi TY m cs mb;
     (os,mb) \<leftarrow> wbmark_none TY False no os mb;
     RETURN (cs,os,mb,u,ids,tg) }"

sepref_register "wbinprep TYPE('l::len2)"

sepref_def wbinprep_impl is "uncurry6 (PR_CONST (wbinprep TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (wbout_assn TYPE('l))\<^sup>d
    *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wbinprep_assn TYPE('l)"
  unfolding PR_CONST_def wbinprep_def by sepref

definition Kbinprep :: "(char list, nat) acost" where
  "Kbinprep = Kbmark_total + (Ktgi_filter + Ktgi)"

lemma Kbinprep_parts:
  "Kbmark_total \<le> Kbinprep" "Ktgi_filter \<le> Kbinprep" "Ktgi \<le> Kbinprep"
  unfolding Kbinprep_def by kh_le+

lemma wfR2_Kbinprep: "wfR2 Kbinprep"
  unfolding Kbinprep_def by (simp add: wfR2_Kbmark_total wfR2_Ktgi_filter wfR2_Ktgi)

type_synonym binprep_out = "nat list \<times> (nat \<times> nat list) list \<times> bool list"

definition binprep_encode :: "(nat list \<times> int list) list \<Rightarrow> (nat option \<times> nat list) list
    \<Rightarrow> binprep_out \<Rightarrow> wbinprep_out" where
  "binprep_encode srcs outs r = (case r of (Us,tgi,mb2) \<Rightarrow>
     (cp_children_of srcs,wbout_rows outs,mb2,(length Us,Us),map fst tgi,wtarget_rows tgi))"

definition tinner_prepare :: "nat list \<Rightarrow> (nat list \<times> int list) list \<Rightarrow>
   (nat option \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> binprep_out tick" where
  "tinner_prepare Ps srcs outs mb = do {
     mb1 \<leftarrow> tmark_none True outs mb;
     Us \<leftarrow> tfilt (\<lambda>v. mb1 ! v) Ps;
     tg \<leftarrow> ttgi srcs mb1 0;
     mb2 \<leftarrow> tmark_none False outs mb1;
     tret (Us,tg,mb2) }"

lemma tinner_prepare_parts:
  "tval (tinner_prepare Ps srcs outs mb) =
    (filter (\<lambda>v. mark_none True outs mb ! v) Ps,
     tval (ttgi srcs (mark_none True outs mb) 0),
     mark_none False outs (mark_none True outs mb))"
  "ttime (tinner_prepare Ps srcs outs mb) =
    ttime (tmark_none True outs mb) +
    (ttime (tfilt (\<lambda>v. mark_none True outs mb ! v) Ps) +
    (ttime (ttgi srcs (mark_none True outs mb) 0) +
    (ttime (tmark_none False outs (mark_none True outs mb)) + 0)))"
proof -
  have M: "tval (tmark_none x outs a) = mark_none x outs a" for x a
    by (simp only: tmark_none_eq tick_simps)
  have F: "tval (tfilt P Ps) = filter P Ps" for P by (simp only: tfilt_eq tick_simps)
  show "tval (tinner_prepare Ps srcs outs mb) =
    (filter (\<lambda>v. mark_none True outs mb ! v) Ps,
     tval (ttgi srcs (mark_none True outs mb) 0),
     mark_none False outs (mark_none True outs mb))"
    "ttime (tinner_prepare Ps srcs outs mb) =
    ttime (tmark_none True outs mb) +
    (ttime (tfilt (\<lambda>v. mark_none True outs mb ! v) Ps) +
    (ttime (ttgi srcs (mark_none True outs mb) 0) +
    (ttime (tmark_none False outs (mark_none True outs mb)) + 0)))"
    unfolding tinner_prepare_def by (simp_all only: tick_simps M F)
qed

lemma tinner_prepare_bind:
  fixes F :: "nat list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> 'a tick"
  shows "do {
     (Us,tg,mb2) \<leftarrow> tinner_prepare Ps srcs outs mb;
     F Us tg mb2 } =
   do {
     mb1 \<leftarrow> tmark_none True outs mb;
     Us \<leftarrow> tfilt (\<lambda>v. mb1 ! v) Ps;
     tg \<leftarrow> ttgi srcs mb1 0;
     mb2 \<leftarrow> tmark_none False outs mb1;
     F Us tg mb2 }"
  unfolding tinner_prepare_def
  by (rule tick_eqI) (simp_all add: tmark_none_eq tfilt_eq ttgi_eq max.assoc max.left_commute max.commute)

lemma wbinprep_simr:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" "\<forall>v\<in>set Ps. v < length mb"
    and m: "m = length srcs" "m < max_snat LENGTH('l)"
    and src: "\<And>z. z \<in> set srcs \<Longrightarrow> length (fst z) < max_snat LENGTH('l)"
      "\<And>z. z \<in> set srcs \<Longrightarrow> \<forall>v\<in>set (fst z). v < length mb"
    and no: "no = length outs" "no < max_snat LENGTH('l)"
    and out: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> length (snd z) < max_snat LENGTH('l)"
      "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> \<forall>v\<in>set (snd z). v < length mb"
  shows "simr (\<lambda>x y. x = binprep_encode srcs outs y) Kbinprep
    (tinner_prepare Ps srcs outs mb)
    (wbinprep TYPE('l) Ps np m no (cp_children_of srcs) (wbout_rows outs) mb)"
proof -
  let ?cs = "cp_children_of srcs"
  let ?os = "wbout_rows outs"
  let ?mb1 = "mark_none True outs mb"
  let ?mb2 = "mark_none False outs ?mb1"
  let ?Us = "filter (\<lambda>v. ?mb1 ! v) Ps"
  let ?tg = "tval (ttgi srcs ?mb1 0)"
  note K = Kbinprep_parts
  have Mv: "tval (tmark_none True outs mb) = ?mb1" "tval (tmark_none False outs ?mb1) = ?mb2"
    by (simp_all only: tmark_none_eq tick_simps)
  have fv: "tval (tfilt (\<lambda>v. ?mb1 ! v) Ps) = ?Us" by (simp only: tfilt_eq tick_simps)
  have l: "length ?mb1 = length mb" by (rule wbmark_none_len)
  have M1: "wbmark_none TYPE('l) True no ?os mb \<le> SPECT (emb
      (\<lambda>r. r = (?os,?mb1)) (lift_acost (ttime (tmark_none True outs mb) *m Kbinprep)))"
    using spec_weaken[OF wbmark_none_simr[OF no out, unfolded simr_def] costmult_mono_right[OF K(1)], of True]
    unfolding Mv(1) .
  have F: "wtgi_filter TYPE('l) Ps ?mb1 np \<le> SPECT (emb
      (\<lambda>r. r = (length ?Us,?Us)) (lift_acost (ttime (tfilt (\<lambda>v. ?mb1 ! v) Ps) *m Kbinprep)))"
    using spec_weaken[OF wtgi_filter_tfilt_simr[OF np(1,2) np(3)[folded l], unfolded simr_def]
      costmult_mono_right[OF K(2)]] unfolding fv .
  have T: "wtgi TYPE('l) m ?cs ?mb1 \<le> SPECT (emb (\<lambda>r. r = (?cs,map fst ?tg,wtarget_rows ?tg))
      (lift_acost (ttime (ttgi srcs ?mb1 0) *m Kbinprep)))"
    by (rule spec_weaken[OF wtgi_spec[OF m src(1) src(2)[folded l]] costmult_mono_right[OF K(3)]])
  have M2: "wbmark_none TYPE('l) False no ?os ?mb1 \<le> SPECT (emb
      (\<lambda>r. r = (?os,?mb2)) (lift_acost (ttime (tmark_none False outs ?mb1) *m Kbinprep)))"
    using spec_weaken[OF wbmark_none_simr[OF no out(1) out(2)[folded l], unfolded simr_def]
      costmult_mono_right[OF K(1)], of False] unfolding Mv(2) .
  show ?thesis unfolding simr_def tinner_prepare_parts binprep_encode_def prod.case wbinprep_def
    apply (rule spec_bindK[OF M1], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF F], hypsubst)
    apply (rule spec_bindK[OF T], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF M2], hypsubst)
    apply (simp only: prod.case)
    by (rule spec_retK[where n=0]) (rule refl)
qed

lemmas wbinprep_llvm =
  llvm_costed_refinement[OF wbinprep_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbinprep_simr[unfolded simr_def]]

lemma tinner_prepare_union:
  assumes P: "set Ps \<subseteq> {..<N}"
    and S: "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}"
    and O: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "tval (tinner_prepare Ps srcs outs (replicate N False)) =
    (filter (\<lambda>v. v \<in> none_union outs) Ps,
     map (\<lambda>j. (j, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! j)))) [0..<length srcs],
     replicate N False)"
proof -
  let ?mb1 = "mark_none True outs (replicate N False)"
  have zero: "\<forall>v<N. \<not> replicate N False ! v" by simp
  note mark = mark_none_true[OF length_replicate zero O]
  have Ps: "filter (\<lambda>v. ?mb1 ! v) Ps = filter (\<lambda>v. v \<in> none_union outs) Ps"
    by (rule filter_cong[OF refl]) (use mark(2) P in auto)
  have form: "tval (ttgi srcs ?mb1 0) =
     map (\<lambda>j. (j, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! j)))) [0..<length srcs]"
    unfolding ttgi_eq tick_simps
  proof (rule map_cong[OF refl])
    fix i assume I: "i \<in> set [0..<length srcs]"
    have j: "i < length srcs" using I by simp
    have V: "set (fst (srcs ! i)) \<subseteq> {..<N}" using S nth_mem[OF j] by blast
    have F: "filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i)) =
      filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! i))"
      by (rule filter_cong[OF refl]) (use V mark(2) in auto)
    show "(i, filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i))) =
       (i, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! i)))" unfolding F ..
  qed
  show ?thesis unfolding tinner_prepare_parts Ps form wbmark_none_restore[OF O] ..
qed

lemma wbinprep_blank_spec:
  assumes size: "np = length Ps" "m = length srcs" "no = length outs"
    and fit: "N < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)" "no < max_snat LENGTH('l)"
    and ps: "distinct Ps" "set Ps \<subseteq> {..<N}"
    and src: "\<forall>z\<in>set srcs. src_ok N z"
    and out: "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> {..<N}"
  shows "wbinprep TYPE('l) Ps np m no (cp_children_of srcs) (wbout_rows outs) (replicate N False)
    \<le> SPECT (emb (\<lambda>r. r = binprep_encode srcs outs
      (filter (\<lambda>v. v \<in> none_union outs) Ps,
       map (\<lambda>j. (j, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! j)))) [0..<length srcs],
       replicate N False))
      (lift_acost (ttime (tinner_prepare Ps srcs outs (replicate N False)) *m Kbinprep)))"
proof -
  have np: "np < max_snat LENGTH('l)" unfolding size(1)
    by (rule le_less_trans[OF len_le_N[OF ps] fit(1)])
  have pv: "\<forall>v\<in>set Ps. v < length (replicate N False)" using ps by auto
  have src_v: "set (fst z) \<subseteq> {..<N}" if "z \<in> set srcs" for z
    using src that by (auto simp: src_ok_def)
  have src_n: "length (fst z) < max_snat LENGTH('l)" if "z \<in> set srcs" for z
  proof -
    have Z: "src_ok N z" using src that by blast
    show ?thesis by (rule le_less_trans[OF src_len[OF Z] fit(1)])
  qed
  have sv: "\<forall>v\<in>set (fst z). v < length (replicate N False)" if "z \<in> set srcs" for z
    using src_v[OF that] by auto
  have out_n: "length (snd z) < max_snat LENGTH('l)" if "z \<in> set outs" "fst z = None" for z
  proof -
    have Z: "distinct (snd z)" "set (snd z) \<subseteq> {..<N}" using out that by auto
    show ?thesis by (rule le_less_trans[OF len_le_N[OF Z] fit(1)])
  qed
  have ov: "\<forall>v\<in>set (snd z). v < length (replicate N False)" if "z \<in> set outs" "fst z = None" for z
    using out that by auto
  have src': "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}" using src_v by blast
  have out': "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}" using out by blast
  note S = wbinprep_simr[OF size(1) np pv size(2) fit(2) src_n sv size(3) fit(3) out_n ov]
  show ?thesis using S unfolding simr_def tinner_prepare_union[OF ps(2) src' out'] .
qed

lemma tinner_prepare_target_valid:
  fixes Ps :: "nat list" and outs :: "(nat option \<times> nat list) list" and mb :: "bool list"
  assumes src: "\<forall>z\<in>set srcs. src_ok N z"
  defines "tg \<equiv> fst (snd (tval (tinner_prepare Ps srcs outs mb)))"
  shows "length tg = length srcs"
    "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and>
        set (snd t) \<subseteq> set (fst (srcs ! fst t))"
proof -
  have E: "tg = tval (ttgi srcs (mark_none True outs mb) 0)"
    by (simp only: tg_def tinner_prepare_parts fst_conv snd_conv)
  show "length tg = length srcs" unfolding E ttgi_eq tick_simps by simp
  have D: "\<forall>z\<in>set srcs. distinct (fst z)" using src by (simp add: src_ok_def)
  show "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and>
        set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    unfolding E by (rule wtgi_target_valid[OF D])
qed

end
