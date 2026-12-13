section \<open>Assembling a residual merge from local lists\<close>
theory Deep_Number_W
  imports "Mikan_Walk.Walk_Bill"
begin

hide_const (open) Correctness.cost

text \<open>Between two consecutive exact leaves there is one band. Keep
  each such band, even if it is empty. A leaf position consumes one
  padded child and is replaced by that child's own list of pieces.
  Number the leaves only once, after all replacements.\<close>

definition wnumber_body :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<times> wouter_array \<Rightarrow>
    (nat \<times> wouter_array,ecost) nrest" where
  "wnumber_body TY i x = (case x of (last_tag,a) \<Rightarrow> doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*i < max_snat LENGTH('l) \<and> i+1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''mul'' (*) 2 i;
     k \<leftarrow> SPECc2 ''add'' (+) i 1;
     ((old,vs),a) \<leftarrow> mop_oarray_extract a j;
     a \<leftarrow> mop_oarray_upd a j (k,vs);
     RETURN (k,a) })"

definition wnumber :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wouter_array \<Rightarrow> (nat \<times> wouter_array,ecost) nrest" where
  "wnumber TY n a = wfor TY 0 n (wnumber_body TY) (0,a)"

sepref_register "wnumber_body TYPE('l::len2)" "wnumber TYPE('l::len2)"

sepref_def wnumber_body_impl is "uncurry (PR_CONST (wnumber_body TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a wouter_array_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a wouter_array_assn TYPE('l)"
  unfolding PR_CONST_def wnumber_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wnumber_impl is "uncurry (PR_CONST (wnumber TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wouter_array_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a wouter_array_assn TYPE('l)"
  unfolding PR_CONST_def wnumber_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition number_body_cost :: "(char list,nat) acost" where
  "number_body_cost = cost ''mul'' 1 + (cost ''add'' 1 + (mop_array_nth_cost + (mop_array_upd_cost + 0)))"

definition Knumber :: "(char list,nat) acost" where
  "Knumber = number_body_cost + for_it_cost + for_exit_cost"

lemma wfR2_Knumber: "wfR2 Knumber"
  by (simp add: Knumber_def number_body_cost_def for_it_cost_def for_exit_cost_def)

lemma wnumber_body_spec:
  assumes i: "2*i < length xs" and fit: "2 < max_snat LENGTH('l::len2)" "length xs < max_snat LENGTH('l)"
  shows "wnumber_body TYPE('l) i (i,map Some (core_prefix 0 i xs))
    \<le> SPECT (emb (\<lambda>a. a = (Suc i,map Some (core_prefix 0 (Suc i) xs))) (lift_acost number_body_cost))"
proof -
  let ?v = "core_prefix 0 i xs"
  let ?a = "map Some ?v"
  let ?j = "2*i"
  have j: "?j < length ?v" "?j < length ?a" using i by simp_all
  obtain old vs where v: "?v ! ?j = (old,vs)" by (cases "?v ! ?j")
  have vs: "vs = xs ! ?j" using nth_map[OF j(1), of snd] by (simp add: core_values v)
  have a: "?a ! ?j = Some (old,vs)" using nth_map[OF j(1), of Some] by (simp only: v)
  have full: "?a ! ?j \<noteq> None" using a by simp
  have empty: "?j < length (?a[?j := None])" "?a[?j := None] ! ?j = None" using j by simp_all
  note get = extract_spec[OF j(2) full, unfolded a option.sel]
  note put = upd_K[OF empty acost_le_refl, of "(i+1,vs)", unfolded costmult_one list_update_overwrite]
  have ok: "2 < max_snat LENGTH('l) \<and> 2*i < max_snat LENGTH('l) \<and> i+1 < max_snat LENGTH('l)"
    using i fit by arith
  show ?thesis unfolding wnumber_body_def prod.case number_body_cost_def
    apply (rule spec_assertK[OF ok])
    apply (rule spec_bind[OF Array_Costs.specc2_spec], hypsubst)
    apply (rule spec_bind[OF Array_Costs.specc2_spec], hypsubst)
    apply (rule spec_bind[OF get], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bind[OF put], hypsubst)
    apply (rule spec_postK[OF ret_spec])
    by (simp add: core_next[OF i] map_update vs)
qed

lemma wnumber_prefix:
  assumes len: "2*n \<le> Suc (length xs)" and fit: "2 < max_snat LENGTH('l::len2)" "length xs < max_snat LENGTH('l)"
  shows "wnumber TYPE('l) n (map Some (map (Pair 0) xs))
    \<le> SPECT (emb (\<lambda>a. a = (n,map Some (core_prefix 0 n xs))) (lift_acost ((n+1) *m Knumber)))"
proof -
  let ?I = "\<lambda>i a. a = (i,map Some (core_prefix 0 i xs))"
  have n: "n < max_snat LENGTH('l)" using fit len by arith
  have loop: "wnumber TYPE('l) n (map Some (map (Pair 0) xs))
    \<le> SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m Knumber)))"
    unfolding wnumber_def
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. number_body_cost"])
    show "?I 0 (0,map Some (map (Pair 0) xs))" by simp
    show "wfR2 number_body_cost" by (simp add: number_body_cost_def)
    show "number_body_cost + for_it_cost \<le> 1 *m Knumber" unfolding Knumber_def costmult_one
      by (rule acost_le_add_nat)
    show "for_exit_cost \<le> Knumber" unfolding Knumber_def by (rule acost_le_add_left)
  next
    fix i a assume "0 \<le> i" and i: "i < n" and a: "?I i a"
    have ix: "2*i < length xs" using i len by arith
    show "wnumber_body TYPE('l) i a \<le> SPECT (emb (?I (Suc i)) (lift_acost number_body_cost))"
      unfolding a by (rule wnumber_body_spec[OF ix fit])
  qed
  have sum: "sum_list (map (\<lambda>_. 1::nat) ys) = length ys" for ys :: "nat list" by (induction ys) simp_all
  show ?thesis using loop by (simp only: sum length_upt diff_zero)
qed

definition outer_decode where
  "outer_decode z = (tagab (fst (the z)),set (snd (the z)))"

lemma wnumber_result:
  fixes xs :: "nat list list"
  assumes len: "length xs \<le> 2*n"
  shows "map outer_decode (map Some (core_prefix 0 n xs)) = number_cores 0 (map set xs)"
proof -
  have eq: "map (map_prod id set) (number_cores j ys) = number_cores j (map set ys)"
    for j and ys :: "nat list list" by (induction j ys rule: number_cores.induct) simp_all
  have out: "outer_decode \<circ> Some = (map_prod id set \<circ> decode_core :: nat \<times> nat list \<Rightarrow> _)"
    by (auto simp: fun_eq_iff outer_decode_def decode_core_def tagab_def)
  show ?thesis by (simp only: map_map out, simp only: map_map[symmetric] core_decode[OF len] eq)
qed


end
