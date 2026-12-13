section \<open>Assembling a residual merge from local lists\<close>
theory Deep_Number_W
  imports "Mikan_Walk.Walk_Bill"
begin

text \<open>Between two consecutive exact leaves there is one band. Keep
  each such band, even if it is empty. A leaf position consumes one
  padded child and is replaced by that child's own list of pieces.
  Number the leaves only once, after all replacements.\<close>

fun number_cores :: "nat \<Rightarrow> 'a list \<Rightarrow> (nat option \<times> 'a) list" where
  "number_cores i [] = []"
| "number_cores i [A] = [(Some i,A)]"
| "number_cores i (A#B#xs) = (Some i,A)#(None,B)#number_cores (Suc i) xs"

lemma number_cores_pieces:
  fixes tr :: "'v cuts"
  shows "number_cores i (pieces w tr @ rest) =
    map (map_prod (map_option ((+) i)) id) (tagged_pieces w tr) @
    (case rest of [] \<Rightarrow> [] | B#xs \<Rightarrow> (None,B)#number_cores (i + length (leaves tr)) xs)"
proof (induction tr arbitrary: i rest)
  case (Leaf A)
  then show ?case by (cases rest) simp_all
next
  case (Cut h r lo hi)
  have opt: "map_option ((+) i) (map_option ((+) j) a) = map_option ((+) (i+j)) a"
    for i j :: nat and a by (cases a) (simp_all add: add.assoc)
  have shift: "map_prod (map_option ((+) i)) id \<circ> map_prod (map_option ((+) j)) id =
     (map_prod (map_option ((+) (i+j))) id :: nat option \<times> 'v set \<Rightarrow> _)" for i j :: nat
    by (auto simp: fun_eq_iff map_prod_def opt)
  show ?case by (cases rest;
      simp only: pieces.simps tagged_pieces.simps leaves.simps append_assoc append_Cons
        Cut.IH list.case map_append list.map map_map shift length_append add.assoc;
      simp add: id_def add.assoc[symmetric])
qed

lemma number_cores_exact: "number_cores 0 (pieces w tr) = tagged_pieces w tr"
proof -
  have opt: "map_option ((+) (0::nat)) a = a" for a by (cases a) simp_all
  have id0: "map_prod (map_option ((+) 0)) id = (id :: nat option \<times> 'v \<Rightarrow> _)"
    by (auto simp: fun_eq_iff map_prod_def opt)
  show ?thesis using number_cores_pieces[of 0 w tr "[]"] by (simp add: id0)
qed

fun core_prefix :: "nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> (nat \<times> 'a) list" where
  "core_prefix j 0 xs = map (Pair 0) xs"
| "core_prefix j (Suc n) [] = []"
| "core_prefix j (Suc n) [A] = [(Suc j,A)]"
| "core_prefix j (Suc n) (A#B#xs) = (Suc j,A)#(0,B)#core_prefix (Suc j) n xs"

lemma core_values: "map snd (core_prefix j i xs) = xs"
  by (induction j i xs rule: core_prefix.induct) (simp_all add: comp_def)

lemma core_length [simp]: "length (core_prefix j i xs) = length xs"
  using arg_cong[OF core_values[of j i xs], of length] by simp

lemma core_next:
  assumes "2*i < length xs"
  shows "core_prefix j (Suc i) xs = (core_prefix j i xs)[2*i := (Suc (j+i),xs ! (2*i))]"
  using assms
proof (induction i arbitrary: j xs)
  case 0
  obtain A ys where xs: "xs = A#ys" using 0 by (cases xs) auto
  show ?case by (cases ys) (simp_all add: xs)
next
  case (Suc i)
  obtain A zs where "xs = A#zs" using Suc.prems by (cases xs) auto
  then obtain B ys where xs: "xs = A#B#ys" using Suc.prems by (cases zs) auto
  have "2*i < length ys" using Suc.prems by (simp add: xs)
  then show ?case using Suc.IH by (simp add: xs)
qed

definition decode_core where
  "decode_core z = (if fst z = (0::nat) then None else Some (fst z - 1),snd z)"

lemma core_decode:
  "length xs \<le> 2*n \<Longrightarrow> map decode_core (core_prefix j n xs) = number_cores j xs"
  by (induction j n xs rule: core_prefix.induct) (simp_all add: decode_core_def)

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
