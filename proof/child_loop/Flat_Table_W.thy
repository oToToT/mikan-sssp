section \<open>Flattening the recursive domains and tagged merge rows\<close>
theory Flat_Table_W
  imports Child_Step_W
begin

hide_const (open) Correctness.cost

type_synonym ('a,'b) wflat_table_state = "nat \<times> 'a option list \<times> 'b option list"

definition wflat_table_step :: "('a \<Rightarrow> ('b, ecost) nrest) \<Rightarrow> nat \<Rightarrow> ('a,'b) wflat_table_state
    \<Rightarrow> (('a,'b) wflat_table_state, ecost) nrest" where
  "wflat_table_step F i s = (case s of (dummy,xs,ys) \<Rightarrow> doN {
    (row,xs) \<leftarrow> mop_oarray_extract xs i;
    flat \<leftarrow> F row;
    ys \<leftarrow> mop_oarray_upd ys i flat;
    RETURN (dummy,xs,ys) })"

definition wflat_table :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> ('b, ecost) nrest) \<Rightarrow> nat \<Rightarrow> 'a option list
    \<Rightarrow> (nat \<times> 'b option list, ecost) nrest" where
  "wflat_table TY F n xs = doN {
    ys \<leftarrow> mop_oarray_new n;
    (_,xs,ys) \<leftarrow> wfor TY 0 n (wflat_table_step F) (0,xs,ys);
    mop_oarray_free xs;
    RETURN (n,ys) }"

type_synonym wflat_kid = "nat \<times> nat list \<times> nat"
type_synonym wflat_kid_table = "wflat_kid option list"

abbreviation "wflat_kid_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn (snat_assn' TY) \<times>\<^sub>a snat_assn' TY"

definition wflat_kid_of :: "(nat list \<times> nat) \<Rightarrow> wflat_kid" where
  "wflat_kid_of row = (length (fst row), fst row, snd row)"

definition wflat_children_row :: "'l::len2 itself \<Rightarrow> (nat list \<times> nat) \<Rightarrow> (wflat_kid,ecost) nrest" where
  "wflat_children_row TY row = (case row of (vs,e) \<Rightarrow> doN {
    (n,flat) \<leftarrow> wvs_flat_take TY vs;
    RETURN (n,flat,e) })"

definition wflat_outer_row :: "'l::len2 itself \<Rightarrow> (nat \<times> nat list) \<Rightarrow> (wbout_entry,ecost) nrest" where
  "wflat_outer_row TY row = (case row of (tag,vs) \<Rightarrow> doN {
    (n,flat) \<leftarrow> wvs_flat_take TY vs;
    RETURN (tag,n,flat) })"

definition wflat_children :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list \<times> nat) option list
    \<Rightarrow> (nat \<times> wflat_kid_table,ecost) nrest" where
  "wflat_children TY n xs = wflat_table TY (wflat_children_row TY) n xs"

definition wflat_outer :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) option list
    \<Rightarrow> (nat \<times> wbout_table,ecost) nrest" where
  "wflat_outer TY n xs = wflat_table TY (wflat_outer_row TY) n xs"

sepref_register "wflat_children_row TYPE('l::len2)" "wflat_outer_row TYPE('l::len2)"
  "wflat_children TYPE('l::len2)" "wflat_outer TYPE('l::len2)"

sepref_def wflat_children_row_impl is "PR_CONST (wflat_children_row TYPE('l::len2))"
  :: "(vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wflat_kid_assn TYPE('l)"
  unfolding PR_CONST_def wflat_children_row_def by sepref

sepref_def wflat_outer_row_impl is "PR_CONST (wflat_outer_row TYPE('l::len2))"
  :: "(snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbout_entry_assn TYPE('l)"
  unfolding PR_CONST_def wflat_outer_row_def by sepref

sepref_def wflat_children_impl is "uncurry (PR_CONST (wflat_children TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wflat_kid_assn TYPE('l))"
  unfolding PR_CONST_def wflat_children_def wflat_table_def wflat_table_step_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wflat_outer_impl is "uncurry (PR_CONST (wflat_outer TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a wbout_assn TYPE('l)"
  unfolding PR_CONST_def wflat_outer_def wflat_table_def wflat_table_step_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kflat_table :: "(char list, nat) acost" where
  "Kflat_table = Kflat_row + (mop_array_nth_cost + (mop_array_upd_cost + (for_it_cost +
    (for_exit_cost + cost'_narray_new 1))))"

lemma Kflat_table_parts:
  "Kflat_row \<le> Kflat_table" "mop_array_nth_cost \<le> Kflat_table" "mop_array_upd_cost \<le> Kflat_table"
  "for_it_cost \<le> Kflat_table" "for_exit_cost \<le> Kflat_table" "cost'_narray_new 1 \<le> Kflat_table"
  unfolding Kflat_table_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kflat_table: "wfR2 Kflat_table"
  unfolding Kflat_table_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Kflat_row)

lemma wflat_table_step_spec:
  assumes i: "i < length xs" "xs ! i \<noteq> None" "i < length ys" "ys ! i = None"
    and F: "F (the (xs ! i)) \<le> SPECT (emb (\<lambda>r. r = g) (lift_acost ((d + 1) *m Kflat_row)))"
  shows "wflat_table_step F i (a,xs,ys) \<le> SPECT
    (emb (\<lambda>r. r = (a,xs[i := None],ys[i := Some g])) (lift_acost ((d + 3) *m Kflat_table)))"
proof -
  note K = Kflat_table_parts
  note G = spec_weaken[OF F costmult_mono_right[OF K(1)]]
  show ?thesis unfolding wflat_table_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF extract_K[OF i(1,2) K(2)]], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF G], hypsubst)
     apply (rule spec_bindK[OF upd_K[OF i(3,4) K(3)]], hypsubst)
     apply (rule spec_retK[where n=0])
    by simp_all
qed

definition Kflat_all :: "(char list, nat) acost" where "Kflat_all = 5 *m Kflat_table"

lemma wfR2_Kflat_all: "wfR2 Kflat_all"
  unfolding Kflat_all_def by (rule wfR2_costmult[OF wfR2_Kflat_table])

lemma wflat_table_spec:
  fixes rows :: "'a list" and F :: "'a \<Rightarrow> ('b,ecost) nrest"
  assumes n: "length rows < max_snat LENGTH('l::len2)"
    and F: "\<And>x. x \<in> set rows \<Longrightarrow> F x \<le> SPECT (emb (\<lambda>r. r = g x) (lift_acost ((sz x + 1) *m Kflat_row)))"
  shows "wflat_table TYPE('l) F (length rows) (map Some rows) \<le> SPECT (emb
      (\<lambda>r. r = (length rows,map (Some \<circ> g) rows))
      (lift_acost ((sum_list (map sz rows) + length rows + 1) *m Kflat_all)))"
proof -
  let ?n = "length rows"
  let ?K = Kflat_table
  let ?xs = "map Some rows"
  let ?X = "\<lambda>i. replicate i None @ drop i ?xs"
  let ?Y = "\<lambda>i. map (Some \<circ> g) (take i rows) @ replicate (?n - i) None"
  let ?I = "\<lambda>i s. s = (0::nat,?X i,?Y i)"
  let ?fee = "\<lambda>i. sz (rows ! i) + 4"
  note K = Kflat_table_parts
  have W: "wfor TYPE('l) 0 ?n (wflat_table_step F) (0,?xs,replicate ?n None) \<le>
     SPECT (emb (?I ?n) (lift_acost ((sum_list (map ?fee [0..<?n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. (sz (rows ! i) + 3) *m ?K"])
    show "?I 0 (0,?xs,replicate ?n None)" by simp
    show "wfR2 ((sz (rows ! i) + 3) *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kflat_table])
    show "for_exit_cost \<le> ?K" by (rule K(5))
    show "(sz (rows ! i) + 3) *m ?K + for_it_cost \<le> ?fee i *m ?K"
      if "0 \<le> i" "i < ?n" for i
    proof -
      have "(sz (rows ! i) + 3) *m ?K + for_it_cost \<le> (sz (rows ! i) + 3) *m ?K + 1 *m ?K"
        by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one K(4))
      moreover have "(sz (rows ! i) + 3) + 1 = ?fee i" by presburger
      ultimately show ?thesis by (simp only: costmult_add_left[symmetric])
    qed
  next
    fix i s assume i: "0 \<le> i" "i < ?n" and S: "?I i s"
    have j: "i < length ?xs" using i(2) by simp
    note X = rnone_step[OF j]
    have I: "i < length (?X i)" "?X i ! i \<noteq> None"
      using X i(2) by simp_all
    have Y: "i < length (?Y i)" "?Y i ! i = None"
      using i(2) by (simp_all add: nth_append)
    have A: "(?Y i)[i := Some (g (rows ! i))] = ?Y (Suc i)"
    proof -
      have E: "replicate (?n - i) None = None # replicate (?n - Suc i) None"
        using i(2) by (cases "?n - i") simp_all
      show ?thesis
        unfolding E take_Suc_conv_app_nth[OF i(2)]
        using i(2) by (simp add: list_update_append)
    qed
    have G: "F (the (?X i ! i)) \<le> SPECT
        (emb (\<lambda>r. r = g (rows ! i)) (lift_acost ((sz (rows ! i) + 1) *m Kflat_row)))"
      using F[OF nth_mem[OF i(2)]] X i(2) by simp
    note step = wflat_table_step_spec[where F=F and d="sz (rows ! i)" and g="g (rows ! i)" and a=0, OF I Y G]
    show "wflat_table_step F i s \<le> SPECT (emb (?I (Suc i)) (lift_acost ((sz (rows ! i) + 3) *m ?K)))"
      unfolding S by (rule spec_postK[OF step]) (simp only: X(3) A)
  qed
  have map_fee: "map ?fee [0..<?n] = map (\<lambda>x. sz x + 4) rows"
  proof -
    have "map ?fee [0..<?n] = map (\<lambda>x. sz x + 4) (map ((!) rows) [0..<?n])"
      by (simp only: map_map comp_def)
    also have "\<dots> = map (\<lambda>x. sz x + 4) rows" by (simp only: map_nth)
    finally show ?thesis .
  qed
  have sum_fee: "sum_list (map (\<lambda>x. sz x + 4) rows) = sum_list (map sz rows) + 4 * ?n"
    by (induction rows) (simp_all add: algebra_simps)
  note W' = W[unfolded map_fee sum_fee]
  have A: "mop_oarray_new ?n \<le> SPECT (emb (\<lambda>r. r = replicate ?n None) (lift_acost ((?n + 1) *m ?K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(6)]])
  have empty: "set (?X ?n) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have out: "?Y ?n = map (Some \<circ> g) rows" by simp
  have price: "m + 1 + (s + 4 * m + 1 + (0 + 0)) \<le> (s + m + 1) * 5" for m s :: nat by presburger
  show ?thesis unfolding wflat_table_def Kflat_all_def costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF W'], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF empty]])
     apply (rule spec_retK[where n=0])
     apply (simp only: out)
    by (rule price)
qed

lemma wflat_children_row_spec:
  assumes fit: "length (fst x) < max_snat LENGTH('l::len2)"
  shows "wflat_children_row TYPE('l) x \<le> SPECT (emb (\<lambda>r. r = wflat_kid_of x)
      (lift_acost ((length (fst x) + 1) *m Kflat_row)))"
proof -
  obtain vs e where x: "x = (vs,e)" by (cases x)
  have n: "length vs < max_snat LENGTH('l)" using fit unfolding x by simp
  show ?thesis unfolding x wflat_children_row_def wflat_kid_of_def prod.case fst_conv snd_conv
    apply (subst add.right_neutral[symmetric, of "(length vs + 1) *m Kflat_row"])
    apply (rule spec_bind[OF wvs_flat_take_spec[OF n]], hypsubst, simp only: prod.case)
    by (rule Bucket_W.ret_spec)
qed

lemma wflat_outer_row_spec:
  assumes fit: "length (snd x) < max_snat LENGTH('l::len2)"
  shows "wflat_outer_row TYPE('l) x \<le> SPECT (emb (\<lambda>r. r = (fst x,length (snd x),snd x))
      (lift_acost ((length (snd x) + 1) *m Kflat_row)))"
proof -
  obtain tag vs where x: "x = (tag,vs)" by (cases x)
  have n: "length vs < max_snat LENGTH('l)" using fit unfolding x by simp
  show ?thesis unfolding x wflat_outer_row_def prod.case fst_conv snd_conv
    apply (subst add.right_neutral[symmetric, of "(length vs + 1) *m Kflat_row"])
    apply (rule spec_bind[OF wvs_flat_take_spec[OF n]], hypsubst, simp only: prod.case)
    by (rule Bucket_W.ret_spec)
qed

lemma wflat_children_spec:
  assumes n: "length ks < max_snat LENGTH('l::len2)"
    and rows: "\<And>x. x \<in> set ks \<Longrightarrow> length (fst x) < max_snat LENGTH('l)"
  shows "wflat_children TYPE('l) (length ks) (map Some ks) \<le> SPECT (emb
      (\<lambda>r. r = (length ks,map (Some \<circ> wflat_kid_of) ks))
      (lift_acost ((sum_list (map (length \<circ> fst) ks) + length ks + 1) *m Kflat_all)))"
  unfolding wflat_children_def
  by (rule wflat_table_spec[OF n, where sz="length \<circ> fst"])
    (simp only: comp_apply, rule wflat_children_row_spec[OF rows], assumption)

lemma wflat_outer_spec:
  assumes n: "length os < max_snat LENGTH('l::len2)"
    and rows: "\<And>x. x \<in> set os \<Longrightarrow> length (snd x) < max_snat LENGTH('l)"
  shows "wflat_outer TYPE('l) (length os) (map (\<lambda>z. Some (wbout_tag (fst z),snd z)) os) \<le> SPECT (emb
      (\<lambda>r. r = (length os,wbout_rows os))
      (lift_acost ((sum_list (map (length \<circ> snd) os) + length os + 1) *m Kflat_all)))"
proof -
  let ?xs = "map (\<lambda>z. (wbout_tag (fst z),snd z)) os"
  have N: "length ?xs < max_snat LENGTH('l)" using n by simp
  have V: "length (snd x) < max_snat LENGTH('l)" if "x \<in> set ?xs" for x
    using that rows by auto
  have T: "wflat_table TYPE('l) (wflat_outer_row TYPE('l)) (length ?xs) (map Some ?xs) \<le> SPECT (emb
     (\<lambda>r. r = (length ?xs,map (Some \<circ> (\<lambda>x. (fst x,length (snd x),snd x))) ?xs))
     (lift_acost ((sum_list (map (\<lambda>x. length (snd x)) ?xs) + length ?xs + 1) *m Kflat_all)))"
    by (rule wflat_table_spec[OF N]) (rule wflat_outer_row_spec[OF V], assumption)
  show ?thesis unfolding wflat_outer_def using T by (simp add: map_map comp_def wbout_of_def)
qed

end
