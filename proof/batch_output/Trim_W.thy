section \<open>Retaining the occupied prefix of each table\<close>
theory Trim_W
  imports "Mikan_Batch_Walk.Walk_Bill" "Mikan_Deep_LLVM.Deep_Number_W"
begin

text \<open>The traversal allocates enough space for every possible result.
  The merge executor instead expects tables with all slots occupied.
  Moving the row headers leaves the vertex arrays in place.\<close>

definition wmove_slot :: "nat \<Rightarrow> 'a option list \<times> 'a option list
    \<Rightarrow> ('a option list \<times> 'a option list,ecost) nrest" where
  "wmove_slot i x = (case x of (a,b) \<Rightarrow> doN {
      (y,a) \<leftarrow> mop_oarray_extract a i;
      b \<leftarrow> mop_oarray_upd b i y;
      RETURN (a,b) })"

definition wtrim_table :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> 'a option list \<Rightarrow> ('a option list,ecost) nrest" where
  "wtrim_table TY m a = doN {
     b \<leftarrow> mop_oarray_new m;
     (a,b) \<leftarrow> wfor TY 0 m wmove_slot (a,b);
     mop_oarray_free a;
     RETURN b }"

definition wtrim :: "'l::len2 itself \<Rightarrow> wfrontier \<Rightarrow> (wfrontier,ecost) nrest" where
  "wtrim TY x = (case x of (nk,no,ks,os) \<Rightarrow> doN {
     ks \<leftarrow> wtrim_table TY nk ks;
     os \<leftarrow> wtrim_table TY no os;
     RETURN (nk,no,ks,os) })"

sepref_register "wtrim TYPE('l::len2)"
sepref_def wtrim_impl is "PR_CONST (wtrim TYPE('l::len2))"
  :: "(wfrontier_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wfrontier_assn TYPE('l)"
  unfolding PR_CONST_def wtrim_def wtrim_table_def wmove_slot_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Ktrim :: "(char list,nat) acost" where
  "Ktrim = Kwalk + cost'_narray_new 1"

lemma trim_parts: "Kwalk \<le> Ktrim" "cost'_narray_new 1 \<le> Ktrim" "Kemit \<le> Ktrim"
  unfolding Ktrim_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans walk_parts(2))+

lemma wfR2_Ktrim: "wfR2 Ktrim" by (simp add: Ktrim_def wfR2_Kwalk)

definition trim_prefix :: "nat \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> 'a option list \<times> 'a option list" where
  "trim_prefix n xs i = (unread i xs @ replicate (n - length xs) None, written (length xs) (take i xs))"

lemma read_padded:
  assumes i: "i < length xs"
  shows "mop_oarray_extract (unread i xs @ tail) i \<le> SPECT
    (emb (\<lambda>r. r = (xs!i,unread (Suc i) xs @ tail)) (lift_acost (1 *m Ktrim)))"
proof -
  have j: "i < length (map Some xs)" using i by simp
  have at: "i < length (unread i xs)" "unread i xs ! i \<noteq> None" "the (unread i xs ! i) = xs!i"
    using rnone_step[OF j] j i unfolding unread_def by simp_all
  have fields: "i < length (unread i xs @ tail)" "(unread i xs @ tail) ! i \<noteq> None"
      "the ((unread i xs @ tail) ! i) = xs!i" using at by (simp_all add: nth_append)
  have eq: "(unread i xs @ tail)[i:=None] = unread (Suc i) xs @ tail"
    by (simp only: list_update_append at(1) if_True, unfold unread_def, simp only: rnone_step(3)[OF j])
  have read: "mop_array_nth_cost \<le> Ktrim" by (rule acost_le_trans_nat[OF walk_parts(4) trim_parts(1)])
  show ?thesis by (rule extract_K[OF fields(1,2) read, unfolded fields(3) eq])
qed

lemma move_slot:
  assumes i: "i < length xs"
  shows "wmove_slot i (trim_prefix n xs i) \<le>
    SPECT (emb (\<lambda>r. r = trim_prefix n xs (Suc i)) (lift_acost (2 *m Ktrim)))"
proof -
  have len: "length (take i xs) = i" using i by simp
  have m: "length (take i xs) < length xs" using i len by simp
  note put = spec_weaken[OF write_one[OF m, of "xs!i", unfolded len] costmult_mono_right[OF trim_parts(3)]]
  show ?thesis unfolding wmove_slot_def trim_prefix_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF read_padded[OF i]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF put], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: take_Suc_conv_app_nth[OF i])
    by simp
qed


lemma trim_table:
  assumes fit: "length xs < max_snat LENGTH('l::len2)"
  shows "wtrim_table TYPE('l) (length xs) (written n xs) \<le>
    SPECT (emb (\<lambda>r. r = map Some xs) (lift_acost ((4 * length xs + 2) *m Ktrim)))"
proof -
  let ?m = "length xs"
  let ?I = "\<lambda>i r. r = trim_prefix n xs i"
  have loop: "wfor TYPE('l) 0 ?m wmove_slot (written n xs,replicate ?m None) \<le>
    SPECT (emb (?I ?m) (lift_acost ((sum_list (map (\<lambda>_. 2+1) [0..<?m]) + 1) *m Ktrim)))"
  proof (rule wfor_nrule[OF zero_le fit, where I="?I" and C="\<lambda>_. 2 *m Ktrim"])
    show "?I 0 (written n xs,replicate ?m None)" by (simp add: trim_prefix_def unread_def written_def)
    show "wfR2 (2 *m Ktrim)" by (rule wfR2_costmult[OF wfR2_Ktrim])
    show "2 *m Ktrim + for_it_cost \<le> (2+1) *m Ktrim"
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl], subst costmult_one)
         (rule acost_le_trans_nat[OF walk_parts(13) trim_parts(1)])
    show "for_exit_cost \<le> Ktrim" by (rule acost_le_trans_nat[OF walk_parts(14) trim_parts(1)])
  next
    fix i s assume "0 \<le> i" and i: "i < ?m" and s: "?I i s"
    show "wmove_slot i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (2 *m Ktrim)))"
      unfolding s by (rule move_slot[OF i])
  qed
  have alloc: "mop_oarray_new ?m \<le> SPECT (emb (\<lambda>r. r = replicate ?m None) (lift_acost ((?m+1) *m Ktrim)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF trim_parts(2)]])
  have sum: "sum_list (map (\<lambda>_. 2+1::nat) ys) = 3 * length ys" for ys :: "nat list"
    by (induction ys) (simp_all add: algebra_simps)
  have free: "set (unread ?m xs @ replicate (n - ?m) None) \<subseteq> {None}"
    by (simp add: unread_def set_replicate_conv_if)
  show ?thesis unfolding wtrim_table_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF loop], hypsubst)
     apply (simp only: trim_prefix_def prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0])
     apply (simp add: written_def)
    by (simp only: sum length_upt diff_zero; arith)
qed

definition full_frontier where
  "full_frontier ks os = (length ks,length os,map Some (ordered_kids ks),map Some (ordered_outer os))"

lemma trim:
  assumes k: "length ks < max_snat LENGTH('l::len2)" and o': "length os < max_snat LENGTH('l)"
  shows "wtrim TYPE('l) (output_rows n ks os) \<le>
    SPECT (emb (\<lambda>r. r = full_frontier ks os) (lift_acost ((4 * length ks + 4 * length os + 4) *m Ktrim)))"
proof -
  have a: "length (ordered_kids ks) < max_snat LENGTH('l)" using k by simp
  have b: "length (ordered_outer os) < max_snat LENGTH('l)" using o' by simp
  show ?thesis unfolding wtrim_def output_rows_def prod.case full_frontier_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF trim_table[OF a, unfolded length_map]], hypsubst)
     apply (rule spec_bindK[OF trim_table[OF b, unfolded length_map]], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (rule refl)
    by arith
qed

lemmas wtrim_llvm = llvm_costed_refinement[OF wtrim_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] trim]

end
