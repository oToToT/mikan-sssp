section \<open>Writing the frontier in traversal order\<close>
theory Emit_W
  imports "Mikan_Batch_Splice.Expand_W"
begin

text \<open>One table holds the padded leaves and their parameters. The other
  holds the exact leaves alternating with separating bands. Each table
  has its own cursor. Writing a leaf advances both cursors, whereas a
  band advances only the outer cursor. A write transfers ownership of
  the vertex array without copying its entries.\<close>

type_synonym wfrontier = "nat \<times> nat \<times> wrows"
abbreviation "wfrontier_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wrows_assn TY"

definition wemit_band :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> wfrontier \<Rightarrow> (wfrontier,ecost) nrest" where
  "wemit_band TY xs x = (case x of (i,j,ks,os) \<Rightarrow> doN {
     os \<leftarrow> mop_oarray_upd os j (0,xs);
     j \<leftarrow> wsuc TY j;
     RETURN (i,j,ks,os) })"

definition wemit_leaf :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wfrontier
    \<Rightarrow> (wfrontier,ecost) nrest" where
  "wemit_leaf TY vs e xs x = (case x of (i,j,ks,os) \<Rightarrow> doN {
     ks \<leftarrow> mop_oarray_upd ks i (vs,e);
     i \<leftarrow> wsuc TY i;
     wemit_band TY xs (i,j,ks,os) })"

sepref_register "wemit_band TYPE('l::len2)" "wemit_leaf TYPE('l::len2)"

sepref_def wemit_band_impl is "uncurry (PR_CONST (wemit_band TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>d *\<^sub>a (wfrontier_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wfrontier_assn TYPE('l)"
  unfolding PR_CONST_def wemit_band_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wemit_leaf_impl is "uncurry3 (PR_CONST (wemit_leaf TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d
    *\<^sub>a (wfrontier_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wfrontier_assn TYPE('l)"
  unfolding PR_CONST_def wemit_leaf_def by sepref_solver

definition Kemit :: "(char list,nat) acost" where
  "Kemit = mop_array_upd_cost + cost ''add'' 1"

lemma wfR2_Kemit: "wfR2 Kemit" by (simp add: Kemit_def)
lemma Kemit_parts: "mop_array_upd_cost \<le> Kemit" "cost ''add'' 1 \<le> Kemit"
  unfolding Kemit_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition written :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a option list" where
  "written n xs = map Some xs @ replicate (n - length xs) None"

lemma write_one:
  assumes xs: "length xs < n"
  shows "mop_oarray_upd (written n xs) (length xs) y \<le>
         SPECT (emb (\<lambda>a. a = written n (xs@[y])) (lift_acost (1 *m Kemit)))"
proof -
  have d: "n - length xs = Suc (n - Suc (length xs))" using xs by arith
  have ix: "length xs < length (written n xs)" "written n xs ! length xs = None"
    unfolding written_def d by (simp_all add: nth_append)
  have eq: "(written n xs)[length xs := Some y] = written n (xs@[y])"
    unfolding written_def d by (simp add: list_update_append)
  show ?thesis by (rule upd_K[OF ix Kemit_parts(1), of y, unfolded eq])
qed

definition output_rows :: "nat \<Rightarrow> (nat set \<times> nat) list \<Rightarrow> nat set list \<Rightarrow> wfrontier" where
  "output_rows n ks os = (length ks,length os,written n (ordered_kids ks),written n (ordered_outer os))"

lemma emit_band:
  assumes space: "length os < n" and fit: "n < max_snat LENGTH('l::len2)"
  shows "wemit_band TYPE('l) (sorted_list_of_set A) (output_rows n ks os) \<le>
    SPECT (emb (\<lambda>r. r = output_rows n ks (os@[A])) (lift_acost (2 *m Kemit)))"
proof -
  have len: "length (ordered_outer os) < n" using space by simp
  note put = write_one[OF len, unfolded length_map]
  have j: "length os + 1 < max_snat LENGTH('l)" using space fit by arith
  note advance = wsuc_simr[OF j Kemit_parts(2), unfolded simr_def tick_simps]
  show ?thesis unfolding wemit_band_def output_rows_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF put], hypsubst)
     apply (rule spec_bindK[OF advance], hypsubst)
     apply (rule spec_retK[where n=0])
     apply simp
    by simp
qed

lemma emit_leaf:
  assumes space: "length ks < n" "length os < n" and fit: "n < max_snat LENGTH('l::len2)"
  shows "wemit_leaf TYPE('l) (sorted_list_of_set P) e (sorted_list_of_set A) (output_rows n ks os) \<le>
    SPECT (emb (\<lambda>r. r = output_rows n (ks@[(P,e)]) (os@[A])) (lift_acost (4 *m Kemit)))"
proof -
  have len: "length (ordered_kids ks) < n" using space by simp
  note put = write_one[OF len, unfolded length_map]
  have i: "length ks + 1 < max_snat LENGTH('l)" using space fit by arith
  note advance = wsuc_simr[OF i Kemit_parts(2), unfolded simr_def tick_simps]
  note row = emit_band[OF space(2) fit, of A "ks@[(P,e)]"]
  show ?thesis unfolding wemit_leaf_def output_rows_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF put], hypsubst)
     apply (rule spec_bindK[OF advance], hypsubst)
     apply (simp only: length_append list.size map_append list.map case_prod_conv add_Suc_right add_0_right)
     apply (rule row[unfolded output_rows_def length_append list.size map_append list.map case_prod_conv add_Suc_right add_0_right])
    by simp
qed

lemmas emit_leaf_llvm = llvm_costed_refinement[OF
  wemit_leaf_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] emit_leaf]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms emit_leaf_llvm emit_band})
  then () else error "Oracle in frontier write"
\<close>

end
