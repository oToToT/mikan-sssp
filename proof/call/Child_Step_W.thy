section \<open>Releasing pending children on a failed call\<close>
theory Child_Step_W
  imports "Mikan_Batch.Assemble_W" "Mikan_Layers.Layer_Bill" "Mikan_Grid_Model.Grid_Input"
begin

hide_const (open) Correctness.cost

type_synonym wbsolve_kid_rows = "(nat \<times> nat list \<times> nat) option list"
type_synonym 'w wbsolve_callback = "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w
    \<Rightarrow> (nat list \<times> bool \<times> int list \<times> 'w, ecost) nrest"
type_synonym 'w wbsolve_kid_state = "bool \<times> nat \<times> wbsolve_kid_rows \<times> cp_children \<times> 'w"

abbreviation "wbsolve_rows ks \<equiv> map (\<lambda>z. Some (length (fst z), fst z, snd z)) ks"
abbreviation "wbsolve_rows_assn TY \<equiv> eoarray_assn (snat_assn' TY \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a snat_assn' TY)"
abbreviation "wbsolve_state_assn TY A \<equiv> bool1_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a
   wbsolve_rows_assn TY \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a A"
abbreviation "wbsolve_out_assn TY A \<equiv> bool1_assn \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a A"

definition wbsolve_kid_step :: "'l::len2 itself \<Rightarrow> 'w wbsolve_callback \<Rightarrow> nat \<Rightarrow> 'w wbsolve_kid_state
    \<Rightarrow> ('w wbsolve_kid_state, ecost) nrest" where
  "wbsolve_kid_step TY H i s = (case s of (active, fail_idx, todo, out, W) \<Rightarrow> doN {
    (ent, todo) \<leftarrow> mop_oarray_extract todo i;
    (case ent of (n, vs, e) \<Rightarrow> MIf active
       (doN { (vs', ok, ls, W) \<leftarrow> H vs n e W;
              MIf ok
                (doN { out \<leftarrow> mop_oarray_upd out i (n, vs', ls);
                       RETURN (True, fail_idx, todo, out, W) })
                (doN { mop_free ls; mop_free vs'; RETURN (False, i, todo, out, W) }) })
       (doN { mop_free vs; RETURN (False, fail_idx, todo, out, W) })) })"

definition wbsolve_kids :: "'l::len2 itself \<Rightarrow> 'w wbsolve_callback \<Rightarrow> nat \<Rightarrow> wbsolve_kid_rows \<Rightarrow> 'w
    \<Rightarrow> (bool \<times> cp_children \<times> 'w, ecost) nrest" where
  "wbsolve_kids TY H n todo W = doN {
     out \<leftarrow> mop_oarray_new n;
     (ok, fail_idx, todo, out, W) \<leftarrow> wfor TY 0 n (wbsolve_kid_step TY H) (True, 0, todo, out, W);
     mop_oarray_free todo;
     MIf ok (RETURN (True, out, W))
       (doN { wb_free_children TY fail_idx out;
              empty \<leftarrow> mop_oarray_new 0;
              RETURN (False, empty, W) }) }"

definition Kbsolve :: "(char list, nat) acost" where
  "Kbsolve = Kbcfree + (cost'_narray_new 1 + (cost ''if'' 1 + (mop_array_upd_cost + mop_array_nth_cost)))"

lemma Kbsolve_parts:
  "Kbcfree \<le> Kbsolve" "cost'_narray_new 1 \<le> Kbsolve" "cost ''if'' 1 \<le> Kbsolve"
  "mop_array_upd_cost \<le> Kbsolve" "mop_array_nth_cost \<le> Kbsolve"
  unfolding Kbsolve_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma Kbsolve_loop_parts: "for_it_cost \<le> Kbsolve" "for_exit_cost \<le> Kbsolve"
  by (rule acost_le_trans_nat[OF Kbcfree_parts(2) Kbsolve_parts(1)],
      rule acost_le_trans_nat[OF Kbcfree_parts(3) Kbsolve_parts(1)])

lemma wfR2_Kbsolve: "wfR2 Kbsolve"
  unfolding Kbsolve_def by (simp add: wfR2_Kbcfree)

lemma wb_free_children_padded:
  assumes n: "n < max_snat LENGTH('l::len2)" and P: "length xs = n"
  shows "wb_free_children TYPE('l) n (cp_children_of xs @ replicate p None) \<le> SPECT
     (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
proof -
  let ?cs = "cp_children_of xs @ replicate p None"
  let ?I = "\<lambda>i r. r = (replicate i None @ drop i ?cs, 0::nat)"
  have A: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (?cs,0) \<le> SPECT
       (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 2) [0..<n]) + 1) *m Kbcfree)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. 1 *m Kbcfree"])
    show "?I 0 (?cs,0)" by simp
    show "wfR2 (1 *m Kbcfree)" by (rule wfR2_costmult[OF wfR2_Kbcfree])
    have P: "(1 *m Kbcfree) + for_it_cost \<le> (1 *m Kbcfree) + (1 *m Kbcfree)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kbcfree_parts(2))
    have D: "(1 + 1::nat) = 2" by simp
    have E: "(1 *m Kbcfree) + (1 *m Kbcfree) = 2 *m Kbcfree"
      using costmult_add_left[of 1 1 Kbcfree] unfolding D by (rule sym)
    show "1 *m Kbcfree + for_it_cost \<le> 2 *m Kbcfree" using P unfolding E .
    show "for_exit_cost \<le> Kbcfree" by (rule Kbcfree_parts(3))
  next
    fix i r assume i: "0 \<le> i" "i < n" and R: "?I i r"
    have j: "i < length ?cs" using i(2) P by simp
    note O = rnone_step[OF j]
    have I: "i < length (replicate i None @ drop i ?cs)"
      "(replicate i None @ drop i ?cs) ! i \<noteq> None" using O(1,2) j i(2) P by (simp_all add: nth_append)
    show "wb_free_child TYPE('l) i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (1 *m Kbcfree)))"
      using wb_free_child_spec[OF I, of 0] unfolding R O(3) .
  qed
  have E: "replicate n None @ drop n ?cs = replicate (n+p) (None :: cp_child option)"
    using P by (simp add: replicate_add)
  have W: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (?cs,0) \<le> SPECT
       (emb (?I n) (lift_acost ((2*n+1) *m Kbcfree)))"
    using A by (simp add: sum_list_triv mult.commute)
  have F: "mop_oarray_free (replicate (n+p) (None :: cp_child option)) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost (0 *m Kbcfree)))"
    by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  show ?thesis unfolding wb_free_children_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF W], hypsubst, simp only: prod.case E)
     apply (rule F)
    by simp
qed

lemma wbsolve_kid_inactive:
  assumes i: "i < length todo" "todo ! i = Some (n,vs,e)"
    and K: "Kbsolve \<le> C"
  shows "wbsolve_kid_step TYPE('l::len2) H i (False,k,todo,out,W) \<le> SPECT
    (emb (\<lambda>r. r = (False,k,todo[i := None],out,W)) (lift_acost ((a + 4) *m C)))"
proof -
  note K' = acost_le_trans_nat[OF Kbsolve_parts(3) K] acost_le_trans_nat[OF Kbsolve_parts(5) K]
  let ?Q = "\<lambda>r. r = (False,k,todo[i := None],out,W)"
  let ?E = "bindT (H vs n e W) (\<lambda>(vs',ok,ls,W').
       MIf ok (doN { out' \<leftarrow> mop_oarray_upd out i (n,vs',ls); RETURN (True,k,todo[i := None],out',W') })
         (doN { mop_free ls; mop_free vs'; RETURN (False,i,todo[i := None],out,W') }))"
  let ?F = "doN { mop_free vs; RETURN (False,k,todo[i := None],out,W) }"
  have X: "mop_oarray_extract todo i \<le> SPECT
     (emb (\<lambda>r. r = ((n,vs,e),todo[i := None])) (lift_acost (1 *m C)))"
    using extract_K[OF i(1) _ K'(2)] by (simp only: i(2) option.distinct option.sel simp_thms)
  have M: "MIf False ?E ?F \<le> SPECT (emb ?Q (lift_acost ((0+1) *m C)))"
    by (rule mif_K[OF _ _ K'(1)], simp) (simp only: mop_free_def nres_bind_left_identity; rule spec_retK, rule refl)
  show ?thesis unfolding wbsolve_kid_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule M)
    by simp
qed

definition wbsolve_after :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wbsolve_kid_rows
    \<Rightarrow> cp_children \<Rightarrow> mresult \<Rightarrow> 'w \<Rightarrow> 'w wbsolve_kid_state" where
  "wbsolve_after i k n vs todo out a W = (case a of
      Return ls \<Rightarrow> (True, k, todo[i := None], out[i := Some (n,vs,ls)], W)
    | NegCycle \<Rightarrow> (False, i, todo[i := None], out, W))"

lemma wbsk_mif_extra_true:
  assumes H: "a \<le> SPECT (emb P (lift_acost T))" and K: "cost ''if'' 1 \<le> K"
  shows "MIf True a b \<le> SPECT (emb P (lift_acost (T + 1 *m K)))"
proof -
  have M: "MIf True a b \<le> SPECT (emb P (lift_acost (cost ''if'' 1 + T)))"
    unfolding MIf_def if_True lift_acost_propagate lift_acost_cost consume_emb[symmetric] one_enat_def
    by (rule consume_mono_ecost[OF order_refl H])
  show ?thesis
    by (rule spec_weaken[OF M]) (simp only: costmult_one add.commute[of T]; rule acost_add_mono_nat[OF K acost_le_refl])
qed

lemma wbsolve_kid_active_weighted:
  assumes i: "i < length todo" "todo ! i = Some (n,vs,e)"
    and out: "i < length out" "out ! i = None"
    and K: "Kbsolve \<le> C"
    and H: "H vs n e W \<le> SPECT
        (emb (\<lambda>(vs',ok,ls,W'). vs' = vs \<and> mround_result (ok,ls) = a \<and> P W') (lift_acost T))"
  shows "wbsolve_kid_step TYPE('l::len2) H i (True,k,todo,out,W) \<le> SPECT
    (emb (\<lambda>r. \<exists>W'. P W' \<and> r = wbsolve_after i k n vs todo out a W')
      (lift_acost (T + 4 *m C)))"
proof -
  note K' = acost_le_trans_nat[OF Kbsolve_parts(3) K] acost_le_trans_nat[OF Kbsolve_parts(4) K]
    acost_le_trans_nat[OF Kbsolve_parts(5) K]
  let ?Q = "\<lambda>r. \<exists>W'. P W' \<and> r = wbsolve_after i k n vs todo out a W'"
  let ?L = "\<lambda>vs' ls W'. doN { out' \<leftarrow> mop_oarray_upd out i (n,vs',ls);
                       RETURN (True,k,todo[i := None],out',W') }"
  let ?F = "\<lambda>vs' ls W'. doN { mop_free ls; mop_free vs'; RETURN (False,i,todo[i := None],out,W') }"
  let ?E = "bindT (H vs n e W) (\<lambda>(vs',ok,ls,W'). MIf ok (?L vs' ls W') (?F vs' ls W'))"
  let ?S = "doN { mop_free vs; RETURN (False,k,todo[i := None],out,W) }"
  have X: "mop_oarray_extract todo i \<le> SPECT
     (emb (\<lambda>r. r = ((n,vs,e),todo[i := None])) (lift_acost (1 *m C)))"
    using extract_K[OF i(1) _ K'(3)] by (simp only: i(2) option.distinct option.sel simp_thms)
  have M: "MIf ok (?L vs ls W') (?F vs ls W') \<le> SPECT (emb ?Q (lift_acost ((1+1) *m C)))"
    if R: "mround_result (ok,ls) = a" and P: "P W'" for ok ls W'
  proof (rule mif_K[OF _ _ K'(1)])
    assume O: ok
    have A: "a = Return ls" using R O by (simp add: mround_result_def)
    have U: "mop_oarray_upd out i (n,vs,ls) \<le> SPECT
        (emb (\<lambda>x. x = out[i := Some (n,vs,ls)]) (lift_acost (1 *m C)))"
      by (rule upd_K[OF out K'(2)])
    show "?L vs ls W' \<le> SPECT (emb ?Q (lift_acost (1 *m C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF U], hypsubst)
       apply (rule spec_retK[where n=0])
       apply (intro exI[where x="W'"])
      using A P by (simp_all add: wbsolve_after_def)
  next
    assume "\<not> ok"
    then have A: "a = NegCycle" using R by (simp add: mround_result_def)
    show "?F vs ls W' \<le> SPECT (emb ?Q (lift_acost (1 *m C)))"
      unfolding mop_free_def nres_bind_left_identity
      by (rule spec_retK, intro exI[where x="W'"]) (simp add: A P wbsolve_after_def)
  qed
  have B: "?E \<le> SPECT (emb ?Q (lift_acost (T + (1+1) *m C)))"
  proof (rule spec_bind[OF H])
    fix r assume R: "(case r of (vs',ok,ls,W') \<Rightarrow> vs' = vs \<and> mround_result (ok,ls) = a \<and> P W')"
    obtain vs' ok ls W' where A: "r = (vs',ok,ls,W')" by (cases r) auto
    have V: "vs' = vs" using R unfolding A prod.case by simp
    show "(case r of (vs',ok,ls,W') \<Rightarrow> MIf ok (?L vs' ls W') (?F vs' ls W')) \<le>
       SPECT (emb ?Q (lift_acost ((1+1) *m C)))"
      unfolding A prod.case V by (rule M) (use R in \<open>simp_all add: A\<close>)
  qed

  have D: "MIf True ?E ?S \<le> SPECT (emb ?Q (lift_acost ((T + (1+1) *m C) + 1 *m C)))"
    by (rule wbsk_mif_extra_true[OF B K'(1)])
  have P: "wbsolve_kid_step TYPE('l) H i (True,k,todo,out,W) \<le> SPECT
      (emb ?Q (lift_acost (1 *m C + ((T + (1+1) *m C) + 1 *m C))))"
    unfolding wbsolve_kid_step_def prod.case
    apply (rule spec_bind[OF X], hypsubst)
    apply (simp only: prod.case)
    by (rule D)
  have eq: "(4::nat) = 1 + ((1+1)+1)" by simp
  show ?thesis using P by (simp only: eq costmult_add_left add.assoc add.left_commute)
qed

subsection \<open>The LLVM child loop with a supplied recursive call\<close>

context
  fixes H :: "'w wbsolve_callback" and HI
  fixes A :: "'w \<Rightarrow> 'wi::llvm_rep \<Rightarrow> assn"
  assumes H_rule [sepref_fr_rules]:
    "(uncurry3 HI, uncurry3 (PR_CONST H)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a A\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l) \<times>\<^sub>a A"
begin

sepref_register "PR_CONST H" "wbsolve_kid_step TYPE('l::len2) H"

sepref_def wbsolve_kid_step_impl is "uncurry (PR_CONST (wbsolve_kid_step TYPE('l::len2) H))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbsolve_state_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a wbsolve_state_assn TYPE('l) A"
  unfolding PR_CONST_def wbsolve_kid_step_def
  apply (subst PR_CONST_def[of H, symmetric])
  by sepref

sepref_def wbsolve_kids_impl is "uncurry2 (PR_CONST (wbsolve_kids TYPE('l::len2) H))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbsolve_rows_assn TYPE('l))\<^sup>d *\<^sub>a A\<^sup>d \<rightarrow>\<^sub>a wbsolve_out_assn TYPE('l) A"
  unfolding PR_CONST_def wbsolve_kids_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

end

end
