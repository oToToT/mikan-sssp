section \<open>Restoring the child table after a merge\<close>
theory Pop_Source_W
  imports "Mikan_Layer_Ops.Route_Layer_W"
begin

text \<open>Move the first n row headers to a fresh table. The payload
  arrays stay in place. Only the last source has finished its lifetime.\<close>

definition wpop_source :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> (cp_children,ecost) nrest" where
  "wpop_source TY n cs = doN {
     dst \<leftarrow> mop_oarray_new n;
     (cs,dst) \<leftarrow> wfor TY 0 n wbsource_move (cs,dst);
     ((_,vs,ls),cs) \<leftarrow> mop_oarray_extract cs n;
     mop_free vs;
     mop_free ls;
     mop_oarray_free cs;
     RETURN dst }"

sepref_register "wpop_source TYPE('l::len2)"

sepref_def wpop_source_impl is "uncurry (PR_CONST (wpop_source TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a cpcs_assn TYPE('l)"
  unfolding PR_CONST_def wpop_source_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma pop_source_bound:
  assumes n: "n = length srcs" "Suc n < max_snat LENGTH('l::len2)"
  shows "wpop_source TYPE('l) n (cp_children_of (srcs @ [z])) \<le> SPECT
    (emb (\<lambda>x. x = cp_children_of srcs) (lift_acost ((4*n+3) *m Kbsrc)))"
proof -
  let ?C = Kbsrc
  let ?old = "cp_children_of (srcs @ [z])"
  let ?new = "replicate n (None :: cp_child option)"
  let ?J = "\<lambda>i. take i ?old @ replicate (n-i) None"
  let ?R = "\<lambda>i. replicate i None @ drop i ?old"
  let ?I = "\<lambda>i x. x = (?R i,?J i)"
  have h: "n < max_snat LENGTH('l)" using n(2) by simp
  have W: "wfor TYPE('l) 0 n wbsource_move (?old,?new) \<le> SPECT
    (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 3::nat) [0..<n]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le h, where I="?I" and C="\<lambda>_. 2 *m ?C"])
    show "?I 0 (?old,?new)" by simp
    show "wfR2 (2 *m ?C)" by (rule wfR2_costmult[OF wfR2_Kbsrc])
    show "for_exit_cost \<le> ?C" by (rule Kbsrc_parts(4))
    have B: "for_it_cost \<le> 1 *m ?C" using Kbsrc_parts(3) by (simp only: costmult_one)
    have E: "2 *m ?C + 1 *m ?C = (2 + 1) *m ?C" by (rule costmult_add_left[symmetric])
    show "2 *m ?C + for_it_cost \<le> 3 *m ?C" using acost_add_mono_nat[OF acost_le_refl B, of "2 *m ?C"] E by simp
  next
    fix i x assume i: "0 \<le> i" "i < n" and X: "?I i x"
    have l: "i < length ?old" using n(1) i by simp
    note R = rnone_step[OF l]
    have a: "i < length (?R i)" "?R i ! i = Some (cp_child_of (srcs ! i))" using R l n(1) i by (simp_all add: nth_append)
    have e: "n-i = Suc (n-Suc i)" using i by simp
    have j: "i < length (?J i)" "?J i ! i = None" using l unfolding e by (simp_all add: nth_append)
    have J: "(?J i)[i := Some (cp_child_of (srcs ! i))] = ?J (Suc i)"
      unfolding e replicate_Suc
      using l i n(1) by (simp add: take_Suc_conv_app_nth list_update_append nth_append)
    show "wbsource_move i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (2 *m ?C)))"
      unfolding X using wbsource_move_spec[OF a j] unfolding R(3) J .
  qed
  have R: "?R n = replicate n None @ [Some (cp_child_of z)]" "?J n = cp_children_of srcs"
    using n(1) by simp_all
  have mem: "n < length (?R n)" "?R n ! n \<noteq> None" "the (?R n ! n) = cp_child_of z"
    unfolding R by (simp_all add: nth_append)
  have free: "set ((?R n)[n:=None]) \<subseteq> {None}"
    unfolding R by (simp add: list_update_append set_replicate_conv_if)
  have A: "mop_oarray_new n \<le> SPECT (emb (\<lambda>x. x = ?new) (lift_acost ((n + 1) *m ?C)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kbsrc_parts(5)]])
  show ?thesis unfolding wpop_source_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF W], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF extract_K[OF mem(1,2) Kbsrc_parts(1), unfolded mem(3)]], hypsubst)
     apply (simp only: prod.case cp_child_of_def mop_free_def nres_bind_left_identity)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0])
     apply (simp only: R(2))
    by (simp add: sum_list_triv; arith)
qed
end
