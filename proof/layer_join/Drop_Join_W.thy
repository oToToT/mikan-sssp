section \<open>Combining restricted rows and releasing their storage\<close>
theory Drop_Join_W
  imports "Mikan_Layer_Ops.Route_Layer_W"
begin

hide_const (open) Correctness.cost

type_synonym wjoin_stage = "bool \<times> int list \<times> bool list \<times> nat list"
abbreviation "wjoin_stage_assn TY \<equiv> bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a
   array_assn bool1_assn \<times>\<^sub>a mnat_assn TY"

definition wdrop_join :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    cp_children \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> (wjoin_stage,ecost) nrest" where
  "wdrop_join TY gr vs n nt b ks mb ix = doN {
     (nc,ks,mb,ix,ok,l) \<leftarrow> wb_combine_sized TY gr vs n nt b ks mb ix;
     wb_free_children TY nc ks;
     RETURN (ok,l,mb,ix) }"

sepref_register "wdrop_join TYPE('l::len2)"

sepref_def wdrop_join_impl is "uncurry7 (PR_CONST (wdrop_join TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d
     *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wjoin_stage_assn TYPE('l)"
  unfolding PR_CONST_def wdrop_join_def by sepref_solver

definition Kdrop_join :: "(char list,nat) acost" where "Kdrop_join = 3 *m Kex_combine + Kbcfree"
lemma drop_join_parts: "3 *m Kex_combine \<le> Kdrop_join" "Kbcfree \<le> Kdrop_join"
  unfolding Kdrop_join_def by (rule acost_le_add_nat, rule acost_le_add_left)
lemma wfR2_Kdrop_join: "wfR2 Kdrop_join"
  by (simp add: Kdrop_join_def wfR2_costmult wfR2_Kex_combine wfR2_Kbcfree)

abbreviation "empty_bits n \<equiv> replicate n False"
abbreviation "empty_indices n \<equiv> replicate n (0::nat)"

definition join_stage where
  "join_stage N res z \<longleftrightarrow> (case z of (ok,ls,mb,ix) \<Rightarrow> mround_result (ok,ls)=res \<and>
     mb=empty_bits N \<and> ix=empty_indices N)"

context signed_rows
begin

abbreviation "row_size vs \<equiv> length vs + sum_list (map (deg st) vs)"
abbreviation "join_units vs ks b \<equiv> Suc b * (row_size vs + kid_work ks)"
abbreviation "join_limit vs ks b \<equiv> 180*join_units vs ks b + 4*length vs + length ks + 4"
abbreviation "join_graph \<equiv> (st,to,eid,cst)"
abbreviation "word_limit B z \<equiv> mag cst + 5*N + 16*z + 4 \<le> B"

lemma drop_join_bound:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and kids: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
    and fit: "N < max_snat LENGTH('l::len2)" "length to \<le> B" "2 * B + 1 < max_snat LENGTH('l)"
        "length ks < max_snat LENGTH('l)"
    and room: "word_limit B (join_limit vs ks b)"
  shows "wdrop_join TYPE('l) join_graph vs (length vs) (length ks) b (cp_children_of ks)
       (empty_bits N) (empty_indices N) \<le> SPECT
    (emb (join_stage N (combine vs ks b)) (lift_acost ((join_limit vs ks b + (2*length ks + 1 + 0)) *m Kdrop_join)))"
proof -
  let ?xs = "wb_kept_children vs ks"
  let ?R = "rcombine vs ks b (empty_bits N) (empty_indices N)"
  note val = rcombine_spec[OF vs kids, where b=b]
  have time: "ttime ?R \<le> join_limit vs ks b" using val(2) by (simp only: mult.assoc)
  have bound: "word_limit B (ttime ?R)"
    by (rule order_trans[OF _ room], intro add_mono mult_le_mono order_refl time)
  have off: "\<forall>u<N. \<not> empty_bits N ! u" by simp
  note com = wb_combine_sized_simr[OF vs kids length_replicate off length_replicate fit(1-3) bound,
    unfolded simr_def val(1)]
  have budget: "ttime ?R *m (3 *m Kex_combine) \<le> join_limit vs ks b *m Kdrop_join"
    by (rule acost_le_trans_nat[OF costmult_mono_left[OF time] costmult_mono_right[OF drop_join_parts(1)]])
  have sz: "length ?xs < max_snat LENGTH('l)" by (rule le_less_trans[OF wb_kept_children_le fit(4)])
  note free = spec_weaken[OF wb_free_children_full[OF refl sz] costmult_mono_right[OF drop_join_parts(2)]]
  have le: "2 * length ?xs + 1 \<le> 2 * length ks + 1"
    using wb_kept_children_le[of vs ks] by arith
  show ?thesis unfolding wdrop_join_def
    apply (rule spec_bindK[OF spec_weaken[OF com budget]])
    apply (simp only: split_paired_all prod.case fst_conv snd_conv wex_combined_result_def prod.inject)
      apply (elim conjE, hypsubst)
      apply (rule spec_bindK[OF spec_moreK[OF free le]])
      by (rule spec_retK) (simp add: join_stage_def)
qed

end
end
