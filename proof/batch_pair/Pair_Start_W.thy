section \<open>The parent array and the two cut buffers\<close>
theory Pair_Start_W
  imports "Mikan_Batch_Build.Run_Divisions_W" "Mikan_Batch_Wide.Batch_Dispatch"
begin

text \<open>Keep the sorted parent for the wide merge. The division loop
  consumes a separate array. It starts as a copy of the parent and
  is replaced by a sorted subarray after a failed stopping test.\<close>

type_synonym wside_memory = "bool list \<times> nat list \<times> nat list \<times> wauxiliary"
abbreviation "wside_memory_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wauxiliary_assn TY"

definition wpair_start :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wside_memory \<Rightarrow> seek_ws
    \<Rightarrow> (wdriver,ecost) nrest" where
  "wpair_start TY Ps np M store0 work = (case store0 of (ua,pa,qa,aux) \<Rightarrow> doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 4*M < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''mul'' (*) 4 M;
     ua \<leftarrow> wmark TY Ps np True ua;
     vs \<leftarrow> wsurvivors TY Ps np ua;
     ls \<leftarrow> mop_oarray_new n;
     rs \<leftarrow> mop_oarray_new n;
     nd \<leftarrow> wenode TY;
     RETURN (((vs,True,(0,0,nd),pa,qa),((ua,M,(0,ls),(0,rs)),aux)),work) })"

sepref_register "wpair_start TYPE('l::len2)"
sepref_def wpair_start_impl is "uncurry4 (PR_CONST (wpair_start TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wside_memory_assn TYPE('l))\<^sup>d *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdriver_assn TYPE('l)"
  unfolding PR_CONST_def wpair_start_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context band_ram
begin

definition side_memory where
  "side_memory t store0 \<longleftrightarrow> (case store0 of (ua,pa,qa,aux) \<Rightarrow>
    wide_mask {} ua \<and> zeroed pa \<and> zeroed qa \<and> auxiliary_ok t aux)"

lemma pair_mark:
  assumes X: "X \<subseteq> V" and ps: "set Ps = X" and mask: "wide_mask U ua" and U: "U \<subseteq> X"
    and f: "length Ps < max_snat LENGTH('l::len2)"
  shows "wmark TYPE('l) Ps (length Ps) flag ua \<le>
    SPECT (emb (wide_mask (if flag then X else {})) (lift_acost ((3 * length Ps + 1) *m Kshape0)))"
proof -
  let ?n = "Suc (Suc N)"
  have init: "length ua = ?n" "U = {v. v < ?n \<and> ua!v}" using mask unfolding wide_mask_def by blast+
  have dom: "set Ps \<subseteq> {..<?n}" using ps X region by auto
  have vs: "\<forall>v\<in>set Ps. v < length ua" using dom init by auto
  have mk: "blk_mk + for_it_cost \<le> 3 *m Kshape0" by (rule le_nK[OF Kshape0_parts(18)]) simp
  have ex: "for_exit_cost \<le> 1 *m Kshape0" by (simp add: costmult_one Kshape0_parts(2))
  note set = wmark_simr[OF refl f vs mk ex, of flag, unfolded simr_def tick_simps]
  show ?thesis by (rule spec_postK[OF set]) (use fold_mark[OF init(1) dom, of flag] dom init(2) U ps
      in \<open>cases flag; auto simp: wide_mask_def\<close>)
qed

definition pair_started where
  "pair_started X Ps t work x \<longleftrightarrow> (\<exists>pa qa env. x = driver_start (length Ps,Ps) pa qa env work \<and>
    zeroed pa \<and> zeroed qa \<and> collected (4 * G.vol X) X [] (fst env) \<and> auxiliary_ok t (snd env))"

lemma pair_start:
  assumes X: "X \<subseteq> V" and ps: "sorted_wrt (<) Ps" "set Ps = X" and mem: "side_memory t store0"
    and fit: "6*(4*G.vol X)+5 < max_snat LENGTH('l::len2)" "2*G.vol X+1 < max_snat LENGTH('l)"
  shows "wpair_start TYPE('l) Ps (length Ps) (G.vol X) store0 work \<le>
    SPECT (emb (pair_started X Ps t work) (lift_acost ((13 * G.vol X + 9) *m Ksurvivors)))"
proof -
  let ?M = "G.vol X"
  obtain ua pa qa aux where store0: "store0=(ua,pa,qa,aux)" by (cases store0) auto
  have init: "wide_mask {} ua" "zeroed pa" "zeroed qa" "auxiliary_ok t aux"
    using mem unfolding store0 side_memory_def prod.case by blast+
  have dist: "distinct Ps" using ps(1) by (simp add: strict_sorted_iff)
  have np: "length Ps \<le> ?M" by (rule target_capacity(2)[OF dist ps(2) X])
  have safe: "4 < max_snat LENGTH('l)" "4*?M < max_snat LENGTH('l)" "length Ps < max_snat LENGTH('l)"
    using fit np by arith+
  have vs: "card X = length Ps" "sorted_list_of_set X = Ps" using ps sorted_set_list[OF ps(1)] distinct_card[OF dist] by auto
  have k: "Kshape0 \<le> Ksurvivors" by (rule acost_le_add_nat)
  note mul = specc2_K[OF acost_le_trans_nat[OF Kshape0_parts(6) k]]
  note mark = spec_weaken[OF pair_mark[OF X ps(2) init(1) empty_subsetI safe(3), of True, unfolded if_True]
     costmult_mono_right[OF k]]
  note alloc = spec_weaken[OF oarray_new_spec narray_new_K[OF acost_le_trans_nat[OF Kshape0_parts(10) k]]]
  note empty = wenode_spec[where 'l='l, OF acost_le_trans_nat[OF Kshape0_parts(8) k]]
  have cost: "1 + (3*length Ps + 1 + (2*?M + 3 + (4*?M+1 + (4*?M+1 + (2+0))))) \<le> 13*?M + 9"
    using np by arith
  show ?thesis unfolding store0 wpair_start_def prod.case
    apply (rule spec_moreK[OF _ cost])
    apply (rule spec_assertK[OF conjI[OF safe(1,2)]])
    apply (rule spec_bindK[OF mul], hypsubst)
    apply (rule spec_bindK[OF mark])
    subgoal for unused a
    proof -
      assume a: "wide_mask X a"
      note copy = survivors_bound[OF X subset_refl ps a fit(2), unfolded vs]
      show ?thesis
        apply (rule spec_bindK[OF copy], hypsubst)
        apply (rule spec_bindK[OF alloc], hypsubst)
        apply (rule spec_bindK[OF alloc], hypsubst)
        apply (rule spec_bindK[OF empty], hypsubst)
        apply (rule spec_retK)
        by (simp add: pair_started_def init collected_def a)
    qed
    done
qed

end
end
