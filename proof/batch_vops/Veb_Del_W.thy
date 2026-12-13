section \<open>Time for deleting the minimum key\<close>
theory Veb_Del_W
  imports Veb_Call_W
begin

lemma vdel_length[simp]: "length (vdel k z p w a) = length a"
  by (induction k arbitrary: p w a) (simp_all add: vdel_step_def Let_def split: if_splits)

lemma wvdel_branch:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and w: "1 < w"
    and i: "i < vcount w" and live: "vindex w (vrest S) \<noteq> {}"
    and un: "vcluster w (vrest S) i \<noteq> {}"
    and call: "\<And>p' w' T b. w' = vlo w \<or> w' = vhi w \<Longrightarrow> vrep z p' w' T b \<Longrightarrow>
       vfits TYPE('l) z b \<Longrightarrow> T \<noteq> {} \<Longrightarrow>
       wvdel TYPE('l) (z,p',w',b) \<le> vcost (vdel k z p' w' b) n"
  defines "q \<equiv> vchild p w i" and "j \<equiv> vfirst z (vchild p w i) (vlo w) a"
  shows "MIf (valone z q (vlo w) j a) (doN {
           r \<leftarrow> wveb_slot TYPE('l) q (vlo w) j;
           b \<leftarrow> mop_array_upd a r z;
           wvdel TYPE('l) (z,Suc p,vhi w,b) }) (wvdel TYPE('l) (z,q,vlo w,a))
    \<le> vcost (if valone z q (vlo w) j a then vdel k z (Suc p) (vhi w) (a[vslot q (vlo w) j:=z])
                   else vdel k z q (vlo w) a) (n+5)"
proof -
  note child = vrep_big(3)[OF rep w i, folded q_def]
  have low: "j < vbase w" unfolding j_def q_def by (rule vrep_min(2)[OF child[unfolded q_def] un])
  let ?b = "a[vslot q (vlo w) j:=z]"
  have sum: "vrep z (Suc p) (vhi w) (vindex w (vrest S)) ?b"
    unfolding q_def by (rule vchild_summary[OF rep w], rule vframe_change)
      (rule vslot_safe[OF low vbits(1)[OF w]])+
  have fits: "vfits TYPE('l) z ?b" using fit by simp
  show ?thesis
    apply (rule spec_moreK, rule vif[where n="n+4"])
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF wveb_slot_spec[OF child conjunct1[OF fit] low]], hypsubst)
       apply (rule spec_bindK[OF vstore[OF vslot_index[OF child low]]], hypsubst)
       apply (rule spec_postK[OF call[OF disjI2[OF refl] sum fits live]], simp)
      apply simp
     apply (rule spec_moreK[OF spec_postK[OF call[OF disjI1[OF refl] child fit un]]], simp, simp)
    by simp
qed

lemma wvdel_step_cost:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and ne: "S \<noteq> {}"
    and call: "\<And>p' w' T b. 1 < w \<Longrightarrow> w' = vlo w \<or> w' = vhi w \<Longrightarrow> vrep z p' w' T b \<Longrightarrow>
       vfits TYPE('l) z b \<Longrightarrow> T \<noteq> {} \<Longrightarrow>
       wvdel TYPE('l) (z,p',w',b) \<le> vcost (vdel k z p' w' b) n"
  shows "wvdel TYPE('l) (z,p,w,a) \<le> vcost (vdel_step (vdel k z) z p w a) (n+56)"
proof -
  note addr = vrep_addr(1)[OF rep]
  note len = conjunct1[OF fit]
  note key = vrep_min(2)[OF rep ne]
  have four: "4 < max_snat LENGTH('l)" using fit by blast
  have suc: "p+1 = Suc p" by simp
  show ?thesis
    apply (subst wvdel_unfold, rule spec_moreK, rule vcall)
    unfolding wvdel_body_def prod.case
    apply (rule spec_bindK[OF vcmp], hypsubst)
    apply (rule vif[where n="n+53"])
    subgoal premises leaf
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF wveb_first_spec[OF rep len]], hypsubst)
       apply (rule spec_bindK[OF wveb_slot_spec[OF rep len key]], hypsubst)
       apply (rule spec_postK[OF vstore[OF vslot_index[OF rep key]]], simp add: vdel_step_def vslot_def leaf)
      by simp
    subgoal premises more
    proof -
      have w: "1 < w" using more vrep_data(1)[OF rep] by arith
      note big = vrep_big[OF rep w]
      let ?i = "vfirst z (Suc p) (vhi w) a"
      let ?I = "vindex w (vrest S)"
      let ?q = "vchild p w ?i"
      let ?j = "vfirst z ?q (vlo w) a"
      show ?thesis
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF wveb_bits_spec[OF four]], hypsubst, simp only: prod.case)
         apply (rule spec_assertK[OF vrep_succ[OF rep fit w]])
         apply (rule spec_bindK[OF vadd], hypsubst, simp only: suc)
         apply (rule spec_bindK[OF wveb_first_spec[OF big(2) len]], hypsubst)
         apply (rule spec_bindK[OF vcmp], hypsubst)
         apply (rule vif[where n="n+41"])
          apply (rule spec_moreK[OF spec_postK[OF vstore[OF addr]]])
           apply (simp only: vdel_step_def more Let_def if_False if_P)
          apply simp
        subgoal premises cont
        proof -
          have live: "?I \<noteq> {}" using cont unfolding vrep_empty_iff[OF big(2)] .
          have i: "?i < vcount w" by (rule vrep_min(2)[OF big(2) live])
          have un: "vcluster w (vrest S) ?i \<noteq> {}"
            using vrep_min(1)[OF big(2) live] unfolding vindex_iff .
          note child = big(3)[OF i]
          note low = vrep_min(2)[OF child un]
          have h: "?i*vbase w+?j < 2^w" using vrep_min(1)[OF child un] vrep_data(4)[OF rep]
            unfolding vcluster_def by auto
          have limit: "?i*vbase w+?j < max_snat LENGTH('l)" by (rule less_trans[OF h vrep_fit[OF rep fit]])
          note branch = wvdel_branch[OF rep fit w i live un call[OF w]]
          show ?thesis
            apply (rule spec_moreK)
             apply (rule spec_bindK[OF wveb_child_spec[OF rep fit w i]], hypsubst)
             apply (rule spec_bindK[OF wveb_first_spec[OF child len]], hypsubst)
             apply (rule spec_bindK[OF wveb_alone_spec[OF child fit low]], hypsubst)
             apply (rule spec_bindK[OF wveb_pow_spec[OF vrep_fit[OF child fit]]], hypsubst)
             apply (rule spec_assertK, use limit in linarith)
             apply (rule spec_bindK[OF vmul], hypsubst)
             apply (rule spec_bindK[OF vadd], hypsubst)
             apply (rule spec_bindK[OF branch], assumption+, hypsubst)
             apply (rule spec_postK[OF vstore])
              apply (use addr in \<open>simp split: if_splits\<close>)
             apply (simp only: vdel_step_def more cont Let_def if_False)
            by simp
        qed
        by simp
    qed
    by simp
qed

theorem wvdel_spec:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
    and ne: "S \<noteq> {}" and depth: "w \<le> 2^k"
  shows "wvdel TYPE('l) (z,p,w,a) \<le> vcost (vdel k z p w a) (56 * Suc k)"
  using assms
proof (induction k arbitrary: w p S a)
  case 0
  have w: "w=1" using 0(4) vrep_data(1)[OF 0(1)] by simp
  have eq: "vdel 0 z p w a = vdel_step (vdel 0 z) z p w a"
    by (simp add: w vdel_step_def vslot_def)
  show ?case by (subst eq, rule spec_moreK[OF wvdel_step_cost[OF 0(1-3), where n=0]])
    (use w in auto)
next
  case (Suc k)
  have small: "u \<le> 2^k" if "u = vlo w \<or> u = vhi w" for u
    using that Suc.prems(4) by (simp only: power_Suc; arith)
  show ?case unfolding vdel.simps
    apply (rule spec_moreK[OF wvdel_step_cost[OF Suc.prems(1-3), where n="56 * Suc k"]])
     apply (rule Suc.IH, assumption, assumption, assumption, rule small, assumption)
    by simp
qed

lemmas wvdel_llvm =
  llvm_costed_refinement[OF wvdel_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvdel_spec]

end
