section \<open>Time for inserting a new key\<close>
theory Veb_Put_W
  imports Veb_Call_W
begin

lemma vput_length[simp]: "length (vput k z p w x a) = length a"
  by (induction k arbitrary: p w x a) (simp_all add: vput_step_def Let_def split: if_splits)

lemma wvput_branch:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and w: "1 < w"
    and i: "i < vcount w" and j: "j < vbase w" "j \<notin> vcluster w (vrest S) i"
    and call: "\<And>p' w' T y b. w' = vlo w \<or> w' = vhi w \<Longrightarrow> vrep z p' w' T b \<Longrightarrow>
       vfits TYPE('l) z b \<Longrightarrow> y < 2^w' \<Longrightarrow> y \<notin> T \<Longrightarrow>
       wvput TYPE('l) (z,p',w',y,b) \<le> vcost (vput k z p' w' y b) n"
  defines "q \<equiv> vchild p w i" and "test \<equiv> vfirst z (vchild p w i) (vlo w) a = z"
  shows "MIf test (doN {
         r \<leftarrow> wveb_slot TYPE('l) q (vlo w) j;
         b \<leftarrow> mop_array_upd a r j;
         ASSERT (p+1 < max_snat LENGTH('l));
         s \<leftarrow> SPECc2 ''add'' (+) p 1;
         wvput TYPE('l) (z,s,vhi w,i,b) }) (wvput TYPE('l) (z,q,vlo w,j,a))
    \<le> vcost (if test then vput k z (Suc p) (vhi w) i (a[vslot q (vlo w) j:=j])
                   else vput k z q (vlo w) j a) (n+6)"
proof -
  note child = vrep_big(3)[OF rep w i, folded q_def]
  let ?U = "vcluster w (vrest S) i"
  let ?b = "a[vslot q (vlo w) j:=j]"
  have insert: "wvput TYPE('l) (z,Suc p,vhi w,i,?b) \<le> vcost (vput k z (Suc p) (vhi w) i ?b) n"
    if yes: test
  proof -
    have empty: "?U={}" using yes vrep_empty_iff[OF child] unfolding test_def q_def by simp
    have new: "i \<notin> vindex w (vrest S)" by (simp only: vindex_iff empty; simp)
    note fill = vfill[OF child[unfolded empty] j(1)]
    note summary = vchild_summary[OF rep w conjunct1[OF fill[unfolded q_def]], folded q_def]
    show ?thesis by (rule call[OF disjI2[OF refl] summary _ i new]) (use fit in simp)
  qed
  have suc: "p+1 = Suc p" by simp
  show ?thesis
    apply (rule spec_moreK, rule vif[where n="n+5"])
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF wveb_slot_spec[OF child conjunct1[OF fit] j(1)]], hypsubst)
       apply (rule spec_bindK[OF vstore[OF vslot_index[OF child j(1)]]], hypsubst)
       apply (rule spec_assertK[OF vrep_succ[OF rep fit w]])
       apply (rule spec_bindK[OF vadd], hypsubst, simp only: suc)
       apply (rule spec_postK[OF insert], assumption, simp)
      apply simp
     apply (rule spec_moreK[OF spec_postK[OF call[OF disjI1[OF refl] child fit j]]], simp, simp)
    by simp
qed

lemma wvput_step_cost:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
    and x: "x < 2^w" and fresh: "x \<notin> S"
    and call: "\<And>p' w' T y b. 1 < w \<Longrightarrow> w' = vlo w \<or> w' = vhi w \<Longrightarrow> vrep z p' w' T b \<Longrightarrow>
       vfits TYPE('l) z b \<Longrightarrow> y < 2^w' \<Longrightarrow> y \<notin> T \<Longrightarrow>
       wvput TYPE('l) (z,p',w',y,b) \<le> vcost (vput k z p' w' y b) n"
  shows "wvput TYPE('l) (z,p,w,x,a) \<le> vcost (vput_step (vput k z) z p w x a) (n+40)"
proof -
  note addr = vrep_addr(1)[OF rep]
  note len = conjunct1[OF fit]
  have four: "4 < max_snat LENGTH('l)" using fit by blast
  show ?thesis
    apply (subst wvput_unfold, rule spec_moreK, rule vcall)
    unfolding wvput_body_def prod.case
    apply (rule spec_bindK[OF vnth[OF addr]], hypsubst)
    apply (rule spec_bindK[OF vcmp], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF Kveb_ops(9)]], hypsubst)
    apply (rule vif[where n="n+34"])
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF wveb_slot_spec[OF rep len x]], hypsubst)
       apply (rule spec_postK[OF vstore[OF vslot_index[OF rep x]]], simp only: vput_step_def if_P)
      apply simp
    subgoal premises stop
    proof -
      have w: "1 < w" using stop vrep_data(1)[OF rep] by arith
      note big = vrep_big[OF rep w]
      have ne: "S \<noteq> {}" using big(1) stop by (auto simp: vmark_def)
      have root: "a!p = Min S" using ne big(1) by (simp add: vmark_def)
      let ?y = "max x (a!p)"
      let ?i = "?y div vbase w" and ?j = "?y mod vbase w"
      have bound: "Set.insert x S \<subseteq> {..<2^w}" using vrep_data(4)[OF rep] x by simp
      have y: "?y < 2^w" "?y \<notin> vrest S"
        using vput_split(2,3)[OF vrep_finite[OF rep] ne fresh] bound unfolding root by auto
      have i: "?i < vcount w" by (rule vindex_bound[OF y(1)])
      have j: "?j < vbase w" "?j \<notin> vcluster w (vrest S) ?i"
        using y(2) by (simp_all add: vcluster_def div_mult_mod_eq)
      note child = big(3)[OF i]
      note parts = wveb_parts_spec[OF vrep_fit[OF child fit] less_trans[OF y(1) vrep_fit[OF rep fit]]]
      note branch = wvput_branch[OF rep fit w i j call[OF w]]
      show ?thesis
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF wveb_order_spec], hypsubst, simp only: prod.case)
         apply (rule spec_bindK[OF wveb_bits_spec[OF four]], hypsubst, simp only: prod.case)
         apply (rule spec_bindK[OF parts], hypsubst, simp only: prod.case)
         apply (rule spec_bindK[OF wveb_child_spec[OF rep fit w i]], hypsubst)
         apply (rule spec_bindK[OF wveb_first_spec[OF child len]], hypsubst)
         apply (rule spec_bindK[OF vcmp], hypsubst)
         apply (rule spec_bindK[OF branch], assumption+, hypsubst)
         apply (rule spec_postK[OF vstore])
          apply (use addr in \<open>simp split: if_splits\<close>)
         apply (simp only: vput_step_def if_not_P[OF stop] Let_def)
        by simp
    qed
    by simp
qed

theorem wvput_spec:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
    and x: "x < 2^w" and fresh: "x \<notin> S" and depth: "w \<le> 2^k"
  shows "wvput TYPE('l) (z,p,w,x,a) \<le> vcost (vput k z p w x a) (40 * Suc k)"
  using assms
proof (induction k arbitrary: w p S x a)
  case 0
  have w: "w=1" using 0(5) vrep_data(1)[OF 0(1)] by simp
  have eq: "vput 0 z p w x a = vput_step (vput 0 z) z p w x a"
    by (simp add: w vput_step_def vslot_def)
  show ?case by (subst eq, rule spec_moreK[OF wvput_step_cost[OF 0(1-4), where n=0]])
    (use w in auto)
next
  case (Suc k)
  have small: "u \<le> 2^k" if "u = vlo w \<or> u = vhi w" for u
    using that Suc.prems(5) by (simp only: power_Suc; arith)
  show ?case unfolding vput.simps
    apply (rule spec_moreK[OF wvput_step_cost[OF Suc.prems(1-4), where n="40 * Suc k"]])
     apply (rule Suc.IH, assumption, assumption, assumption, assumption, rule small, assumption)
    by simp
qed

lemmas wvput_llvm =
  llvm_costed_refinement[OF wvput_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvput_spec]

end
