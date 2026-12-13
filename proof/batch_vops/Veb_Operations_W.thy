section \<open>Recursive updates of the integer set\<close>
theory Veb_Operations_W
  imports Veb_Address_W
begin

text \<open>The executable procedures take no fuel argument. At most
one of the two substructures needs a recursive operation. The last
store replaces the minimum after control returns to the parent.\<close>

type_synonym wvput_input = "nat \<times> nat \<times> nat \<times> nat \<times> nat list"
type_synonym wvput_fun = "wvput_input \<Rightarrow> (nat list,ecost) nrest"

definition wvput_body :: "'l::len2 itself \<Rightarrow> wvput_fun \<Rightarrow> wvput_fun" where
  "wvput_body TY rec arg = (case arg of (z,p,w,x,a) \<Rightarrow> doN {
     m \<leftarrow> mop_array_nth a p;
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) m z;
     stop \<leftarrow> SPECc2 ''or'' (\<or>) one empty;
     MIf stop (doN {
       r \<leftarrow> wveb_slot TY p w x;
       mop_array_upd a r x }) (doN {
       (h,y) \<leftarrow> wveb_order TY x m;
       (lo,hi) \<leftarrow> wveb_bits TY w;
       (i,j) \<leftarrow> wveb_parts TY lo y;
       q \<leftarrow> wveb_child TY p hi lo i;
       c \<leftarrow> wveb_first TY z q lo a;
       fresh \<leftarrow> SPECc2 ''icmp_eq'' (=) c z;
       a \<leftarrow> MIf fresh (doN {
         r \<leftarrow> wveb_slot TY q lo j;
         b \<leftarrow> mop_array_upd a r j;
         ASSERT (p+1 < max_snat LENGTH('l));
         s \<leftarrow> SPECc2 ''add'' (+) p 1;
         rec (z,s,hi,i,b) }) (rec (z,q,lo,j,a));
       mop_array_upd a p h }) })"

definition wvput :: "'l::len2 itself \<Rightarrow> wvput_fun" where
  "wvput TY = RECT' (wvput_body TY)"

lemma wvput_mono: "mono2 (wvput_body TYPE('l::len2))"
  unfolding wvput_body_def case_prod_unfold by refine_mono

lemma wvput_unfold:
  "wvput TYPE('l::len2) arg = consume (wvput_body TYPE('l) (wvput TYPE('l)) arg) (cost ''call'' 1)"
  unfolding wvput_def by (rule RECT'_unfold[OF wvput_mono])

abbreviation "wvput_assn T \<equiv> snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a wgs_nat T"

sepref_register "wvput TYPE('l::len2)"
sepref_def wvput_impl is "PR_CONST (wvput TYPE('l::len2))"
  :: "(wvput_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_nat TYPE('l)"
  unfolding PR_CONST_def wvput_def wvput_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

type_synonym wvdel_input = "nat \<times> nat \<times> nat \<times> nat list"
type_synonym wvdel_fun = "wvdel_input \<Rightarrow> (nat list,ecost) nrest"

definition wvdel_body :: "'l::len2 itself \<Rightarrow> wvdel_fun \<Rightarrow> wvdel_fun" where
  "wvdel_body TY rec arg = (case arg of (z,p,w,a) \<Rightarrow> doN {
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     MIf one (doN {
       x \<leftarrow> wveb_first TY z p w a;
       r \<leftarrow> wveb_slot TY p w x;
       mop_array_upd a r z }) (doN {
       (lo,hi) \<leftarrow> wveb_bits TY w;
       ASSERT (p+1 < max_snat LENGTH('l));
       s \<leftarrow> SPECc2 ''add'' (+) p 1;
       i \<leftarrow> wveb_first TY z s hi a;
       empty \<leftarrow> SPECc2 ''icmp_eq'' (=) i z;
       MIf empty (mop_array_upd a p z) (doN {
         q \<leftarrow> wveb_child TY p hi lo i;
         j \<leftarrow> wveb_first TY z q lo a;
         last \<leftarrow> wveb_alone TY z q lo j a;
         d \<leftarrow> wpub_pow2 TY lo;
         ASSERT (i*d < max_snat LENGTH('l) \<and> i*d+j < max_snat LENGTH('l));
         t \<leftarrow> SPECc2 ''mul'' (*) i d;
         h \<leftarrow> SPECc2 ''add'' (+) t j;
         a \<leftarrow> MIf last (doN {
           r \<leftarrow> wveb_slot TY q lo j;
           b \<leftarrow> mop_array_upd a r z;
           rec (z,s,hi,b) }) (rec (z,q,lo,a));
         mop_array_upd a p h }) }) })"

definition wvdel :: "'l::len2 itself \<Rightarrow> wvdel_fun" where
  "wvdel TY = RECT' (wvdel_body TY)"

lemma wvdel_mono: "mono2 (wvdel_body TYPE('l::len2))"
  unfolding wvdel_body_def case_prod_unfold by refine_mono

lemma wvdel_unfold:
  "wvdel TYPE('l::len2) arg = consume (wvdel_body TYPE('l) (wvdel TYPE('l)) arg) (cost ''call'' 1)"
  unfolding wvdel_def by (rule RECT'_unfold[OF wvdel_mono])

abbreviation "wvdel_assn T \<equiv> snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a wgs_nat T"

sepref_register "wvdel TYPE('l::len2)"
sepref_def wvdel_impl is "PR_CONST (wvdel TYPE('l::len2))"
  :: "(wvdel_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_nat TYPE('l)"
  unfolding PR_CONST_def wvdel_def wvdel_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>Charging the call and the last store\<close>

lemma vcall:
  assumes body: "m \<le> vcost y n"
  shows "NREST.consume m (cost ''call'' 1) \<le> vcost y (1+n)"
proof -
  have price: "NREST.consume m (cost ''call'' 1) \<le>
      SPECT (emb (\<lambda>r. r=y) (lift_acost (cost ''call'' 1 + n *m Kveb)))"
    unfolding lift_acost_propagate lift_acost_cost one_enat_def
    by (subst consume_emb[symmetric])
       (rule consume_mono_ecost[OF order_refl body[unfolded lift_acost_propagate lift_acost_cost one_enat_def]])
  show ?thesis
    by (rule spec_weaken[OF price], subst costmult_add_left,
        rule acost_add_mono_nat[OF _ acost_le_refl]) (simp only: costmult_one Kveb_ops(11))
qed

lemma vslot_index:
  assumes rep: "vrep z p w S a" and x: "x < 2^w"
  shows "vslot p w x < length a"
  by (rule less_le_trans[OF vslot_safe(2)[OF x vrep_data(1)[OF rep]] vrep_data(3)[OF rep]])

lemma vrep_fit:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
  shows "2^w < max_snat LENGTH('l)"
  using vrep_data(2)[OF rep] fit by linarith

subsection \<open>Time for inserting a new key\<close>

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

subsection \<open>Time for deleting the minimum key\<close>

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

subsection \<open>Costed refinements of the integer set\<close>

text \<open>If w is at most two to the k, each update uses at most
  56 times (k+1) copies of one fixed instruction vector. The depth
  parameter occurs only in the proof and the pure specification.
  These rules include the effect of the updates on the set.\<close>

lemma wvput_set:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
    and x: "x < 2^w" and fresh: "x \<notin> S" and depth: "w \<le> 2^k"
  shows "wvput TYPE('l) (z,p,w,x,a) \<le>
    SPECT (emb (\<lambda>b. vresult z p w a (Set.insert x S) b) (lift_acost ((40 * Suc k) *m Kveb)))"
  by (rule spec_postK[OF wvput_spec[OF assms]]) (use vput_correct[OF rep x fresh depth] in simp)

lemma wvdel_set:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a"
    and ne: "S \<noteq> {}" and depth: "w \<le> 2^k"
  shows "wvdel TYPE('l) (z,p,w,a) \<le>
    SPECT (emb (\<lambda>b. vresult z p w a (vrest S) b) (lift_acost ((56 * Suc k) *m Kveb)))"
  by (rule spec_postK[OF wvdel_spec[OF assms]]) (use vdel_correct[OF rep ne depth] in simp)

lemmas wvput_set_llvm =
  llvm_costed_refinement[OF wvput_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvput_set]
lemmas wvdel_set_llvm =
  llvm_costed_refinement[OF wvdel_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvdel_set]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wveb_first_llvm wvput_llvm wvdel_llvm
      wvput_set_llvm wvdel_set_llvm wfR2_Kveb})
  then () else error "Unexpected oracle in LLVM integer-set operations"
\<close>

end
