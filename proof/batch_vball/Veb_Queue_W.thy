section \<open>Distance buckets and the minimum queue on words\<close>
theory Veb_Queue_W
  imports "Mikan_Batch_Vops.Veb_Operations_W" "Mikan_Batch_Vqsetup.Veb_Init_W"
begin

text \<open>Only the first entry at a distance inserts a key into the set.
  Only the last extraction at that distance deletes it. Zero is the
  null pointer in a bucket. Record i has pointer i+1.\<close>

definition wvqlive :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (bool,ecost) nrest" where
  "wvqlive TY z w q = (case q of (a,h,n,r) \<Rightarrow> doN {
     x \<leftarrow> wveb_first TY z 0 w a;
     SPECc2 ''icmp_slt'' (<) x z })"

sepref_register "wvqlive TYPE('l::len2)"
sepref_def wvqlive_impl is "uncurry2 (PR_CONST (wvqlive TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wvqlive_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wvqpush :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqpush TY z w p q = (case p of (x,v) \<Rightarrow> case q of (a,h,n,r) \<Rightarrow> doN {
     i \<leftarrow> mop_array_nth h x;
     first \<leftarrow> SPECc2 ''icmp_eq'' (=) i 0;
     a \<leftarrow> MIf first (wvput TY (z,0,w,x,a)) (RETURN a);
     ASSERT (n+1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''add'' (+) n 1;
     r \<leftarrow> mop_array_upd r n (v,i);
     h \<leftarrow> mop_array_upd h x j;
     RETURN (a,h,j,r) })"

sepref_register "wvqpush TYPE('l::len2)"
sepref_def wvqpush_impl is "uncurry3 (PR_CONST (wvqpush TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpair_assn TYPE('l))\<^sup>k *\<^sub>a
      (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqpush_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wvqpop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> ((nat \<times> nat) \<times> vqueue,ecost) nrest" where
  "wvqpop TY z w q = (case q of (a,h,n,r) \<Rightarrow> doN {
     x \<leftarrow> wveb_first TY z 0 w a;
     i \<leftarrow> mop_array_nth h x;
     ASSERT (1 \<le> i);
     t \<leftarrow> SPECc2 ''sub'' (-) i 1;
     (v,j) \<leftarrow> mop_array_nth r t;
     last \<leftarrow> SPECc2 ''icmp_eq'' (=) j 0;
     a \<leftarrow> MIf last (wvdel TY (z,0,w,a)) (RETURN a);
     h \<leftarrow> mop_array_upd h x j;
     RETURN ((x,v),a,h,n,r) })"

sepref_register "wvqpop TYPE('l::len2)"
sepref_def wvqpop_impl is "uncurry2 (PR_CONST (wvqpop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpair_assn TYPE('l) \<times>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqpop_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>Cost of one queue operation\<close>

abbreviation "vqfits TY z C \<equiv>
  C < max_snat (len_of TY) \<and> 3*z < max_snat (len_of TY) \<and> 4 < max_snat (len_of TY)"

lemma vq_tree_fit:
  assumes rep: "vqrep z w C (a,h,u,r) M n" and fit: "vqfits TYPE('l::len2) z C"
  shows "vfits TYPE('l) z a"
  using vqrep_data(1)[OF rep] vrep_data(2)[OF vqrep_data(6)[OF rep]] fit
  unfolding vspace_def by linarith

lemma wvqlive_spec:
  assumes rep: "vqrep z w C q M n" and fit: "vqfits TYPE('l::len2) z C"
  shows "wvqlive TYPE('l) z w q \<le> vcost (M \<noteq> {#}) 8"
proof -
  obtain a h u r where q: "q = (a,h,u,r)" by (cases q)
  note tree = vqrep_data(6)[OF rep[unfolded q]]
  note len = conjunct1[OF vq_tree_fit[OF rep[unfolded q] fit]]
  have eq: "vfirst z 0 w a < z \<longleftrightarrow> M \<noteq> {#}"
    using vrep_min(3)[OF tree] vrep_empty_iff[OF tree] by (cases "M = {#}") auto
  show ?thesis unfolding q wvqlive_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_first_spec[OF tree len]], hypsubst)
     apply (rule spec_postK[OF specc2_K[OF Kveb_ops(10)]], simp only: eq)
    by simp
qed

lemma wvqpush_exact:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and x: "x < 2^w" and room: "u < C" and depth: "w \<le> 2^k"
  shows "wvqpush TYPE('l) z w (x,v) q \<le> vcost (vqpush k z w (x,v) q) (40 * Suc k + 6)"
proof -
  obtain a h n r where q: "q = (a,h,n,r)" by (cases q)
  note data = vqrep_data[OF rep[unfolded q]]
  note fits = vq_tree_fit[OF rep[unfolded q] fit]
  have ix: "x < length h" using data(2) x by simp
  have space: "n < length r" using room data(3,4) by simp
  have limit: "n+1 < max_snat LENGTH('l)" using room data(3) fit by arith
  have insert: "MIf (h!x=0) (wvput TYPE('l) (z,0,w,x,a)) (RETURN a)
    \<le> vcost (if h!x=0 then vput k z 0 w x a else a) (40 * Suc k + 1)"
    by (rule vif, rule spec_postK[OF wvput_spec[OF data(6) fits x _ depth]])
       (rule iffD1[OF vbuckets_head[OF data(7) ix]], assumption, simp, rule spec_retK, simp)
  show ?thesis unfolding q wvqpush_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vnth[OF ix]], hypsubst)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule spec_bindK[OF insert], hypsubst)
     apply (rule spec_assertK[OF limit])
     apply (rule spec_bindK[OF vadd], hypsubst)
     apply (rule spec_bindK[OF vstore[OF space]], hypsubst)
     apply (rule spec_bindK[OF vstore[OF ix]], hypsubst)
     apply (rule spec_retK[where n=0], simp add: vqpush_def)
    by simp
qed

lemma wvqpop_exact:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and ne: "M \<noteq> {#}" and depth: "w \<le> 2^k"
  shows "wvqpop TYPE('l) z w q \<le> vcost (vqpop k z w q) (56 * Suc k + 13)"
proof -
  obtain a h n r where q: "q = (a,h,n,r)" by (cases q)
  note tree = vqrep_data(6)[OF rep[unfolded q]]
  note fits = vq_tree_fit[OF rep[unfolded q] fit]
  note ix = vqpop_indices[OF rep[unfolded q] ne]
  let ?x = "vfirst z 0 w a"
  have live: "vkeys M \<noteq> {}" using ne by simp
  obtain v j where read: "r ! (h ! ?x - 1) = (v,j)" by (cases "r ! (h ! ?x - 1)")
  have del: "MIf (j=0) (wvdel TYPE('l) (z,0,w,a)) (RETURN a)
    \<le> vcost (if j=0 then vdel k z 0 w a else a) (56 * Suc k + 1)"
    by (rule vif, rule spec_postK[OF wvdel_spec[OF tree fits live depth]], simp, rule spec_retK, simp)
  show ?thesis unfolding q wvqpop_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_first_spec[OF tree conjunct1[OF fits]]], hypsubst)
     apply (rule spec_bindK[OF vnth[OF ix(1)]], hypsubst)
     apply (rule spec_assertK, use ix(2) in arith)
     apply (rule spec_bindK[OF vsub], hypsubst)
     apply (rule spec_bindK[OF vnth[OF ix(4)]], hypsubst, simp only: read prod.case)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule spec_bindK[OF del], hypsubst)
     apply (rule spec_bindK[OF vstore[OF ix(1)]], hypsubst)
     apply (rule spec_retK[where n=0], simp only: vqpop_def Let_def read prod.case)
    by simp
qed

definition vqcost :: "nat \<Rightarrow> nat" where
  "vqcost k = 56 * Suc k + 23"

lemma wvqpush_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and x: "x < 2^w" and room: "u < C" and depth: "w \<le> 2^k"
  shows "wvqpush TYPE('l) z w (x,v) q \<le>
    SPECT (emb (\<lambda>q'. vqrep z w C q' (M+{#(x,v)#}) (Suc u)) (lift_acost (vqcost k *m Kveb)))"
  by (rule spec_moreK[OF spec_postK[OF wvqpush_exact[OF assms]]])
     (use vqpush_spec[OF rep x room depth, where v=v] in simp, unfold vqcost_def, arith)

lemma wvqpop_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and ne: "M \<noteq> {#}" and depth: "w \<le> 2^k"
  shows "wvqpop TYPE('l) z w q \<le> SPECT
    (emb (\<lambda>((a,v),q'). \<exists>L. M=L+{#(a,v)#} \<and> (\<forall>p\<in>#M. a \<le> fst p) \<and> vqrep z w C q' L u)
      (lift_acost (vqcost k *m Kveb)))"
proof -
  obtain x v q' L where pop: "vqpop k z w q = ((x,v),q')" "M=L+{#(x,v)#}"
    "\<forall>p\<in>#M. x \<le> fst p" "vqrep z w C q' L u" by (rule vqpop_spec[OF rep ne depth])
  show ?thesis
    apply (rule spec_moreK[OF spec_postK[OF wvqpop_exact[OF assms]]])
     apply (simp only: pop(1), hypsubst, simp only: prod.case)
     apply (rule exI[of _ L], rule conjI[OF pop(2) conjI[OF pop(3,4)]])
    by (simp add: vqcost_def)
qed

lemmas wvqlive_llvm =
  llvm_costed_refinement[OF wvqlive_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqlive_spec]
lemmas wvqpush_llvm =
  llvm_costed_refinement[OF wvqpush_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqpush_spec]
lemmas wvqpop_llvm =
  llvm_costed_refinement[OF wvqpop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqpop_spec]

subsection \<open>Draining an interrupted search\<close>

definition wvqdrop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqdrop TY z w q = doN { (p,q) \<leftarrow> wvqpop TY z w q; RETURN q }"

sepref_register "wvqdrop TYPE('l::len2)"
sepref_def wvqdrop_impl is "uncurry2 (PR_CONST (wvqdrop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqdrop_def
  by sepref_solver

definition wvqdrain :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqdrain TY z w = monadic_WHILEIT (\<lambda>_. True) (wvqlive TY z w) (wvqdrop TY z w)"

sepref_register "wvqdrain TYPE('l::len2)"
sepref_def wvqdrain_impl is "uncurry2 (PR_CONST (wvqdrain TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqdrain_def
  by sepref_solver

definition wvqclear :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (vqueue,ecost) nrest" where
  "wvqclear TY z w q = doN {
     (a,h,n,r) \<leftarrow> wvqdrain TY z w q;
     RETURN (a,h,0,r) }"

sepref_register "wvqclear TYPE('l::len2)"
sepref_def wvqclear_impl is "uncurry2 (PR_CONST (wvqclear TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vq_assn TYPE('l)"
  unfolding PR_CONST_def wvqclear_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wvqdrop_exact:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C"
    and ne: "M \<noteq> {#}" and depth: "w \<le> 2^k"
  shows "wvqdrop TYPE('l) z w q \<le> vcost (snd (vqpop k z w q)) (56 * Suc k + 13)"
  unfolding wvqdrop_def
  apply (rule spec_bindK[OF wvqpop_exact[OF assms], where b=0, unfolded add_0_right], hypsubst)
  by (simp only: case_prod_unfold, rule spec_retK, rule refl)

lemma wvqloop:
  assumes live: "wvqlive TYPE('l::len2) z w q \<le> vcost go 8"
    and step: "go \<Longrightarrow> bindT (wvqdrop TYPE('l) z w q) (wvqdrain TYPE('l) z w)
        \<le> SPECT (emb P (lift_acost (n *m Kveb)))"
    and exit: "\<not>go \<Longrightarrow> P q"
  shows "wvqdrain TYPE('l) z w q \<le> SPECT (emb P (lift_acost ((1+(8+(n+1))) *m Kveb)))"
proof -
  have call: "SPECT [() \<mapsto> cost ''call'' 1] \<le> vcost () 1"
    by (rule spec_oneK[OF _ Kveb_ops(11)]) (simp add: lift_acost_cost one_enat_def SPECT_single_emb')
  show ?thesis unfolding wvqdrain_def
    apply (subst monadic_WHILEIT_unfold)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_assertK, simp)
    apply (rule spec_bindK[OF live], hypsubst)
    apply (rule vif)
     apply (rule step[unfolded wvqdrain_def], assumption)
    by (rule spec_retK, rule exit, assumption)
qed

lemma wvqdrain_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C" and depth: "w \<le> 2^k"
  shows "wvqdrain TYPE('l) z w q \<le>
    SPECT (emb (\<lambda>q'. vqrep z w C q' {#} u) (lift_acost (((size M+1)*vqcost k) *m Kveb)))"
  using rep
proof (induction "size M" arbitrary: M q rule: less_induct)
  case less
  note live = wvqlive_spec[OF less.prems fit]
  show ?case
    apply (rule spec_moreK, rule wvqloop[OF live, where n="(56 * Suc k + 13) + size M * vqcost k"])
    subgoal premises ne
    proof -
      obtain x v q' L where pop: "vqpop k z w q = ((x,v),q')" and eq: "M=L+{#(x,v)#}"
        and post: "vqrep z w C q' L u"
        by (rule vqpop_spec[OF less.prems ne depth]) blast
      have size: "size M = size L + 1" using eq by simp
      note drop = wvqdrop_exact[OF less.prems fit ne depth, unfolded pop snd_conv]
      show ?thesis
        apply (rule spec_bindK[OF drop], hypsubst)
        apply (subst size)
        by (rule less.hyps[OF _ post]) (simp add: size)
    qed
     apply (use less.prems in simp)
    by (simp add: vqcost_def distrib_right)
qed

lemma wvqclear_spec:
  assumes rep: "vqrep z w C q M u" and fit: "vqfits TYPE('l::len2) z C" and depth: "w \<le> 2^k"
  shows "wvqclear TYPE('l) z w q \<le>
    SPECT (emb (\<lambda>q'. vqrep z w C q' {#} 0) (lift_acost (((size M+1)*vqcost k) *m Kveb)))"
  unfolding wvqclear_def
  apply (rule spec_bindK[OF wvqdrain_spec[OF assms], where b=0, unfolded add_0_right])
  subgoal for q'
    by (cases q', simp only: prod.case, rule spec_retK)
       (use vqreset_spec[where z=z and w=w and C=C and q=q' and n=u] in \<open>simp add: vqreset_def\<close>)
  done

lemmas wvqclear_llvm =
  llvm_costed_refinement[OF wvqclear_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvqclear_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wvqlive_llvm wvqpush_llvm wvqpop_llvm wvqclear_llvm})
  then () else error "Unexpected oracle in queue operations"
\<close>

end
