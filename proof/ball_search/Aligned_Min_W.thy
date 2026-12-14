section \<open>Constant-time dyadic queues on signed natural words\<close>
theory Aligned_Min_W
  imports Veb_Queue_W
begin

text \<open>All natural numbers used by the queue have a clear sign bit.
  The three bitwise operations preserve this condition.\<close>

lemma aq_snat_inv:
  "snat_invar a \<Longrightarrow> snat_invar b \<Longrightarrow> snat_invar (a AND b)"
  "snat_invar a \<Longrightarrow> snat_invar b \<Longrightarrow> snat_invar (a OR b)"
  "snat_invar a \<Longrightarrow> snat_invar b \<Longrightarrow> snat_invar (a XOR b)"
  by (auto simp: snat_invar_def msb_nth bit_simps)

context
begin

interpretation llvm_prim_arith_setup .

lemma aq_snat_bitwise:
  "snat.is_bin_op ''and'' (\<lambda>_ _ _. True) ll_and (AND) (AND)"
  "snat.is_bin_op ''or'' (\<lambda>_ _ _. True) ll_or (OR) (OR)"
  "snat.is_bin_op ''xor'' (\<lambda>_ _ _. True) ll_xor (XOR) (XOR)"
  by (all \<open>rule snat.is_bin_opI; auto simp: vcg_normalize_simps aq_snat_inv snat_eq_unat_aux2 unat_and unat_or unat_xor\<close>)

end

lemma aq_bit_hnr[sepref_fr_rules]:
  "(uncurry ll_and, uncurry (PR_CONST (SPECc2 ''and'' (AND)))) \<in> snat_assn\<^sup>k *\<^sub>a snat_assn\<^sup>k \<rightarrow>\<^sub>a snat_assn"
  "(uncurry ll_or, uncurry (PR_CONST (SPECc2 ''or'' (OR)))) \<in> snat_assn\<^sup>k *\<^sub>a snat_assn\<^sup>k \<rightarrow>\<^sub>a snat_assn"
  "(uncurry ll_xor, uncurry (PR_CONST (SPECc2 ''xor'' (XOR)))) \<in> snat_assn\<^sup>k *\<^sub>a snat_assn\<^sup>k \<rightarrow>\<^sub>a snat_assn"
  unfolding PR_CONST_def using aq_snat_bitwise[THEN snat.hn_bin_op, folded snat_rel_def]
  by (simp_all add: prod_casesK)

abbreviation "aq_assn T \<equiv> wgs_nat T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a
  wgs_nat T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a array_assn (wpair_assn T)"

definition waqbit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "waqbit TY x = doN {
     zero \<leftarrow> SPECc2 ''icmp_eq'' (=) x 0;
     MIf zero (RETURN 0) (doN {
       ASSERT (1 \<le> x);
       y \<leftarrow> SPECc2 ''sub'' (-) x 1;
       a \<leftarrow> SPECc2 ''and'' (AND) x y;
       ASSERT (a \<le> x);
       SPECc2 ''sub'' (-) x a }) }"

sepref_register "waqbit TYPE('l::len2)"
sepref_def waqbit_impl is "PR_CONST (waqbit TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def waqbit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemmas va_and = specc2_K[OF Kveb_ops(2)]
lemmas va_or = specc2_K[OF Kveb_ops(9)]
lemmas va_xor = specc2_K[OF Kveb_ops(14)]
lemmas va_lt = specc2_K[OF Kveb_ops(10)]

lemma waqbit_spec: "waqbit TYPE('l::len2) x \<le> vcost (qbit x) 5"
  unfolding waqbit_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF vcmp], hypsubst)
   apply (rule vif[where n="1+(1+1)"])
    apply (rule spec_retK, simp)
   apply (rule spec_assertK, arith)
   apply (rule spec_bindK[OF vsub], hypsubst)
   apply (rule spec_bindK[OF va_and], hypsubst)
   apply (rule spec_assertK, rule AND_upper_nat1)
   apply (rule spec_postK[OF vsub], simp add: qbit_def)
  by simp

definition waqlive :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aqueue \<Rightarrow> (bool,ecost) nrest" where
  "waqlive TY z w q = (case q of (g,t,m,h,n,r) \<Rightarrow> doN {
     i \<leftarrow> mop_array_nth h 0;
     a \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 i;
     b \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 m;
     SPECc2 ''or'' (\<or>) a b })"

sepref_register "waqlive TYPE('l::len2)"
sepref_def waqlive_impl is "uncurry2 (PR_CONST (waqlive TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (aq_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def waqlive_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma waqlive_spec:
  assumes rep: "aqrep z w C q M n"
  shows "waqlive TYPE('l::len2) z w q \<le> vcost (M \<noteq> {#}) 4"
proof -
  obtain g t m h u r where q: "q = (g,t,m,h,u,r)" by (cases q)
  note d = aqrep_data[OF rep[unfolded q]]
  have p: "0 < length h" using d(5,13) by simp
  have e: "0 < h!0 \<or> 0 < m \<longleftrightarrow> M \<noteq> {#}" using aqlive_spec[OF rep[unfolded q]] by auto
  show ?thesis unfolding waqlive_def q prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vnth[OF p]], hypsubst)
     apply (rule spec_bindK[OF va_lt], hypsubst)+
     apply (rule spec_postK[OF va_or], simp only: e)
    by simp
qed

definition waqpush :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> aqueue \<Rightarrow> (aqueue,ecost) nrest" where
  "waqpush TY z w p q = (case p of (x,v) \<Rightarrow> case q of (g,t,m,h,n,r) \<Rightarrow> doN {
     a \<leftarrow> waqbit TY x;
     m \<leftarrow> SPECc2 ''or'' (OR) m a;
     i \<leftarrow> mop_array_nth h x;
     ASSERT (n+1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''add'' (+) n 1;
     r \<leftarrow> mop_array_upd r n (v,i);
     h \<leftarrow> mop_array_upd h x j;
     RETURN (g,t,m,h,j,r) })"

sepref_register "waqpush TYPE('l::len2)"
sepref_def waqpush_impl is "uncurry3 (PR_CONST (waqpush TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpair_assn TYPE('l))\<^sup>k *\<^sub>a
      (aq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a aq_assn TYPE('l)"
  unfolding PR_CONST_def waqpush_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "aqtime \<equiv> 64::nat"

lemma waqpush_spec:
  assumes rep: "aqrep z w C q M n" and fit: "vqfits TYPE('l::len2) z C"
    and x: "x < 2^w" "qwindow (fst (snd q)) x" and room: "n < C"
  shows "waqpush TYPE('l) z w (x,v) q \<le>
    SPECT (emb (\<lambda>q'. aqrep z w C q' (M+{#(x,v)#}) (Suc n) \<and> fst (snd q')=fst (snd q))
      (lift_acost (aqtime *m Kveb)))"
proof -
  obtain g t m h u r where q: "q = (g,t,m,h,u,r)" by (cases q)
  note d = aqrep_data[OF rep[unfolded q]]
  have ix: "x < length h" using d(1,5) x(1) by simp
  have space: "u < length r" using room d(6,7) by simp
  have limit: "u+1 < max_snat LENGTH('l)" using room d(6) fit by arith
  note post = aqpush_spec[OF rep[unfolded q] x(1) x(2)[unfolded q fst_conv snd_conv] room, where v=v]
  show ?thesis unfolding waqpush_def q prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF waqbit_spec], hypsubst)
     apply (rule spec_bindK[OF va_or], hypsubst)
     apply (rule spec_bindK[OF vnth[OF ix]], hypsubst)
     apply (rule spec_assertK[OF limit])
     apply (rule spec_bindK[OF vadd], hypsubst)
     apply (rule spec_bindK[OF vstore[OF space]], hypsubst)
     apply (rule spec_bindK[OF vstore[OF ix]], hypsubst)
     apply (rule spec_retK[where n=0], simp only: One_nat_def add_Suc_right add_0_right fst_conv snd_conv post simp_thms)
    by simp
qed

subsection \<open>Four probes, with the fourth shared with extraction\<close>

definition waqprobe :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "waqprobe TY h a x = doN {
     i \<leftarrow> mop_array_nth h x;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) i 0;
     MIf empty (doN {
       ASSERT (x+a < max_snat LENGTH('l));
       SPECc2 ''add'' (+) x a }) (RETURN x) }"

sepref_register "waqprobe TYPE('l::len2)"
sepref_def waqprobe_impl is "uncurry2 (PR_CONST (waqprobe TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def waqprobe_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma waqprobe_spec:
  assumes buckets: "vbuckets r n h M" and fit: "length h < max_snat LENGTH('l::len2)"
    and y: "y \<in> vkeys M" "\<And>x. x \<in> vkeys M \<Longrightarrow> y \<le> x" "a dvd y"
    and phase: "qphase a y (Suc k) x"
  shows "waqprobe TYPE('l) h a x \<le> SPECT (emb (qphase a y k) (lift_acost (4 *m Kveb)))"
proof -
  have lim: "y < length h" using buckets y(1) unfolding vbuckets_def by auto
  have xy: "x \<le> y" and dx: "a dvd x" using phase unfolding qphase_def by auto
  have ix: "x < length h" using xy lim by arith
  have empty: "h!x = 0 \<longleftrightarrow> x\<noteq>y"
  proof -
    have "x \<in> vkeys M \<longleftrightarrow> x=y" using xy y(1,2) by (metis antisym)
    then show ?thesis by (simp only: vbuckets_head[OF buckets ix])
  qed
  have room: "x+a < max_snat LENGTH('l)" if "h!x=0"
    using qbit_gap[OF dx y(3) le_neq_implies_less[OF xy iffD1[OF empty that]]] lim fit by arith
  note step = qphase_step[OF phase y(3)]
  show ?thesis unfolding waqprobe_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vnth[OF ix]], hypsubst)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule vif[where n=1])
      apply (rule spec_assertK, rule room, assumption)
      apply (rule spec_postK[OF vadd], use step empty in fastforce)
     apply (rule spec_retK, use step empty in fastforce)
    by simp
qed

definition waqfirst :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "waqfirst TY h t m = doN {
     i \<leftarrow> mop_array_nth h t;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) i 0;
     MIf empty (doN {
       a \<leftarrow> waqbit TY m;
       ASSERT (a \<noteq> 0);
       q \<leftarrow> SPECc2 ''udiv'' (div) t a;
       ASSERT (q*a < max_snat LENGTH('l));
       b \<leftarrow> SPECc2 ''mul'' (*) q a;
       ASSERT (b+a < max_snat LENGTH('l));
       p \<leftarrow> SPECc2 ''add'' (+) b a;
       p \<leftarrow> waqprobe TY h a p;
       p \<leftarrow> waqprobe TY h a p;
       waqprobe TY h a p }) (RETURN t) }"

sepref_register "waqfirst TYPE('l::len2)"
sepref_def waqfirst_impl is "uncurry2 (PR_CONST (waqfirst TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def waqfirst_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma waqfirst_spec:
  assumes rep: "aqrep z w C (g,t,m,h,u,r) M n" and fit: "vqfits TYPE('l::len2) z C"
    and y: "y \<in> vkeys M" "\<And>x. x \<in> vkeys M \<Longrightarrow> y \<le> x"
  shows "waqfirst TYPE('l) h t m \<le> vcost y 23"
proof -
  note d = aqrep_data[OF rep]
  have lim: "y < length h" using d(11) y(1) unfolding vbuckets_def by auto
  have hi: "length h < max_snat LENGTH('l)" using fit d(5) by arith
  have it: "t < length h" using d(3,5) by simp
  note empty = vbuckets_head[OF d(11) it]
  have first: "t=y" if "h!t\<noteq>0"
    by (rule antisym) (use d(10)[OF y(1)] y(2)[of t] empty that in \<open>auto simp: qwindow_def\<close>)
  let ?a = "qbit m"
  have probe: "qphase ?a y (Suc k) p \<Longrightarrow> waqprobe TYPE('l) h ?a p \<le>
      SPECT (emb (qphase ?a y k) (lift_acost (4 *m Kveb)))" for k p
    by (rule waqprobe_spec[OF d(11) hi y(1) _ qmask_divides[OF d(9) y(1)]], rule y(2), assumption+)
  show ?thesis unfolding waqfirst_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vnth[OF it]], hypsubst)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule vif[where n="5+(1+(1+(1+(4+(4+4)))))"])
    subgoal premises e
    proof -
      have slot: "0 < ?a" "qphase ?a y 3 (t div ?a * ?a + ?a)"
        by (rule qmask_first[OF d(9) _ iffD1[OF empty e] y(1)], rule d(10), assumption, rule y(2), assumption)+
      have bounds: "t div ?a * ?a < max_snat LENGTH('l)"
        "t div ?a * ?a + ?a < max_snat LENGTH('l)"
        using slot(2) lim hi unfolding qphase_def by arith+
      show ?thesis
        apply (rule spec_bindK[OF waqbit_spec], hypsubst)
        apply (rule spec_assertK, use slot(1) in simp)
        apply (rule spec_bindK[OF vdiv], hypsubst)
        apply (rule spec_assertK[OF bounds(1)])
        apply (rule spec_bindK[OF vmul], hypsubst)
        apply (rule spec_assertK[OF bounds(2)])
        apply (rule spec_bindK[OF vadd], hypsubst)
        apply (rule spec_bindK[OF probe[OF slot(2)[unfolded numeral_3_eq_3]]])
        apply (rule spec_bindK[OF probe], assumption)
        by (rule spec_postK[OF probe[where k=0]], assumption, rule qphase_done, assumption)
    qed
     apply (rule spec_retK, rule first, assumption)
    by simp
qed

end
