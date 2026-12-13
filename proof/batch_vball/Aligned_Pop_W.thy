section \<open>Timed extraction and reset of the aligned queue\<close>
theory Aligned_Pop_W
  imports Aligned_Min_W
begin

definition waqoccupied :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "waqoccupied TY z h x = doN {
     inside \<leftarrow> SPECc2 ''icmp_slt'' (<) x z;
     MIf inside (doN {
       i \<leftarrow> mop_array_nth h x;
       SPECc2 ''icmp_slt'' (<) 0 i }) (RETURN False) }"

sepref_register "waqoccupied TYPE('l::len2)"
sepref_def waqoccupied_impl is "uncurry2 (PR_CONST (waqoccupied TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def waqoccupied_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma waqoccupied_spec:
  assumes b: "vbuckets r n h M" and len: "length h = z"
  shows "waqoccupied TYPE('l::len2) z h x \<le> vcost (x \<in> vkeys M) 4"
proof -
  have ix: "x < length h" if "x < z" using len that by simp
  have yes: "0 < h!x \<longleftrightarrow> x \<in> vkeys M" if "x < z"
    using vbuckets_head[OF b ix[OF that]] by auto
  have no: "x \<notin> vkeys M" if "\<not> x < z" using that len b unfolding vbuckets_def by auto
  show ?thesis unfolding waqoccupied_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF va_lt], hypsubst)
     apply (rule vif[where n="1+1"])
      apply (rule spec_bindK[OF vnth], rule ix, assumption, hypsubst)
      apply (rule spec_postK[OF va_lt], simp only: yes)
     apply (rule spec_retK, simp add: no)
    by simp
qed

definition waqerase :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "waqerase TY z h m x j = doN {
     a \<leftarrow> waqbit TY x;
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*a < max_snat LENGTH('l) \<and> x+2*a < max_snat LENGTH('l));
     b \<leftarrow> SPECc2 ''mul'' (*) 2 a;
     p \<leftarrow> SPECc2 ''add'' (+) x b;
     other \<leftarrow> waqoccupied TY z h p;
     live \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 j;
     keep \<leftarrow> SPECc2 ''or'' (\<or>) live other;
     MIf keep (RETURN m) (SPECc2 ''xor'' (XOR) m a) }"

sepref_register "waqerase TYPE('l::len2)"
sepref_def waqerase_impl is "uncurry4 (PR_CONST (waqerase TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def waqerase_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma waqerase_spec:
  assumes b: "vbuckets r n h M" and len: "length h=z"
    and j: "j=0 \<longleftrightarrow> x \<notin> vkeys M" and x: "x < z" and fit: "vqfits TYPE('l::len2) z C"
  shows "waqerase TYPE('l) z h m x j \<le> vcost (qdrop m x (vkeys M)) 15"
proof -
  have live: "0 < j \<longleftrightarrow> x \<in> vkeys M" using j by auto
  show ?thesis unfolding waqerase_def qdrop_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF waqbit_spec], hypsubst)
     apply (rule spec_assertK, use x fit qbit_le[of x] in arith)
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_bindK[OF vadd], hypsubst)
     apply (rule spec_bindK[OF waqoccupied_spec[OF b len]], hypsubst)
     apply (rule spec_bindK[OF va_lt], hypsubst, simp only: live)
     apply (rule spec_bindK[OF va_or], hypsubst)
     apply (rule vif[where n=1])
      apply (rule spec_retK, simp only: if_True)
     apply (rule spec_postK[OF va_xor], simp only: if_False)
    by simp
qed

definition waqpop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aqueue \<Rightarrow> ((nat \<times> nat) \<times> aqueue,ecost) nrest" where
  "waqpop TY z w q = (case q of (g,t,m,h,u,r) \<Rightarrow> doN {
     x \<leftarrow> waqfirst TY h t m;
     i \<leftarrow> mop_array_nth h x;
     ASSERT (1 \<le> i);
     p \<leftarrow> SPECc2 ''sub'' (-) i 1;
     (v,j) \<leftarrow> mop_array_nth r p;
     h \<leftarrow> mop_array_upd h x j;
     m \<leftarrow> waqerase TY z h m x j;
     RETURN ((x,v),g,x,m,h,u,r) })"

sepref_register "waqpop TYPE('l::len2)"
sepref_def waqpop_impl is "uncurry2 (PR_CONST (waqpop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (aq_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wpair_assn TYPE('l) \<times>\<^sub>a aq_assn TYPE('l)"
  unfolding PR_CONST_def waqpop_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma waqpop_cost:
  assumes rep: "aqrep z w C q M n" and fit: "vqfits TYPE('l::len2) z C"
    and ne: "M \<noteq> {#}"
  shows "waqpop TYPE('l) z w q \<le> SPECT
    (emb (\<lambda>((x,v),q'). \<exists>L. M=L+{#(x,v)#} \<and> (\<forall>p\<in>#M. x \<le> fst p) \<and> aqrep z w C q' L n \<and> fst (snd q')=x)
      (lift_acost (42 *m Kveb)))"
proof -
  obtain g t m h u r where q: "q = (g,t,m,h,u,r)" by (cases q)
  note d = aqrep_data[OF rep[unfolded q]]
  let ?x = "Min (vkeys M)"
  have x: "?x \<in> vkeys M" "\<And>a. a \<in> vkeys M \<Longrightarrow> ?x \<le> a" by (rule Min_in, simp, use ne in simp, rule Min_le, simp, assumption)
  have first: "waqfirst TYPE('l) h t m \<le> vcost ?x 23"
    by (rule waqfirst_spec[OF rep[unfolded q] fit x(1)], rule x(2), assumption)
  obtain i v j L where data: "h!?x = Suc i" "i < n" "r!i = (v,j)"
    "M = L + {#(?x,v)#}" "vbuckets r n (h[?x:=j]) L" "j = 0 \<longleftrightarrow> ?x \<notin> vkeys L"
    "aqrep z w C (g,?x,qdrop m ?x (vkeys L),h[?x:=j],u,r) L n"
    by (rule aqpop_spec[OF rep[unfolded q] x(1)], rule x(2), assumption, assumption)
  have ix: "?x < length h" using d(11) x(1) unfolding vbuckets_def by auto
  have ix': "?x < z" using ix d(5) by simp
  have lt: "i < length r" using d(7,12) data(2) by arith
  have len: "length (h[?x:=j]) = z" using d(5) by simp
  have min: "\<forall>p\<in>#M. ?x \<le> fst p" by (intro ballI x(2)) auto
  note erase = waqerase_spec[OF data(5) len data(6) ix' fit, where m=m]
  show ?thesis unfolding waqpop_def q prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF first], hypsubst)
     apply (rule spec_bindK[OF vnth[OF ix]], hypsubst, simp only: data(1))
     apply (rule spec_assertK, simp)
     apply (rule spec_bindK[OF vsub], hypsubst, simp only: diff_Suc_1)
     apply (rule spec_bindK[OF vnth[OF lt]], hypsubst, simp only: data(3) prod.case)
     apply (rule spec_bindK[OF vstore[OF ix]], hypsubst)
     apply (rule spec_bindK[OF erase], hypsubst)
     apply (rule spec_retK[where n=0], simp only: prod.case fst_conv snd_conv)
     apply (rule exI[of _ L], rule conjI[OF data(4) conjI[OF min conjI[OF data(7) refl]]])
    by simp
qed

end
