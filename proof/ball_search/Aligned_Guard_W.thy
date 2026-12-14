section \<open>Bounded table lookups for signed lengths\<close>
theory Aligned_Guard_W
  imports Aligned_Drain_W
begin

text \<open>Lengths above twice the search radius cannot pass the guard.
  Clamping at the first such length keeps both the sum and the index
  in the range paid for at queue initialization, even for a very large
  input cost.\<close>

definition cut_length :: "int \<Rightarrow> int \<Rightarrow> nat" where
  "cut_length R c = min (nat c) (2*nat R+1)"

definition cut_arrival :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where
  "cut_arrival R a c = int (arrival a (cut_length R c))"

lemma cut_window: "qwindow a (nat (cut_arrival R a c))"
  by (simp add: cut_arrival_def arrival_window)

lemma cut_arrival_safe:
  "cut_arrival R a c = clock_step (int a) c \<or>
      (R < cut_arrival R a c \<and> R < clock_step (int a) c)"
proof (cases "nat c \<le> 2*nat R+1")
  case True then show ?thesis by (simp add: cut_arrival_def cut_length_def clock_step_def min_def)
next
  case False
  have e: "cut_length R c = 2*nat R+1" using False by (simp add: cut_length_def min_def)
  show ?thesis unfolding cut_arrival_def e clock_step_def nat_int
    using arrival_lower[of a "nat c"] arrival_lower[of a "2*nat R+1"] False by arith
qed

context bsearch
begin

lemma brelax_capped:
  "brelax (int a) e (lab,seen,h) = (let v=to!e; k=cut_arrival cap a (blen e) in
    if ok v \<and> k \<le> cap \<and> (seen!v \<noteq> t \<or> k < lab!v)
    then (lab[v:=k],seen[v:=t],push h (k,v)) else (lab,seen,h))"
  using cut_arrival_safe[of cap a "blen e"] by (elim disjE; simp add: brelax_def Let_def)

end

definition waqarrive :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (int,ecost) nrest" where
  "waqarrive TY g cap a c = doN {
     ASSERT (0 \<le> cap);
     radius \<leftarrow> wnat cap;
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*radius < max_snat LENGTH('l) \<and> 2*radius+1 < max_snat LENGTH('l));
     bound \<leftarrow> SPECc2 ''mul'' (*) 2 radius;
     limit \<leftarrow> SPECc2 ''add'' (+) bound 1;
     pos \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 c;
     raw \<leftarrow> MIf pos (doN { ASSERT (0 \<le> c); wnat c }) (RETURN 0);
     large \<leftarrow> SPECc2 ''icmp_slt'' (<) limit raw;
     len \<leftarrow> MIf large (RETURN limit) (RETURN raw);
     step \<leftarrow> mop_array_nth g len;
     ASSERT (a + len < max_snat LENGTH('l) \<and> step \<noteq> 0);
     x \<leftarrow> SPECc2 ''add'' (+) a len;
     i \<leftarrow> SPECc2 ''udiv'' (div) x step;
     ASSERT (i*step < max_snat LENGTH('l));
     y \<leftarrow> SPECc2 ''mul'' (*) i step;
     Word_Operations.wint y }"

sepref_register "waqarrive TYPE('l::len2)"
sepref_def waqarrive_impl is "uncurry3 (PR_CONST (waqarrive TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def waqarrive_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

lemma waqarrive_spec:
  assumes cap: "int a \<le> R" "nat R < z" and fit: "vqfits TYPE('l::len2) z C"
    and table: "g=map grain [0..<2*z]"
  shows "waqarrive TYPE('l) g R a c \<le> vcost (cut_arrival R a c) 10"
proof -
  let ?L = "cut_length R c"
  have len: "?L \<le> 2*nat R+1" by (simp add: cut_length_def)
  have p: "?L < 2*z" using cap len by arith
  have i: "?L < length g" and at: "g!?L = grain ?L" by (simp_all add: table p)
  have raw: "MIf (0<c) (doN { ASSERT (0 \<le> c); wnat c }) (RETURNT 0) \<le> vcost (nat c) (0+1)"
    unfolding wnat_def
    by (rule vif, rule spec_assertK, arith, rule spec_retK, simp, rule spec_retK, simp)
  have crop: "MIf (2*nat R+1 < nat c) (RETURNT (2*nat R+1)) (RETURNT (nat c)) \<le> vcost ?L (0+1)"
    by (rule vif, rule spec_retK, simp add: cut_length_def min_def, rule spec_retK, simp add: cut_length_def min_def)
  have sum: "a+?L < max_snat LENGTH('l)" using fit cap len by arith
  have sh: "(a+?L) div grain ?L * grain ?L < max_snat LENGTH('l)"
    using arrival_upper[of a ?L] sum unfolding arrival_def by arith
  show ?thesis unfolding waqarrive_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use cap in arith)
     apply (simp only: wnat_def nres_bind_left_identity)
     apply (rule spec_assertK, use fit cap in arith)
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_bindK[OF vadd], hypsubst)
     apply (rule spec_bindK[OF va_lt], hypsubst)
     apply (rule spec_bindK[OF raw[unfolded wnat_def]], hypsubst)
     apply (rule spec_bindK[OF va_lt], hypsubst)
     apply (rule spec_bindK[OF crop], hypsubst)
     apply (rule spec_bindK[OF vnth[OF i]], hypsubst, simp only: at)
     apply (rule spec_assertK, simp add: sum)
     apply (rule spec_bindK[OF vadd], hypsubst)
     apply (rule spec_bindK[OF vdiv], hypsubst)
     apply (rule spec_assertK[OF sh])
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (unfold Word_Operations.wint_def, rule spec_retK[where n=0], simp only: cut_arrival_def arrival_def)
    by simp
qed

definition waqguard :: "'l::len2 itself \<Rightarrow> aqueue \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> (bool \<times> int \<times> nat, ecost) nrest" where
  "waqguard TY q to eid cst ua cap t a e lab seen = (case q of (g,rest) \<Rightarrow> doN {
     u \<leftarrow> mop_array_nth to e;
     i \<leftarrow> mop_array_nth eid e;
     ci \<leftarrow> mop_array_nth cst i;
     nk \<leftarrow> waqarrive TY g cap a ci;
     okv \<leftarrow> mop_array_nth ua u;
     large \<leftarrow> SPECc2 ''icmp_slt'' (<) cap nk;
     su \<leftarrow> mop_array_nth seen u;
     old \<leftarrow> SPECc2 ''icmp_eq'' (=) su t;
     lu \<leftarrow> mop_array_nth lab u;
     better \<leftarrow> SPECc2 ''icmp_slt'' (<) nk lu;
     upd \<leftarrow> MIf old (RETURN better) (RETURN True);
     valid \<leftarrow> MIf large (RETURN False) (SPECc2 ''and'' (\<and>) okv upd);
     RETURN (valid, nk, u) })"

sepref_register "waqguard TYPE('l::len2)"

sepref_def waqguard_impl is "uncurry10 (PR_CONST (waqguard TYPE('l::len2)))"
  :: "(aq_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def waqguard_def
  by sepref_solver

lemma waqguard_decide:
  "MIf old (RETURNT better) (RETURNT True) \<le> vcost (\<not> old \<or> better) (0+1)"
  "MIf large (RETURNT False) (SPECc2 ''and'' (\<and>) ok upd) \<le> vcost (ok \<and> \<not>large \<and> upd) (1+1)"
  by (rule vif, rule spec_retK, simp, rule spec_retK, simp,
      rule vif, rule spec_retK, simp, rule spec_postK[OF va_and], simp)

context bsearch
begin

lemma waqguard_spec:
  assumes e: "e < length to" and ua: "length ua=N" "\<forall>u<N. ok u \<longleftrightarrow> ua!u"
    and lens: "length lab=N" "length seen=N" and ac: "int a \<le> cap"
    and keys: "nat cap < z" and fit: "vqfits TYPE('l::len2) z C"
    and table: "fst q=map grain [0..<2*z]"
  defines "x \<equiv> cut_arrival cap a (blen e)" and "v \<equiv> to!e"
  shows "waqguard TYPE('l) q to eid cst ua cap t a e lab seen \<le>
     vcost (ok v \<and> x \<le> cap \<and> (seen!v \<noteq> t \<or> x < lab!v),x,v) 22"
proof -
  have u: "to!e<N" "e<length eid" "eid!e<length cst" using heads[OF e] csr(4) e by simp_all
  have k: "to!e < length ua" "to!e < length lab" "to!e < length seen" "ua!(to!e)=ok (to!e)"
    using ua lens u(1) by auto
  have x: "cut_arrival cap a (cst!(eid!e)) = x"
    unfolding x_def cut_arrival_def cut_length_def blen_def by (simp add: max_def)
  show ?thesis unfolding waqguard_def case_prod_beta
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vnth[OF e]], hypsubst)
     apply (rule spec_bindK[OF vnth[OF u(2)]], hypsubst)
     apply (rule spec_bindK[OF vnth[OF u(3)]], hypsubst)
     apply (rule spec_bindK[OF waqarrive_spec[OF ac keys fit table]], hypsubst)
     apply (rule spec_bindK[OF vnth[OF k(1)]], hypsubst)
     apply (rule spec_bindK[OF va_lt], hypsubst)
     apply (rule spec_bindK[OF vnth[OF k(3)]], hypsubst)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule spec_bindK[OF vnth[OF k(2)]], hypsubst)
     apply (rule spec_bindK[OF va_lt], hypsubst)
     apply (rule spec_bindK[OF waqguard_decide(1)], hypsubst)
     apply (rule spec_bindK[OF waqguard_decide(2)], hypsubst)
     apply (rule spec_retK[where n=0], simp only: k(4) x not_less v_def)
    by simp
qed

lemmas waqguard_llvm =
  llvm_costed_refinement[OF waqguard_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] waqguard_spec]

end

end
