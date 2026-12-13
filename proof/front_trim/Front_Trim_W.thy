section \<open>Signed and unsigned arithmetic for the adaptive shift\<close>
theory Front_Trim_W
  imports "Mikan_Front_Arcs.Front_Arcs_W"
begin
hide_const (open) Correctness.cost

section \<open>Modular residues and bit trimming for the public certificate\<close>

text \<open>Only the low bits of the signed difference are observed. The raw
word operations may therefore wrap, without requiring the full integer
addition or subtraction to fit the signed machine type.\<close>

definition wcert_bits :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> ('l word,ecost) nrest" where
  "wcert_bits TY x = RETURN (word_of_int x)"

definition wcert_signed :: "'l::len2 word \<Rightarrow> (int,ecost) nrest" where
  "wcert_signed x = RETURN (sint x)"

sepref_register "wcert_bits TYPE('l::len2)" wcert_signed

lemma wcert_bits_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, PR_CONST (wcert_bits TYPE('l::len2))) \<in>
    (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a word_assn' TYPE('l)"
  unfolding wcert_bits_def PR_CONST_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def
  apply sepref_to_hoare
  by vcg

lemma wcert_signed_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, wcert_signed) \<in>
    (word_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wcert_signed_def PR_CONST_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def
  apply sepref_to_hoare
  by vcg

context
begin

interpretation llvm_prim_arith_setup .

lemma wcert_word_ops[sepref_fr_rules]:
  "(uncurry ll_add, uncurry (PR_CONST (SPECc2 ''add'' (+)))) \<in>
       word_assn\<^sup>k *\<^sub>a word_assn\<^sup>k \<rightarrow>\<^sub>a word_assn"
  "(uncurry ll_sub, uncurry (PR_CONST (SPECc2 ''sub'' (-)))) \<in>
       word_assn\<^sup>k *\<^sub>a word_assn\<^sup>k \<rightarrow>\<^sub>a word_assn"
  "(uncurry ll_and, uncurry (PR_CONST (SPECc2 ''and'' (AND)))) \<in>
       word_assn\<^sup>k *\<^sub>a word_assn\<^sup>k \<rightarrow>\<^sub>a word_assn"
  unfolding SPECc2_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
  by (sepref_to_hoare, vcg')+

end

definition wcert_low :: "nat \<Rightarrow> 'l::len2 word \<Rightarrow> ('l word,ecost) nrest" where
  "wcert_low h w = doN {
     ASSERT (h < LENGTH('l));
     p \<leftarrow> SPECc2 ''shl'' (<<) (1::'l word) h;
     m \<leftarrow> SPECc2 ''sub'' (-) p 1;
     SPECc2 ''and'' (AND) w m }"

definition wcert_trim_guard :: "'l::len2 word \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "wcert_trim_guard d h = doN {
     q \<leftarrow> wcert_low h d;
     SPECc2 ''icmp_ne'' op_neq q 0 }"

definition wcert_trim_step :: "nat \<Rightarrow> (nat,ecost) nrest" where
  "wcert_trim_step h = doN {
     ASSERT (0 < h); SPECc2 ''sub'' (-) h 1 }"

definition wcert_trim_word :: "'l::len2 word \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wcert_trim_word d h = monadic_WHILEIT (\<lambda>_. True) (wcert_trim_guard d) wcert_trim_step h"

definition wcert_trim :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (nat,ecost) nrest" where
  "wcert_trim TY h z a c = doN {
     zw \<leftarrow> wcert_bits TY z;
     aw \<leftarrow> wcert_bits TY a;
     cw \<leftarrow> wcert_bits TY c;
     p \<leftarrow> SPECc2 ''add'' (+) zw aw;
     d \<leftarrow> SPECc2 ''sub'' (-) p cw;
     wcert_trim_word d h }"

definition wcert_residue :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int,ecost) nrest" where
  "wcert_residue TY b z a = doN {
     zw \<leftarrow> wcert_bits TY z;
     aw \<leftarrow> wcert_bits TY a;
     d \<leftarrow> SPECc2 ''add'' (+) zw aw;
     out \<leftarrow> wcert_low b d;
     wcert_signed out }"

sepref_register wcert_low wcert_trim_guard wcert_trim_step wcert_trim_word
  "wcert_trim TYPE('l::len2)" "wcert_residue TYPE('l::len2)"

sepref_def wcert_low_impl is "uncurry (wcert_low::nat \<Rightarrow> 'l::len2 word \<Rightarrow> _)"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (word_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a word_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_low_def by sepref

sepref_def wcert_trim_guard_impl is "uncurry (wcert_trim_guard::'l::len2 word \<Rightarrow> _)"
  :: "(word_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wcert_trim_guard_def by sepref

sepref_def wcert_trim_step_impl is "wcert_trim_step"
  :: "(snat_assn' TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_trim_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcert_trim_word_impl is "uncurry (wcert_trim_word :: 'l::len2 word \<Rightarrow> _)"
  :: "(word_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_trim_word_def by sepref

sepref_def wcert_trim_impl is "uncurry3 (PR_CONST (wcert_trim TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
       *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_trim_def by sepref

sepref_def wcert_residue_impl is "uncurry2 (PR_CONST (wcert_residue TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
       *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_residue_def by sepref

definition Kcert_trim :: "(char list,nat) acost" where
  "Kcert_trim = cost ''if'' 1 + (cost ''call'' 1 + (cost ''shl'' 1 + (cost ''add'' 1 +
      (cost ''sub'' 1 + (cost ''and'' 1 + cost ''icmp_ne'' 1)))))"

lemma Kcert_trim_parts:
  "cost ''if'' 1 \<le> Kcert_trim" "cost ''call'' 1 \<le> Kcert_trim"
  "cost ''shl'' 1 \<le> Kcert_trim" "cost ''add'' 1 \<le> Kcert_trim"
  "cost ''sub'' 1 \<le> Kcert_trim" "cost ''and'' 1 \<le> Kcert_trim"
  "cost ''icmp_ne'' 1 \<le> Kcert_trim"
  unfolding Kcert_trim_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kcert_trim: "wfR2 Kcert_trim"
  unfolding Kcert_trim_def by simp

lemma wcert_low_spec:
  assumes W: "h < LENGTH('l::len2)"
  shows "wcert_low h (w::'l word) \<le> SPECT
    (emb (\<lambda>q. q = take_bit h w) (lift_acost (3 *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  have S: "((1::'l word) << h) - 1 = mask h"
    unfolding shiftl_def push_bit_eq_mult mask_eq_exp_minus_1 by simp
  have B: "wcert_low h (w::'l word) \<le> SPECT
    (emb (\<lambda>q. q = take_bit h w) (lift_acost ((1+(1+1)) *m ?K)))"
    unfolding wcert_low_def
    apply (rule spec_assertK[OF W])
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(5)]], hypsubst)
    unfolding S take_bit_eq_mask
    by (rule specc2_K[OF Kcert_trim_parts(6)])
  have e: "1+(1+1) = (3::nat)" by simp
  show ?thesis by (rule B[unfolded e])
qed

lemma wcert_word_low_int:
  "take_bit h (word_of_int x :: 'l::len2 word) = word_of_int (take_bit h x)"
  by (simp add: of_int_take_bit)

lemma wcert_int_low_word:
  assumes "h < LENGTH('l::len2)"
  shows "sint (take_bit h (word_of_int x :: 'l word)) = take_bit h x"
proof -
  have U: "(2::int)^h \<le> 2^(LENGTH('l)-1)" using assms by (intro power_increasing) simp_all
  have C: "take_bit h x < (2::int)^h" by (rule take_bit_int_less_exp)
  have L: "0 \<le> take_bit h x" by (rule take_bit_nonnegative)
  have L': "- ((2::int)^(LENGTH('l)-1)) \<le> take_bit h x"
    by (rule order_trans[OF _ L]) simp
  have A: "signed_take_bit (LENGTH('l)-1) (take_bit h x) = take_bit h x"
    by (rule signed_take_bit_int_eq_self[OF L' less_le_trans[OF C U]])
  show ?thesis unfolding wcert_word_low_int signed_of_int of_int_eq_id id_apply
    using A by (simp only: One_nat_def)
qed

lemma wcert_trim_guard_spec:
  assumes W: "h < LENGTH('l::len2)"
  shows "wcert_trim_guard (word_of_int x :: 'l word) h \<le>
       SPECT [(take_bit h x \<noteq> 0) \<mapsto> lift_acost (4 *m Kcert_trim)]"
proof -
  let ?K = Kcert_trim
  have eq: "(take_bit h (word_of_int x :: 'l word) = 0) = (take_bit h x = 0)"
    using wcert_int_low_word[OF W, of x] by (metis of_int_0 sint_0 wcert_word_low_int)
  have S: "wcert_trim_guard (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>r. r = (take_bit h x \<noteq> 0)) (lift_acost ((3+1) *m ?K)))"
    unfolding wcert_trim_guard_def
    apply (rule spec_bindK[OF wcert_low_spec[OF W]], hypsubst)
    apply (rule spec_postK[OF specc2_K[OF Kcert_trim_parts(7)]])
    by (simp only: op_neq_def eq)
  have e: "3+1 = (4::nat)" by simp
  show ?thesis unfolding SPECT_single_emb' by (rule S[unfolded e])
qed

lemma wcert_trim_step_spec:
  assumes H: "0 < h"
  shows "wcert_trim_step h \<le> SPECT
     (emb (\<lambda>q. q = h-1) (lift_acost (1 *m Kcert_trim)))"
  unfolding wcert_trim_step_def
  by (rule spec_assertK[OF H], rule specc2_K[OF Kcert_trim_parts(5)])

lemma wcert_trim_word_spec:
  fixes x :: int
  assumes W: "h < LENGTH('l::len2)"
  defines "b \<equiv> fst (trim_bits h x)"
  shows "wcert_trim_word (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost ((7 * (h-b) + 6) *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  let ?D = "4 *m ?K"
  let ?J = "cost ''if'' 1"
  let ?A = "cost ''call'' 1"
  let ?g = "\<lambda>i. take_bit i x \<noteq> 0"
  let ?I = "\<lambda>i. b \<le> i \<and> i \<le> h"
  let ?E = "\<lambda>i. (7 * (i-b)) *m ?K"
  have S: "b \<le> h" "\<forall>i. i \<le> b \<longleftrightarrow> i \<le> h \<and> (2::int)^i dvd x"
    using trim_bits_spec[OF prod.collapse[symmetric], of h x] by (simp_all add: b_def)
  have R: "wcert_trim_word (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>q. ?I q \<and> \<not>?g q) (lift_acost (?E h + (?D + ?J + ?A))))"
    unfolding wcert_trim_word_def
  proof (rule while_rule[where I="?I" and g="?g" and E="?E" and B="\<lambda>_. 1 *m ?K" and Cc="?D"])
    show "?I h" using S(1) by simp
    show "wfR2 (?E i)" for i by (rule wfR2_costmult[OF wfR2_Kcert_trim])
    fix i assume I: "?I i"
    have i: "i < LENGTH('l)" using I W by simp
    show "wcert_trim_guard (word_of_int x :: 'l word) i \<le> SPECT [?g i \<mapsto> lift_acost ?D]"
      by (rule wcert_trim_guard_spec[OF i])
  next
    fix i assume I: "?I i" and G: "?g i"
    have p: "b < i"
    proof (rule ccontr)
      assume "\<not>b<i"
      then have ib: "i \<le> b" by simp
      have dv: "(2::int)^i dvd x" using iffD1[OF S(2)[rule_format, of i] ib] by blast
      have "take_bit i x = 0" using dv by (simp only: take_bit_eq_0_iff)
      then show False using G by contradiction
    qed
    then have p0: "0 < i" by simp
    have I': "?I (i-1)" using I p by presburger
    have E': "?E i = ?E (i-1) + 7 *m ?K"
    proof -
      have e: "7 * (i-b) = 7 * (i-1-b) + 7" using p by presburger
      show ?thesis unfolding e costmult_add_left ..
    qed
    have e: "4+1+1+1 = (7::nat)" by simp
    have B: "(4 *m ?K + 1 *m ?K) + ?J + ?A \<le>
                (4 *m ?K + 1 *m ?K) + (1 *m ?K) + (1 *m ?K)"
      unfolding costmult_one
      by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kcert_trim_parts(1)] Kcert_trim_parts(2)])
    have B': "(4 *m ?K + 1 *m ?K) + ?J + ?A \<le> 7 *m ?K"
    proof -
      note B
      also have "(4 *m ?K + 1 *m ?K) + (1 *m ?K) + (1 *m ?K) = (4+1+1+1) *m ?K"
        by (simp only: costmult_add_left)
      also have "(4+1+1+1) *m ?K = 7 *m ?K" unfolding e ..
      finally show ?thesis .
    qed
    have BB: "?E (i-1) + (?D + 1 *m ?K + ?J + ?A) \<le> ?E i"
      unfolding E' by (rule acost_add_mono_nat[OF acost_le_refl B'])
    show "wcert_trim_step i \<le>
       SPECT (emb (\<lambda>r. ?I r \<and> ?E r + (?D + 1 *m ?K + ?J + ?A) \<le> ?E i)
           (lift_acost (1 *m ?K)))"
      apply (rule spec_postK[OF wcert_trim_step_spec[OF p0]])
      using I' BB by auto
  qed
  have E: "wcert_trim_word (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost (?E h + (?D + ?J + ?A))))"
  proof (rule spec_postK[OF R])
    fix q assume Q: "?I q \<and> \<not>?g q"
    have dv: "(2::int)^q dvd x" using Q by (simp only: not_not take_bit_eq_0_iff)
    have bq: "b\<le>q" and qh: "q\<le>h" using Q by blast+
    show "q=b" by (rule antisym[OF iffD2[OF S(2)[rule_format, of q] conjI[OF qh dv]] bq])
  qed
  have B: "(4 *m ?K) + ?J + ?A \<le> (4 *m ?K) + (1 *m ?K) + (1 *m ?K)"
    unfolding costmult_one
    by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kcert_trim_parts(1)] Kcert_trim_parts(2)])
  have e: "4+1+1 = (6::nat)" by simp
  have B': "(4 *m ?K) + ?J + ?A \<le> 6 *m ?K"
  proof -
    note B
    also have "(4 *m ?K) + (1 *m ?K) + (1 *m ?K) = (4+1+1) *m ?K"
      by (simp only: costmult_add_left)
    also have "(4+1+1) *m ?K = 6 *m ?K" unfolding e ..
    finally show ?thesis .
  qed
  show ?thesis unfolding costmult_add_left
    by (rule spec_weaken[OF E acost_add_mono_nat[OF acost_le_refl B']])
qed

lemma wcert_trim_spec:
  fixes z a c :: int
  assumes W: "h < LENGTH('l::len2)"
  defines "b \<equiv> fst (trim_bits h (z+a-c))"
  shows "wcert_trim TYPE('l) h z a c \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost ((7 * (h-b) + 8) *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  let ?z = "word_of_int z :: 'l word"
  let ?a = "word_of_int a :: 'l word"
  let ?c = "word_of_int c :: 'l word"
  have R: "wcert_trim_word ((?z+?a)-?c) h \<le> SPECT
      (emb (\<lambda>q. q=b) (lift_acost ((7 * (h-b) + 6) *m ?K)))"
    using wcert_trim_word_spec[OF W, of "z+a-c"] unfolding b_def by simp
  have X: "wcert_trim TYPE('l) h z a c \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost ((1+(1+(7 * (h-b)+6))) *m ?K)))"
    unfolding wcert_trim_def wcert_bits_def nres_bind_left_identity
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(5)]], hypsubst)
    by (rule R)
  have eq: "1+(1+(7 * (h-b)+6)) = 7 * (h-b)+8" by presburger
  show ?thesis by (rule X[unfolded eq])
qed

lemma wcert_residue_spec:
  assumes W: "b < LENGTH('l::len2)"
  shows "wcert_residue TYPE('l) b z a \<le> SPECT
    (emb (\<lambda>q. q=take_bit b (z+a)) (lift_acost (4 *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  have E: "sint (take_bit b (word_of_int z + word_of_int a :: 'l word)) = take_bit b (z+a)"
    using wcert_int_low_word[OF W, of "z+a"] by simp
  have X: "wcert_residue TYPE('l) b z a \<le> SPECT
    (emb (\<lambda>q. q=take_bit b (z+a)) (lift_acost ((1+(3+0)) *m ?K)))"
    unfolding wcert_residue_def wcert_bits_def wcert_signed_def nres_bind_left_identity
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF wcert_low_spec[OF W]], hypsubst)
    by (rule spec_retK) (rule E)
  have eq: "(1+(3+0)) = (4::nat)" by simp
  show ?thesis by (rule X[unfolded eq])
qed

lemma wcert_trim_simr:
  assumes "h < LENGTH('l::len2)"
  shows "simr (=) (3 *m Kcert_trim) (ttrim h z a c 0) (wcert_trim TYPE('l) h z a c)"
  unfolding simr_def ttrim tick_simps costmult_assoc
  by (rule spec_moreK[OF wcert_trim_spec[OF assms]]) presburger

lemmas wcert_trim_llvm =
  llvm_costed_refinement[OF wcert_trim_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wcert_trim_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  wcert_trim_simr wcert_trim_llvm wcert_residue_spec wfR2_Kcert_trim

end
