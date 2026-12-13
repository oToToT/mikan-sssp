section \<open>Word operations on the integer set\<close>
theory Veb_Address_W
  imports "Mikan_Batch_Gridwords.Separate_Grids_W" "Mikan_Batch_Veb.Aligned_Queue"
begin

hide_const (open) Correctness.cost

text \<open>We charge each operation a multiple of a single cost vector.
  The coefficient counts instructions along a path, including calls.
  A node needs no pointers. All offsets refer to the original array.\<close>

definition Kveb :: "(char list,nat) acost" where
  "Kveb = cost ''icmp_eq'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''add'' 1 +
     cost ''sub'' 1 + cost ''mul'' 1 + cost ''udiv'' 1 + cost ''shl'' 1 +
     cost ''or'' 1 + cost ''icmp_slt'' 1 + cost ''call'' 1 + mop_array_nth_cost +
     mop_array_upd_cost + cost ''xor'' 1"

lemma wfR2_Kveb: "wfR2 Kveb" by (simp add: Kveb_def)

lemma Kveb_ops:
  "cost ''icmp_eq'' 1 \<le> Kveb" "cost ''and'' 1 \<le> Kveb" "cost ''if'' 1 \<le> Kveb"
  "cost ''add'' 1 \<le> Kveb" "cost ''sub'' 1 \<le> Kveb" "cost ''mul'' 1 \<le> Kveb"
  "cost ''udiv'' 1 \<le> Kveb" "cost ''shl'' 1 \<le> Kveb" "cost ''or'' 1 \<le> Kveb"
  "cost ''icmp_slt'' 1 \<le> Kveb" "cost ''call'' 1 \<le> Kveb" "mop_array_nth_cost \<le> Kveb"
  "mop_array_upd_cost \<le> Kveb" "cost ''xor'' 1 \<le> Kveb"
  unfolding Kveb_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemmas vcmp = specc2_K[OF Kveb_ops(1)]
lemmas vadd = specc2_K[OF Kveb_ops(4)]
lemmas vsub = specc2_K[OF Kveb_ops(5)]
lemmas vmul = specc2_K[OF Kveb_ops(6)]
lemmas vdiv = specc2_K[OF Kveb_ops(7)]
lemmas vif = mif_K[OF _ _ Kveb_ops(3)]
lemmas vnth = nth_K[OF _ Kveb_ops(12)]
lemmas vstore = spec_oneK[OF array_upd_spec Kveb_ops(13)]

abbreviation "vcost x n \<equiv> SPECT (emb (\<lambda>r. r = x) (lift_acost (n *m Kveb)))"

lemma vrep_addr:
  assumes rep: "vrep z p w S a"
  shows "p < length a" "w = 1 \<Longrightarrow> p+1 < length a"
  using vrep_data(3)[OF rep] vspace_pos[OF vrep_data(1)[OF rep]] by (simp only: vspace_one; arith)+

definition wveb_first :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat,ecost) nrest" where
  "wveb_first TY z p w a = doN {
     x \<leftarrow> mop_array_nth a p;
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) x z;
     look \<leftarrow> SPECc2 ''and'' (\<and>) one empty;
     MIf look (doN {
       ASSERT (p+1 < max_snat LENGTH('l));
       q \<leftarrow> SPECc2 ''add'' (+) p 1;
       mop_array_nth a q }) (RETURN x) }"

sepref_register "wveb_first TYPE('l::len2)"
sepref_def wveb_first_impl is "uncurry3 (PR_CONST (wveb_first TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_first_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_first_spec:
  assumes rep: "vrep z p w S a" and fit: "length a < max_snat LENGTH('l::len2)"
  shows "wveb_first TYPE('l) z p w a \<le> vcost (vfirst z p w a) 7"
  unfolding wveb_first_def vfirst_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF vnth[OF vrep_addr(1)[OF rep]]], hypsubst)
   apply (rule spec_bindK[OF vcmp], hypsubst)+
   apply (rule spec_bindK[OF specc2_K[OF Kveb_ops(2)]], hypsubst)
   apply (rule vif[where n="1+1"])
    apply (rule spec_assertK, use vrep_addr(2)[OF rep] fit in fastforce)
    apply (rule spec_bindK[OF vadd], hypsubst)
    apply (rule spec_postK[OF vnth])
     apply (use vrep_addr(2)[OF rep] in fastforce)
    apply simp
   apply (rule spec_retK, auto)
  done

definition wveb_slot :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wveb_slot TY p w x = doN {
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     MIf one (doN { ASSERT (p+x < max_snat LENGTH('l)); SPECc2 ''add'' (+) p x })
       (RETURN p) }"

sepref_register "wveb_slot TYPE('l::len2)"
sepref_def wveb_slot_impl is "uncurry2 (PR_CONST (wveb_slot TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_slot_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_slot_spec:
  assumes rep: "vrep z p w S a" and fit: "length a < max_snat LENGTH('l::len2)" and x: "x < 2^w"
  shows "wveb_slot TYPE('l) p w x \<le> vcost (vslot p w x) 3"
proof -
  have index: "vslot p w x < length a"
    by (rule less_le_trans[OF vslot_safe(2)[OF x vrep_data(1)[OF rep]] vrep_data(3)[OF rep]])
  show ?thesis unfolding wveb_slot_def vslot_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule vif[where n=1])
      apply (rule spec_assertK, use less_trans[OF index fit] in \<open>simp add: vslot_def\<close>)
      apply (rule spec_postK[OF vadd], simp)
     apply (rule spec_retK, simp)
    by simp
qed

lemmas wveb_first_llvm =
  llvm_costed_refinement[OF wveb_first_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wveb_first_spec]

subsection \<open>Computing subuniverse sizes and addresses\<close>

abbreviation "vfits TY z a \<equiv>
  length a < max_snat (len_of TY) \<and> 3 * z < max_snat (len_of TY) \<and> 4 < max_snat (len_of TY)"

definition wveb_bits :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wveb_bits TY w = doN {
     ASSERT (2 < max_snat LENGTH('l));
     lo \<leftarrow> SPECc2 ''udiv'' (div) w 2;
     ASSERT (lo \<le> w);
     hi \<leftarrow> SPECc2 ''sub'' (-) w lo;
     RETURN (lo,hi) }"

sepref_register "wveb_bits TYPE('l::len2)"
sepref_def wveb_bits_impl is "(PR_CONST (wveb_bits TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_bits_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_bits_spec:
  assumes fit: "4 < max_snat LENGTH('l::len2)"
  shows "wveb_bits TYPE('l) w \<le> vcost (vlo w,vhi w) 2"
  unfolding wveb_bits_def
  apply (rule spec_moreK)
   apply (rule spec_assertK, use fit in arith)
   apply (rule spec_bindK[OF vdiv], hypsubst)
   apply (rule spec_assertK, simp)
   apply (rule spec_bindK[OF vsub], hypsubst)
   apply (rule spec_retK[where n=0], rule refl)
  by simp

lemma wveb_pow_spec:
  assumes fit: "2^w < max_snat LENGTH('l::len2)"
  shows "wpub_pow2 TYPE('l) w \<le> vcost (2^w) 1"
proof -
  have s: "w < LENGTH('l)" using fit unfolding max_snat_def by simp
  show ?thesis unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF s fit])
    using specc2_K[OF Kveb_ops(8), of "(<<)" "1::nat" w] by (simp only: wpub_shift_one)
qed

definition wveb_space :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wveb_space TY w = doN {
     r \<leftarrow> wpub_pow2 TY w;
     ASSERT (3 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 3*r < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''mul'' (*) 3 r;
     ASSERT (4 \<le> n);
     SPECc2 ''sub'' (-) n 4 }"

sepref_register "wveb_space TYPE('l::len2)"
sepref_def wveb_space_impl is "(PR_CONST (wveb_space TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_space_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_space_spec:
  assumes w: "0 < w" and z: "2^w \<le> z" and fit: "vfits TYPE('l::len2) z a"
  shows "wveb_space TYPE('l) w \<le> vcost (vspace w) 3"
proof -
  have pow: "2^w < max_snat LENGTH('l)" using z fit by linarith
  show ?thesis unfolding wveb_space_def vspace_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_pow_spec[OF pow]], hypsubst)
     apply (rule spec_assertK, use fit z in linarith)
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_assertK, use vspace_eq[OF w] in linarith)
     apply (rule vsub)
    by simp
qed

definition wveb_child :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wveb_child TY p hi lo i = doN {
     s \<leftarrow> wveb_space TY hi;
     t \<leftarrow> wveb_space TY lo;
     ASSERT (p+s < max_snat LENGTH('l) \<and> p+s+1 < max_snat LENGTH('l) \<and>
       i*t < max_snat LENGTH('l) \<and> p+s+1+i*t < max_snat LENGTH('l));
     u \<leftarrow> SPECc2 ''add'' (+) p s;
     v \<leftarrow> SPECc2 ''add'' (+) u 1;
     r \<leftarrow> SPECc2 ''mul'' (*) i t;
     SPECc2 ''add'' (+) v r }"

sepref_register "wveb_child TYPE('l::len2)"
sepref_def wveb_child_impl is "uncurry3 (PR_CONST (wveb_child TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_child_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wveb_child_spec:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and w: "1 < w" and i: "i < vcount w"
  shows "wveb_child TYPE('l) p (vhi w) (vlo w) i \<le> vcost (vchild p w i) 10"
proof -
  note big = vrep_big[OF rep w]
  note hi = wveb_space_spec[OF vbits(2)[OF w] vrep_data(2)[OF big(2)] fit]
  note lo = wveb_space_spec[OF vbits(1)[OF w] vrep_data(2)[OF big(3)[OF i]] fit]
  have bound: "p + vspace (vhi w) + 1 + i * vspace (vlo w) < max_snat LENGTH('l)"
    using vchild_inside[OF w i, where p=p] vrep_data(3)[OF rep] fit unfolding vchild_def by arith
  show ?thesis unfolding wveb_child_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF hi], hypsubst)
     apply (rule spec_bindK[OF lo], hypsubst)
     apply (rule spec_assertK, use bound in arith)
     apply (rule spec_bindK[OF vadd], hypsubst)+
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_postK[OF vadd], simp add: vchild_def)
    by simp
qed

subsection \<open>Splitting keys on words\<close>

definition wveb_order :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wveb_order TY x y = doN {
     less \<leftarrow> SPECc2 ''icmp_slt'' (<) x y;
     MIf less (RETURN (x,y)) (RETURN (y,x)) }"

sepref_register "wveb_order TYPE('l::len2)"
sepref_def wveb_order_impl is "uncurry (PR_CONST (wveb_order TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_order_def
  by sepref_solver

lemma wveb_order_spec:
  "wveb_order TYPE('l::len2) x y \<le> vcost (min x y,max x y) 2"
  unfolding wveb_order_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF specc2_K[OF Kveb_ops(10)]], hypsubst)
   apply (rule vif[where n=0])
    apply (rule spec_retK, simp add: min_def max_def)
   apply (rule spec_retK, simp add: min_def max_def)
  by simp

definition wveb_parts :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wveb_parts TY lo y = doN {
     d \<leftarrow> wpub_pow2 TY lo;
     ASSERT (d \<noteq> 0);
     i \<leftarrow> SPECc2 ''udiv'' (div) y d;
     ASSERT (i*d < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''mul'' (*) i d;
     ASSERT (t \<le> y);
     j \<leftarrow> SPECc2 ''sub'' (-) y t;
     RETURN (i,j) }"

sepref_register "wveb_parts TYPE('l::len2)"
sepref_def wveb_parts_impl is "uncurry (PR_CONST (wveb_parts TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wveb_parts_def
  by sepref_solver

lemma wveb_parts_spec:
  assumes d: "2^lo < max_snat LENGTH('l::len2)" and y: "y < max_snat LENGTH('l)"
  shows "wveb_parts TYPE('l) lo y \<le> vcost (y div 2^lo,y mod 2^lo) 4"
proof -
  have e: "y div 2^lo * 2^lo + y mod 2^lo = y" by (rule div_mult_mod_eq)
  show ?thesis unfolding wveb_parts_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wveb_pow_spec[OF d]], hypsubst)
     apply (rule spec_assertK, simp)
     apply (rule spec_bindK[OF vdiv], hypsubst)
     apply (rule spec_assertK, use e y in linarith)
     apply (rule spec_bindK[OF vmul], hypsubst)
     apply (rule spec_assertK, use e in linarith)
     apply (rule spec_bindK[OF vsub], hypsubst)
     apply (rule spec_retK[where n=0], use e in \<open>simp only: prod.inject; arith\<close>)
    by simp
qed

subsection \<open>Testing whether a cluster has only one key\<close>

definition wveb_alone :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (bool,ecost) nrest" where
  "wveb_alone TY z p w x a = doN {
     one \<leftarrow> SPECc2 ''icmp_eq'' (=) w 1;
     MIf one (doN {
        ASSERT (x \<le> 1 \<and> p+(1-x) < max_snat LENGTH('l));
        y \<leftarrow> SPECc2 ''sub'' (-) 1 x;
        q \<leftarrow> SPECc2 ''add'' (+) p y;
        b \<leftarrow> mop_array_nth a q;
        SPECc2 ''icmp_eq'' (=) b z }) (doN {
        (lo,hi) \<leftarrow> wveb_bits TY w;
        ASSERT (p+1 < max_snat LENGTH('l));
        q \<leftarrow> SPECc2 ''add'' (+) p 1;
        b \<leftarrow> wveb_first TY z q hi a;
        SPECc2 ''icmp_eq'' (=) b z }) }"

sepref_register "wveb_alone TYPE('l::len2)"
sepref_def wveb_alone_impl is "uncurry4 (PR_CONST (wveb_alone TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wveb_alone_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma vrep_succ:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and w: "1 < w"
  shows "p+1 < max_snat LENGTH('l)"
  using vrep_addr(1)[OF vrep_big(2)[OF rep w]] fit by arith

lemma wveb_alone_spec:
  assumes rep: "vrep z p w S a" and fit: "vfits TYPE('l::len2) z a" and x: "x < 2^w"
  shows "wveb_alone TYPE('l) z p w x a \<le> vcost (valone z p w x a) 13"
proof -
  have succ: "p+1 = Suc p" by simp
  have four: "4 < max_snat LENGTH('l)" using fit by blast
  have idx: "p+(1-x) < length a" if "w=1" using vrep_addr(2)[OF rep that] by arith
  have le: "x \<le> 1" if "w=1" using x that by (simp; arith)
  have big: "1 < w" if "w\<noteq>1" using vrep_data(1)[OF rep] that by arith
  show ?thesis unfolding wveb_alone_def valone_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule vif[where n=11])
      apply (rule spec_moreK)
       apply (rule spec_assertK, use fit le idx in fastforce)
       apply (rule spec_bindK[OF vsub], hypsubst)
       apply (rule spec_bindK[OF vadd], hypsubst)
       apply (rule spec_bindK[OF vnth[OF idx]], assumption, hypsubst)
       apply (rule spec_postK[OF vcmp], simp)
      apply simp
     apply (rule spec_moreK)
      apply (rule spec_bindK[OF wveb_bits_spec[OF four]], hypsubst, simp only: prod.case)
      apply (rule spec_assertK, rule vrep_succ[OF rep fit big], assumption)
      apply (rule spec_bindK[OF vadd], hypsubst, simp only: succ)
      apply (rule spec_bindK[OF wveb_first_spec[OF vrep_big(2)[OF rep big] conjunct1[OF fit]]], assumption, hypsubst)
      apply (rule spec_postK[OF vcmp], simp)
     apply simp
    by simp
qed

end
