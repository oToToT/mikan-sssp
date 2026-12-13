section \<open>Word operations on the integer set\<close>
theory Veb_Read_W
  imports "Mikan_Batch_LLVM.Batch_Grid_W" "Mikan_Batch_Veb.Veb_Delete"
begin

text \<open>We charge each operation a multiple of a single cost vector.
  The coefficient counts instructions along a path, including calls.
  A node needs no pointers. All offsets refer to the original array.\<close>

definition Kveb :: "(char list,nat) acost" where
  "Kveb = cost ''icmp_eq'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''add'' 1 +
     cost ''sub'' 1 + cost ''mul'' 1 + cost ''udiv'' 1 + cost ''shl'' 1 +
     cost ''or'' 1 + cost ''icmp_slt'' 1 + cost ''call'' 1 + mop_array_nth_cost +
     mop_array_upd_cost"

lemma wfR2_Kveb: "wfR2 Kveb" by (simp add: Kveb_def)

lemma Kveb_ops:
  "cost ''icmp_eq'' 1 \<le> Kveb" "cost ''and'' 1 \<le> Kveb" "cost ''if'' 1 \<le> Kveb"
  "cost ''add'' 1 \<le> Kveb" "cost ''sub'' 1 \<le> Kveb" "cost ''mul'' 1 \<le> Kveb"
  "cost ''udiv'' 1 \<le> Kveb" "cost ''shl'' 1 \<le> Kveb" "cost ''or'' 1 \<le> Kveb"
  "cost ''icmp_slt'' 1 \<le> Kveb" "cost ''call'' 1 \<le> Kveb" "mop_array_nth_cost \<le> Kveb"
  "mop_array_upd_cost \<le> Kveb"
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

end
