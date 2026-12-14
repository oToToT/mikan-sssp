section \<open>Packing a local chain around its light or heavy center\<close>
theory Chain_Pack_W
  imports Chain_Gap_W
begin

definition wchain_pack :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wide_slots \<Rightarrow>
    nat list option list \<Rightarrow> nat list option list \<Rightarrow> (nat \<times> nat \<times> wide_slots,ecost) nrest" where
  "wchain_pack TY d nl nr z mid lefts rights = doN {
     ASSERT (nl + nr < max_snat LENGTH('l) \<and> nl + nr + z < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''add'' (+) nl nr;
     m \<leftarrow> SPECc2 ''add'' (+) t z;
     ASSERT (m + 1 < max_snat LENGTH('l) \<and> 2 * m + 1 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     nk \<leftarrow> SPECc2 ''add'' (+) m 1;
     ks \<leftarrow> mop_oarray_new nk;
     p \<leftarrow> SPECc2 ''mul'' (*) 2 m;
     no \<leftarrow> SPECc2 ''add'' (+) p 1;
     os \<leftarrow> mop_oarray_new no;
     slots \<leftarrow> wscatter TY True m d nl lefts (ks,os);
     (ks,os) \<leftarrow> wscatter TY False m d nr rights slots;
     ASSERT (z+1 < max_snat LENGTH('l) \<and> 2*z+1 < max_snat LENGTH('l));
     a \<leftarrow> SPECc2 ''add'' (+) z 1;
     w \<leftarrow> SPECc2 ''mul'' (*) 2 z;
     b \<leftarrow> SPECc2 ''add'' (+) w 1;
     slots \<leftarrow> wmiddle TY nl a b mid (ks,os);
     RETURN (nk,no,slots) }"

sepref_register "wchain_pack TYPE('l::len2)"

abbreviation "packed_slots_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wide_slots_assn TY"

sepref_def wchain_pack_impl is "uncurry6 (PR_CONST (wchain_pack TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wide_slots_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d *\<^sub>a
      (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a packed_slots_assn TYPE('l)"
  unfolding PR_CONST_def wchain_pack_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "packed_result z ks os \<equiv>
    (z+1,2*z+1,map Some (child_table ks),map Some (core_table z os))"

context chain_sizes
begin

theorem chain_pack_bound:
  assumes fit: "3 * mixed_count + 3 < max_snat LENGTH('l::len2)"
  shows "wchain_pack TYPE('l) d (length ls) (length rs) z
    (map Some (child_table ks),map Some (core_table z os))
    (map Some (cut_lists ls)) (map Some (cut_lists rs)) \<le> SPECT
    (emb (\<lambda>x. x = packed_result mixed_count (mixed_children d) mixed_values)
      (lift_acost ((32*(mixed_count+1)) *m Kshape0)))"
proof -
  let ?l = "length ls" and ?r = "length rs"
  note K = Kshape0_parts
  have sizes: "?l+?r < max_snat LENGTH('l) \<and> mixed_count < max_snat LENGTH('l)"
    "mixed_count+1 < max_snat LENGTH('l) \<and> 2 * mixed_count+1 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)"
    "z+1 < max_snat LENGTH('l) \<and> 2*z+1 < max_snat LENGTH('l)" using fit by arith+
  have room: "?l + 0 \<le> mixed_count" "?r + ?l \<le> mixed_count" by arith+
  note left = wscatter_bound[OF room(1) chain_left_targets[where d=d] fit, unfolded if_True mult_zero_right filled_empty]
  note right = wscatter_bound[OF room(2) chain_right_targets[where d=d] fit, unfolded if_False mult_zero_right]
  note alloc = spec_weaken[OF oarray_new_spec narray_new_K[OF K(10)]]
  show ?thesis unfolding wchain_pack_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF sizes(1)])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_assertK[OF sizes(2)])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF left], hypsubst)
     apply (rule spec_bindK[OF right], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_assertK[OF sizes(3)])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF middle_bound[OF fit]], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by arith
qed

lemmas chain_pack_llvm =
  llvm_costed_refinement[OF wchain_pack_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] chain_pack_bound]

end

end
