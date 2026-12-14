section \<open>A light ending on the live remainder\<close>
theory Local_Light_W
  imports Local_Center_W
begin

definition wlight_end :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow>
     nat list \<Rightarrow> nat list \<Rightarrow> vworkspace \<Rightarrow> (middle_work,ecost) nrest" where
  "wlight_end TY Ps np d ua pa qa Y = doN {
     R1 \<leftarrow> wbfilt TY Ps np ua;
     R2 \<leftarrow> wbfilt TY Ps np ua;
     ks \<leftarrow> mop_oarray_new 1;
     os \<leftarrow> mop_oarray_new 1;
     ks \<leftarrow> mop_oarray_upd ks 0 (R1,d);
     os \<leftarrow> mop_oarray_upd os 0 (1,R2);
     RETURN (0,(ks,os),pa,qa,Y) }"

sepref_register "wlight_end TYPE('l::len2)"

sepref_def wlight_end_impl is "uncurry6 (PR_CONST (wlight_end TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a
      (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a middle_work_assn TYPE('l)"
  unfolding PR_CONST_def wlight_end_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context local_grid_ram
begin

theorem wlight_end_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and ua: "mask_ok P ua" "marked ua=R"
    and scratch: "zeroed pa" "zeroed qa" and ok: "vq_local m t X"
  shows "wlight_end TYPE('l) Ps (length Ps) d ua pa qa X \<le>
     piece_cost (middle_post R None t) (middle_charge (length Ps) (G.vol P))"
proof -
  note f = piece_fit[OF P Ps]
  have v: "\<forall>v\<in>set Ps. v < length ua" using f(2) Ps(2) ua by (auto simp: mask_ok_def)
  note ps = filtered_mask[OF Ps f(2) ua(1), unfolded ua(2)]
  note filt = wbfilt_spec[OF refl f(3) v f(4) Kpiece_ops(15,2,8)]
  note alloc = spec_weaken[OF oarray_new_spec narray_new_K[OF Kpiece_ops(10)]]
  have dst: "0 < length (replicate 1 None)" "replicate 1 None ! 0 = None" by simp_all
  show ?thesis unfolding wlight_end_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF filt], hypsubst)+
     apply (rule spec_bindK[OF alloc], hypsubst)+
     apply (rule spec_bindK[OF upd_K[OF dst Kpiece_ops(7)]], hypsubst)+
     apply (rule spec_retK[where n=0])
     using ok apply (simp add: middle_post_def scratch ps_canonical[OF ps])
    unfolding distrib_left by linarith
qed

lemmas wlight_end_llvm =
  llvm_costed_refinement[OF wlight_end_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wlight_end_spec]

end

end
