section \<open>A heavy ending on the live remainder\<close>
theory Local_Center_W
  imports Local_Words
begin

text \<open>Earlier cuts remain in the buffer. Filter the parent once, sum the
  surviving mass, and use the same live mask in both full searches.\<close>

type_synonym middle_work = "nat \<times> wide_slots \<times> nat list \<times> nat list \<times> vworkspace"
abbreviation "middle_work_assn TY \<equiv> wbcw TY \<times>\<^sub>a wide_slots_assn TY \<times>\<^sub>a
    wgs_nat TY \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a vworkspace_assn TY"

definition wpsum :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpsum TY cfg vs n = (case cfg of (_,_,_,mass,_) \<Rightarrow> wsum TY mass vs n)"

sepref_register "wpsum TYPE('l::len2)"
sepref_def wpsum_impl is "uncurry2 (PR_CONST (wpsum TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l)"
  unfolding PR_CONST_def wpsum_def
  by sepref_solver

definition wrecenter :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> grid_config \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> vworkspace
    \<Rightarrow> (middle_work,ecost) nrest" where
  "wrecenter TY cfg f g heavy d Ps np ua s pa qa Y = doN {
      vs \<leftarrow> wbfilt TY Ps np ua;
      (nr,rs) \<leftarrow> wvs_flat_take TY vs;
      T \<leftarrow> wpsum TY cfg rs nr;
      ((ks,_,_,os,_,_),a,bx,Z) \<leftarrow>
        wvheavy TY cfg f g heavy d rs nr T ua s pa qa Y;
      mop_free rs;
      ASSERT (2 < max_snat LENGTH('l));
      RETURN (2,(ks,os),a,bx,Z) }"

sepref_register "wrecenter TYPE('l::len2)"

sepref_def wrecenter_impl is "uncurry11 (PR_CONST (wrecenter TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
     (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a
     (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a middle_work_assn TYPE('l)"
  unfolding PR_CONST_def wrecenter_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context local_grid_ram
begin

definition middle_post where
  "middle_post R q t (y::middle_work) \<longleftrightarrow> (case y of (z,slots,a,bx,Z) \<Rightarrow>
    z=mid_z q \<and> slots=(map Some (child_table (mid_k R q)), map Some (core_table z (mid_o R q))) \<and>
    zeroed a \<and> zeroed bx \<and> vq_local m (t+z) Z)"

lemma heavy_slots:
  assumes z: "zeroed pa" "zeroed qa"
    and run: "heavy_post R Rs s pa qa t ((ka,skin,bi,oa,bw,bo),a,bx,Z)"
  shows "middle_post R (Some s) t (2,(ka,oa),a,bx,Z)"
proof -
  note facts = run[unfolded heavy_post_def prod.case]
  have full: "wnode_full (ka,skin,bi,oa,bw,bo)" and ord: "nsorted (wnab Rs (ka,skin,bi,oa,bw,bo))"
    and data: "nabs (wnab Rs (ka,skin,bi,oa,bw,bo)) = Inner.thin_at cap_peel R {s}"
    and rest: "zeroed a" "zeroed bx" "vq_local m (t+2) Z" using facts z by auto
  have fin: "finite R" using data by (simp add: nabs_def wnab_def Inner.thin_at_def deep_band_node_def; metis finite_set)
  have decode: "nabs (wnab Rs (ka,skin,bi,oa,bw,bo)) = Band_Node R (mid_k R (Some s)) B.ht
     (128*B.hS) (number_cores 0 (mid_o R (Some s))) cap_peel (512*Gr.H0)"
    by (simp only: data Inner.thin_at_def deep_band_node_def option.simps number_cores_exact)
  note eq = sizes_from_node[OF full ord decode middle_counts(2) pieces_finite[OF fin]]
  show ?thesis unfolding middle_post_def prod.case by (simp only: eq rest simp_thms; simp)
qed

abbreviation "middle_charge np M \<equiv> 4*np+5+7800*(M+1)"

theorem wrecenter_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and ua: "mask_ok P ua" "marked ua=R" and s: "s\<in>R" and large: "divider.large_balls R s"
    and scratch: "zeroed pa" "zeroed qa"
    and epoch: "t+2 < max_snat LENGTH('l)" and ok: "vq_local m t X"
  shows "wrecenter TYPE('l) side_params (side_row True) (side_row False) heavy_grid d Ps (length Ps)
    ua s pa qa X \<le> piece_cost (middle_post R (Some s) t) (middle_charge (length Ps) (G.vol P))"
proof -
  let ?vs = "filter ((!) ua) Ps"
  let ?n = "length ?vs"
  note f = piece_fit[OF P Ps]
  have r: "R\<subseteq>P" "length ua=N" using ua by (simp_all add: mask_ok_def)
  have sub: "R\<subseteq>V" using r P by blast
  have vol: "G.vol R \<le> G.vol P" by (rule G.vol_mono[OF r(1) P])
  have len: "?n \<le> length Ps" by (rule length_filter_le)
  have v: "\<forall>v\<in>set Ps. v < length ua" using f(2) Ps(2) r by auto
  note ps = filtered_mask[OF Ps f(2) ua(1), unfolded ua(2)]
  note filt = wbfilt_spec[OF refl f(3) v f(4) Kpiece_ops(15,2,8)]
  note copy = spec_weaken[OF wvs_flat_take_spec[OF le_less_trans[OF len f(3)]] costmult_mono_right[OF Kpiece_parts(4)]]
  note sum = piece_sum[OF sub ps]
  note heavy = wvheavy_spec[OF sub ps s large ua(2) r(2) scratch epoch ok]
  note run = spec_weaken[OF heavy costmult_mono_right[OF Kpiece_parts(2)]]
  have fit: "2 < max_snat LENGTH('l)" using f(6) by arith
  have amt: "length Ps+2+(?n+1+(2*?n+1+(7800*(G.vol R+1)+0))) \<le> middle_charge (length Ps) (G.vol P)"
    using vol len unfolding distrib_left by linarith
  show ?thesis unfolding wrecenter_def wpsum_def prod.case
    apply (rule spec_moreK[OF _ amt])
    apply (rule spec_bindK[OF filt], hypsubst)
    apply (rule spec_bindK[OF copy], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF sum], hypsubst)
    apply (rule spec_bindK[OF run])
    subgoal premises h for _ _ _ x
    proof -
      obtain nd a bx Z where x: "x=(nd,a,bx,Z)" by (cases x)
      obtain ka skin bi oa bw bo where nd: "nd=(ka,skin,bi,oa,bw,bo)" by (cases nd)
      have hx: "heavy_post R ?vs s pa qa t ((ka,skin,bi,oa,bw,bo),a,bx,Z)" using h unfolding x nd by simp
      show ?thesis unfolding x nd prod.case mop_free_def nres_bind_left_identity
        by (rule spec_assertK[OF fit], rule spec_retK, rule heavy_slots[OF scratch hx])
    qed
    done
qed

lemmas wrecenter_llvm =
  llvm_costed_refinement[OF wrecenter_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wrecenter_spec]

end

end
