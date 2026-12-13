section \<open>Restoring the region for a heavy ending\<close>
theory Local_Center_W
  imports Local_Words
begin

text \<open>The collection can remove vertices before it discovers a
  centre. Restore the entire mask before the two full searches. The
  final node uses the local grid for all its round counts.\<close>

definition wrecenter :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> grid_config \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> vworkspace
    \<Rightarrow> (wsized_node \<times> bool list \<times> nat list \<times> nat list \<times> vworkspace,ecost) nrest" where
  "wrecenter TY D widths0 cfg f g heavy d Ps np T s ua pa qa Y =
   (case widths0 of (_,n,hs,bw) \<Rightarrow> doN {
      u \<leftarrow> wmark TY Ps np True ua;
      ((ks,_,_,os,_,_),pa,qa,Z) \<leftarrow>
        wvheavy TY cfg f g heavy d Ps np T u s pa qa Y;
      ASSERT (5 < max_snat LENGTH('l) \<and> 128 < max_snat LENGTH('l) \<and> 512 < max_snat LENGTH('l)
         \<and> 128*hs < max_snat LENGTH('l) \<and> 512*n < max_snat LENGTH('l));
      j \<leftarrow> wdivz D hs;
      ASSERT (j+1 < max_snat LENGTH('l));
      skin \<leftarrow> SPECc2 ''add'' (+) j 1;
      bi \<leftarrow> SPECc2 ''mul'' (*) 128 hs;
      bo \<leftarrow> SPECc2 ''mul'' (*) 512 n;
      RETURN ((3,5,ks,skin,bi,os,bw,bo),u,pa,qa,Z) })"

sepref_register "wrecenter TYPE('l::len2)"
sepref_def wrecenter_impl is "uncurry14 (PR_CONST (wrecenter TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a
     (vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
     (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (array_assn bool1_assn)\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a
     (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a array_assn bool1_assn
     \<times>\<^sub>a wgs_nat TYPE('l) \<times>\<^sub>a wgs_nat TYPE('l) \<times>\<^sub>a vworkspace_assn TYPE('l)"
  unfolding PR_CONST_def wrecenter_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context local_grid_ram
begin

definition center_post where
  "center_post P Ps t result \<longleftrightarrow> (case result of (nd,u,pa,qa,Z) \<Rightarrow>
     sized_node Ps (single_node P) nd \<and> mask_ok P u \<and> zeroed pa \<and> zeroed qa \<and> vq_local m (t+2) Z)"

lemma center_words:
  assumes hit: "cap_collection P = Some (Band_Center s)"
    and z: "zeroed pa" "zeroed qa"
    and run: "heavy_post P Ps s pa qa t ((ks,skin,bi,os,bw,bo),a,bx,Z)"
    and mask: "mask_ok P u"
  shows "center_post P Ps t ((3,5,ks,cap_skin,128*cap_shells,os,cap_peel,512*Gr.N0),u,a,bx,Z)"
proof -
  let ?nd = "(ks,cap_skin,128*cap_shells,os,cap_peel,512*Gr.N0)"
  note R = run[unfolded heavy_post_def prod.case]
  have full: "wnode_full ?nd" using conjunct1[OF R] by (simp add: wnode_full_def)
  have so: "nsorted (wnab Ps ?nd)" using conjunct1[OF conjunct2[OF conjunct2[OF R]]]
    by (simp add: nsorted_def wnab_def)
  have node: "nabs (wnab Ps ?nd) = single_node P"
    using conjunct1[OF conjunct2[OF R]] unfolding single_node_def cap_center_plan(1)[OF hit] Inner.thin_at_def
      deep_band_node_def wnab_def nabs_def prod.case rnode.case by (simp only: band_node.inject; blast)
  have counts: "length (node_kids (single_node P)) = 3" "length (node_outer (single_node P)) = 5"
    by (simp_all add: single_node_def cap_center_plan(1)[OF hit] Inner.thin_plan_def deep_band_node_def)
  show ?thesis unfolding center_post_def sized_node_def prod.case counts
    using full so node mask z R by blast
qed

theorem wrecenter_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and hit: "cap_collection P = Some (Band_Center s)"
    and s: "s \<in> P" and large: "divider.large_balls P s"
    and ua: "mask_ok P ua" and scratch: "zeroed pa" "zeroed qa"
    and epoch: "t+2 < max_snat LENGTH('l)" and ok: "vq_local m t X"
  shows "wrecenter TYPE('l) D (grid_words D Gr.G0 Gr.N0) side_params (side_row True) (side_row False) heavy_grid d Ps (length Ps)
    (G.vol P) s ua pa qa X \<le> piece_cost (center_post P Ps t)
      (3*length Ps+1+(7800*(G.vol P+1)+(1+(1+(1+(1+0))))) )"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?u = "fold (\<lambda>v a. a[v:=True]) Ps ua"
  note f = piece_fit[OF P Ps]
  have mem: "set Ps \<subseteq> {..<length ua}" using f(2) Ps(2) ua unfolding mask_ok_def by simp
  note mark = piece_mark[OF f(3) mem, of True]
  note v = mask_mark[OF f(2) Ps(2) ua]
  have mask: "mask_ok P ?u" by (simp only: mask_ok_def v(1,2) subset_refl simp_thms)
  note heavy = wvheavy_spec[OF P Ps s large v(1,2) scratch epoch ok]
  note run = spec_weaken[OF heavy costmult_mono_right[OF Kpiece_parts(2)]]
  have fit: "5 < ?M \<and> 128 < ?M \<and> 512 < ?M \<and> 128*cap_shells < ?M \<and> 512*Gr.N0 < ?M"
    using f(6-9) by arith
  note dv = spec_oneK[OF wdivz_spec Kpiece_ops(14)]
  note add = specc2_K[OF Kpiece_ops(4)]
  note mul = specc2_K[OF Kpiece_ops(6)]
  show ?thesis unfolding wrecenter_def prod.case
    apply (rule spec_bindK[OF mark], hypsubst)
    apply (rule spec_bindK[OF run])
    subgoal premises h for _ x
    proof -
      obtain nd a bx Z where x: "x=(nd,a,bx,Z)" by (cases x)
      obtain ks skin bi os bw bo where nd: "nd=(ks,skin,bi,os,bw,bo)" by (cases nd)
      have hx: "heavy_post P Ps s pa qa t ((ks,skin,bi,os,bw,bo),a,bx,Z)" using h unfolding x nd by simp
      show ?thesis unfolding x nd prod.case
        apply (rule spec_assertK[OF fit])
        apply (rule spec_bindK[OF dv], hypsubst)
        apply (rule spec_assertK[OF f(10)])
        apply (rule spec_bindK[OF add], hypsubst)
        apply (rule spec_bindK[OF mul], hypsubst)
        apply (rule spec_bindK[OF mul], hypsubst)
        apply (rule spec_retK)
        by (simp only: cap_width(2)[symmetric] add_0_right add_0_left add_Suc_right One_nat_def
          center_words[OF hit scratch hx mask])
    qed
    done
qed

lemmas wrecenter_llvm =
  llvm_costed_refinement[OF wrecenter_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wrecenter_spec]

end
end
