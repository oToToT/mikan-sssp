section \<open>Two layouts from one pair of surviving traces\<close>
theory Thin_Pair_W
  imports Batch_Remaining_W
begin

type_synonym wresidual = "wsized_node \<times> wsized_node"
abbreviation "wresidual_assn TY \<equiv> wsized_node_assn TY \<times>\<^sub>a wsized_node_assn TY"
abbreviation "vacant_node \<equiv> (([],1,0,[],0,0) :: wnode)"
abbreviation "no_layout \<equiv> ((0,0,vacant_node) :: wsized_node)"
abbreviation "no_residual \<equiv> (no_layout,no_layout)"

text \<open>The narrow cut uses the same heights and thresholds. Its width
  denominator uses 384 times the wide grid width. The second pass
  takes ownership of both traces after the first one has read them.\<close>

definition wthin_pair :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> (wresidual \<times> nat list \<times> nat list,ecost) nrest" where
  "wthin_pair TY mass D d cfg Ps np T pts qts pa qa = (case cfg of (g,h,hs,w) \<Rightarrow> doN {
     ASSERT (512 < max_snat LENGTH('l) \<and> 384 < max_snat LENGTH('l) \<and> 5 < max_snat LENGTH('l)
        \<and> 384*g < max_snat LENGTH('l) \<and> 4*(384*g) < max_snat LENGTH('l)
        \<and> 512*(384*g) < max_snat LENGTH('l));
     k \<leftarrow> SPECc2 ''mul'' (*) 384 g;
     den \<leftarrow> SPECc2 ''mul'' (*) 4 k;
     bo \<leftarrow> SPECc2 ''mul'' (*) 512 k;
     rad \<leftarrow> wdivz D den;
     ((ks,t,bi,os,v,_),pa,qa) \<leftarrow> whsets TY mass D d g h hs rad Ps np T pts qts pa qa;
     (nd,pa,qa) \<leftarrow> wthin_end TY mass D d (g,h,hs,w) Ps np T pts qts pa qa;
     RETURN (((3,5,nd),(3,5,ks,t,bi,os,v,bo)),pa,qa) })"

sepref_register "wthin_pair TYPE('l::len2)"

sepref_def wthin_pair_impl is "uncurry10 (PR_CONST (wthin_pair TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a wresidual_assn TYPE('l) \<times>\<^sub>a array_assn (snat_assn' TYPE('l)) \<times>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wthin_pair_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "Kpair \<equiv> Kthin + Kshape0"
lemma wfR2_Kpair: "wfR2 Kpair" by (simp add: wfR2_Kthin wfR2_Kshape0 wfR2_Khs)

context nested_word_ram
begin

abbreviation "wide_heavy_grid \<equiv> grid_words D Gr.Go Gr.He"
abbreviation "narrow_node U S \<equiv> deep_band_node U (Wide.thin_plan U S)
   B.ht Wide.narrow_peel (128*B.hS) grid_narrow_rounds"

definition extra_layout where
  "extra_layout Ps U opt y \<longleftrightarrow> (case opt of None \<Rightarrow> y=no_layout
     | Some S \<Rightarrow> sized_layout Ps (narrow_node U S) y)"

definition residual_layout where
  "residual_layout Ps U opt nd x \<longleftrightarrow> sized_layout Ps nd (fst x) \<and> extra_layout Ps U opt (snd x)"

definition thin_pair_ok where
  "thin_pair_ok Ps U S pa qa x \<longleftrightarrow> (case x of (both,p,q) \<Rightarrow>
    residual_layout Ps U (Some S) (Wide.thin_node U S) both \<and> p=pa \<and> q=qa)"

lemma pair_width:
  "384*Gr.Go = Gr.G0*Gr.He" "Wide.narrow_peel \<le> Wide.peel"
proof -
  show "384*Gr.Go = Gr.G0*Gr.He" by (simp only: Gr.nested_widths(3) mult_ac)
  have g: "1 \<le> Gr.G0" by simp
  have h: "Gr.He \<le> Gr.G0*Gr.He" using mult_le_mono1[OF g, of "Gr.He"] by (simp only: mult_1_left)
  show "Wide.narrow_peel \<le> Wide.peel" unfolding narrow_ratio
    by (rule div_le_mono2[OF _ mult_le_mono2[OF h]]) simp
qed

lemma pair_fit:
  assumes U: "U \<subseteq> V"
  shows "512 < max_snat LENGTH('l) \<and> 384 < max_snat LENGTH('l) \<and> 5 < max_snat LENGTH('l)
        \<and> 384*Gr.Go < max_snat LENGTH('l) \<and> 4*(384*Gr.Go) < max_snat LENGTH('l)
        \<and> 512*(384*Gr.Go) < max_snat LENGTH('l)"
proof -
  have he: "384 \<le> Gr.He" by simp
  have low: "4*(384*Gr.Go) \<le> B.hS" unfolding Wide.length
    using mult_le_mono2[OF he, of "4*Gr.Go"] by (simp only: mult_ac)
  have pos: "1 \<le> Gr.Go" by simp
  show ?thesis using thin_parameters(3)[OF U bounds(1)] cube_fit(1)[OF word(1)] low pos by linarith
qed

lemma wide_slots_sized:
  assumes ok: "Wide.thin_result Ps U S pa qa (nd,p,q)"
  shows "sized_layout Ps (Wide.thin_node U S) (3,5,nd)" "p=pa" "q=qa"
proof -
  have hh: "wnode_full nd" "nabs (wnab Ps nd) = Wide.thin_node U S" "nsorted (wnab Ps nd)"
    using ok unfolding Wide.thin_result_at_def Wide.thin_at_end hab_def prod.case fst_conv by blast+
  show "sized_layout Ps (Wide.thin_node U S) (3,5,nd)" unfolding sized_node_def prod.case
    by (intro conjI hh; simp add: Wide.thin_node_def Wide.thin_plan_def deep_band_node_def)
  show "p=pa" "q=qa" using ok unfolding Wide.thin_result_at_def by simp_all
qed

lemma narrow_slots_sized:
  assumes ok: "Wide.thin_result_at Wide.narrow_peel Ps U S pa qa ((ks,t,bi,os,v,bo),p,q)"
  shows "sized_layout Ps (narrow_node U S) (3,5,ks,t,bi,os,v,grid_narrow_rounds)" "p=pa" "q=qa"
proof -
  let ?nd = "(ks,t,bi,os,v,grid_narrow_rounds)"
  note r = ok[unfolded Wide.thin_result_at_def hab_def prod.case fst_conv snd_conv]
  have hh: "wnode_full ?nd" "nabs (wnab Ps ?nd) = narrow_node U S" "nsorted (wnab Ps ?nd)"
    using r unfolding Wide.thin_at_def deep_band_node_def nabs_def nsorted_def wnab_def wnode_full_def
    by simp_all
  show "sized_layout Ps (narrow_node U S) (3,5,ks,t,bi,os,v,grid_narrow_rounds)" unfolding sized_node_def prod.case
    by (intro conjI hh; simp add: Wide.thin_plan_def deep_band_node_def)
  show "p=pa" "q=qa" using r by simp_all
qed

theorem thin_pair_bound:
  assumes U: "U \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=U"
    and big: "\<And>ori. G.vol U \<le> 8 * G.vol (set_ball U S ori D)"
    and tr: "thin_trace U S True (map hrec pts)" "thin_trace U S False (map hrec qts)"
    and scratch: "zeroed pa" "zeroed qa"
  shows "wthin_pair TYPE('l) mass D d wide_heavy_grid Ps (length Ps) (G.vol U) pts qts pa qa \<le>
    SPECT (emb (thin_pair_ok Ps U S pa qa) (lift_acost ((3*(316*G.vol U + 280)) *m Kpair)))"
proof -
  let ?a = "316*G.vol U + 280"
  have z: "length pa=N" "\<forall>v<N. pa!v=0" "length qa=N" "\<forall>v<N. qa!v=0"
    using scratch by (simp_all add: zeroed_def)
  note n = Wide.whsets_thin[OF pair_width(2) U Ps big tr mass_len z thin_parameters[OF U bounds(1)] word(1)]
  note w = wthin_wide_spec[OF U Ps big tr mass_len scratch bounds(1) word(1)]
  have k: "Kthin \<le> Kpair" by (rule acost_le_add_nat)
  note narrow = spec_weaken[OF n costmult_mono_right[OF k]]
  note wide = spec_weaken[OF w costmult_mono_right[OF k]]
  note mul = specc2_K[OF acost_le_add_left_trans[where y=Kthin, OF Kshape0_parts(6)]]
  note dv = spec_oneK[OF wdivz_spec acost_le_add_left_trans[where y=Kthin, OF Kshape0_parts(14)]]
  have price: "1+(1+(1+(1+(?a+(?a+0))))) \<le> 3*?a" by arith
  show ?thesis unfolding wthin_pair_def prod.case
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_assertK[OF pair_fit[OF U]])
    apply (rule spec_bindK[OF mul], hypsubst)+
    apply (rule spec_bindK[OF dv], hypsubst)
    apply (simp only: pair_width(1) narrow_ratio[symmetric] Wide.length[symmetric])
    apply (rule spec_bindK[OF narrow])
    subgoal premises hx for _ _ _ _ x
    proof -
      obtain nd p q where x: "x=(nd,p,q)" by (cases x)
      obtain ks t bi os v bo where nd: "nd=(ks,t,bi,os,v,bo)" by (cases nd)
      have h: "Wide.thin_result_at Wide.narrow_peel Ps U S pa qa ((ks,t,bi,os,v,bo),p,q)"
        using hx unfolding x nd by simp
      note eq = narrow_slots_sized[OF h]
      show ?thesis unfolding x nd prod.case eq(2,3)
        apply (rule spec_bindK[OF wide[folded Wide.length]])
        subgoal premises hy for y
        proof -
          obtain nd2 p2 q2 where y: "y=(nd2,p2,q2)" by (cases y)
          have hy2: "Wide.thin_result Ps U S pa qa (nd2,p2,q2)" using hy unfolding y by simp
          show ?thesis unfolding y prod.case
            by (rule spec_retK, simp only: thin_pair_ok_def prod.case residual_layout_def extra_layout_def
                 fst_conv snd_conv option.case eq(1) wide_slots_sized[OF hy2] simp_thms)
        qed
        done
    qed
    done
qed

lemmas wthin_pair_llvm =
  llvm_costed_refinement[OF wthin_pair_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] thin_pair_bound]

end

end
