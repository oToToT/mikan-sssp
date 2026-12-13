section \<open>Full local searches and the clipped heavy ending\<close>
theory Local_Heavy_W
  imports "Mikan_Local_Basis.Side_RAM"
begin

hide_const (open) Correctness.cost

text \<open>Use the heavy grid to pick radii but read the band width
  from the local grid. The two searches share an empty queue. Neither
  scan needs to reproduce the order of vertices at equal distance.\<close>

definition wvheavy :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> grid_config \<Rightarrow> nat
  \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> vworkspace
  \<Rightarrow> (wnode \<times> nat list \<times> nat list \<times> vworkspace,ecost) nrest" where
  "wvheavy TY cfg f g heavy d Ps np T ua s pa qa X = (case cfg of
    (z,bk,cst,mass,bt,L,D,cap,_,_,_,bandw) \<Rightarrow> case heavy of (gw,h,hs,_) \<Rightarrow>
    case f of (st,to,eid) \<Rightarrow> case g of (st',to',eid') \<Rightarrow> doN {
       (X,pts,_,_) \<leftarrow> wvlocal TY z bk st to eid cst ua mass cap s T X;
       (X,qts,_,_) \<leftarrow> wvlocal TY z bk st' to' eid' cst ua mass cap s T X;
       (nd,pa,qa) \<leftarrow> wthin_end TY mass D d (gw,h,hs,bandw) Ps np T pts qts pa qa;
       RETURN (nd,pa,qa,X) })"

sepref_register "wvheavy TYPE('l::len2)"

sepref_def wvheavy_impl is "uncurry12 (PR_CONST (wvheavy TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
     (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a
     (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a wgs_nat TYPE('l) \<times>\<^sub>a
        wgs_nat TYPE('l) \<times>\<^sub>a vworkspace_assn TYPE('l)"
  unfolding PR_CONST_def wvheavy_def
  by sepref_solver

abbreviation "Kvheavy \<equiv> Kvs Kveb + Kthin"
lemma wfR2_Kvheavy: "wfR2 Kvheavy" by (rule wfR2_add[OF wfR2_Kvs[OF wfR2_Kveb] wfR2_Kthin])
lemma Kvheavy_parts: "Kvs Kveb \<le> Kvheavy" "Kthin \<le> Kvheavy"
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

context local_grid_ram
begin

lemma full_local:
  assumes P: "P \<subseteq> V" and s: "s \<in> P"
    and run: "vlocal_post m t out P s (G.vol P) (Y,pts,stop,ik)"
  shows "vq_local m (Suc t) Y" "thin_trace P {s} out (map hrec pts)"
proof -
  note r = run[unfolded vlocal_post_def prod.case]
  show "vq_local m (Suc t) Y" by (rule conjunct1[OF r])
  show "thin_trace P {s} out (map hrec pts)"
    by (rule thin_from_local[OF P s _ _ _ order_refl, where inc="if stop then Some (int ik) else None"])
       (use r in blast)+
qed

definition heavy_post where
  "heavy_post P Ps s pa qa t result \<longleftrightarrow> (case result of (nd,a,b,Y) \<Rightarrow>
     wnode_full nd \<and> nabs (wnab Ps nd) = Inner.thin_at cap_peel P {s} \<and> nsorted (wnab Ps nd) \<and>
     a=pa \<and> b=qa \<and> vq_local m (t+2) Y)"

abbreviation "heavy_grid \<equiv> grid_words D Gr.G0 Gr.H0"

theorem wvheavy_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and s: "s \<in> P" and large: "divider.large_balls P s"
    and ua: "marked ua = P" "length ua = N" and scratch: "zeroed pa" "zeroed qa"
    and epoch: "t+2 < max_snat LENGTH('l)" and ok: "vq_local m t X"
  shows "wvheavy TYPE('l) side_params (side_row True) (side_row False) heavy_grid d Ps (length Ps)
    (G.vol P) ua s pa qa X \<le> SPECT (emb (heavy_post P Ps s pa qa t) (lift_acost ((7800*(G.vol P+1)) *m Kvheavy)))"
proof -
  let ?T = "G.vol P"
  have time: "t+1 < max_snat LENGTH('l)" "Suc t+1 < max_snat LENGTH('l)" using epoch by arith+
  note left = wvlocal_spec[OF P s ua mass_len depth bounds(1) word(1) bounds(2,3) time(1) ok, where out=True and bud="?T"]
  note right = wvlocal_spec[OF P s ua mass_len depth bounds(1) word(1) bounds(2,3) time(2), where out=False and bud="?T"]
  have cost: "481*(?T+1)+1 + (481*(?T+1)+1 + ((316*?T+280)+0)) \<le> 7800*(?T+1)"
    by (simp only: distrib_left; linarith)
  have tick: "t+2=Suc (Suc t)" by arith
  show ?thesis unfolding wvheavy_def prod.case
    apply (rule spec_moreK[OF _ cost])
    apply (rule spec_bindK[OF spec_weaken[OF left costmult_mono_right[OF Kvheavy_parts(1)]]])
    subgoal premises a for x
    proof -
      obtain Y pts st ix where x: "x=(Y,pts,st,ix)" by (cases x)
      note p = full_local[OF P s a[unfolded x]]
      show ?thesis unfolding x prod.case
        apply (rule spec_bindK[OF spec_weaken[OF right[OF p(1)] costmult_mono_right[OF Kvheavy_parts(1)]]])
        subgoal premises b for y
        proof -
          obtain Z qts st' ix' where y: "y=(Z,qts,st',ix')" by (cases y)
          note q = full_local[OF P s b[unfolded y]]
          note ending = wthin_clipped_spec[OF P Ps cap_big[OF large] p(2) q(2) mass_len scratch bounds(1) word(1), unfolded cap_width(2)]
          show ?thesis unfolding y prod.case
            apply (rule spec_bindK[OF spec_weaken[OF ending costmult_mono_right[OF Kvheavy_parts(2)]]])
            subgoal for out by (cases out, simp only: prod.case, rule spec_retK)
              (simp only: heavy_post_def Inner.thin_result_at_def hab_def prod.case fst_conv snd_conv
                 tick q(1) cap_width(2) prod.inject simp_thms)
            done
        qed
        done
    qed
    done
qed

lemmas wvheavy_llvm =
  llvm_costed_refinement[OF wvheavy_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvheavy_spec]

end

ML_val \<open>if null (Thm_Deps.all_oracles @{thms local_grid_ram.wvheavy_llvm wfR2_Kvheavy})
  then () else error "Unexpected oracle in local heavy ending"\<close>
end
