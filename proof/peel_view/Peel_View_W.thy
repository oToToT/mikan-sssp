section \<open>One interface for light cuts and heavy endings\<close>
theory Peel_View_W
  imports "Mikan_Targets.Examine_W" "Mikan_Batch_Vview.Nested_Live_W"
begin

text \<open>A light answer contains the direction, a trace without the
  temporary source and two sets of cursors. A heavy answer contains both
  filtered traces. Each branch releases both inputs.\<close>

type_synonym wseed_view = "bool \<times> bool \<times> (nat \<times> nat) list \<times> (nat \<times> nat) list \<times> wrs \<times> wrs"
abbreviation "wseed_view_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a wrs_assn TY \<times>\<^sub>a wrs_assn TY"

definition wseed_light :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    bool \<Rightarrow> wseed_record \<Rightarrow> wseed_record \<Rightarrow> (wseed_view,ecost) nrest" where
  "wseed_light TY ua mass D den g u out x y = (case x of ((f,h,l,i,p),xs) \<Rightarrow> case y of (a,ys) \<Rightarrow> doN {
     wforget ys;
     (kept,z) \<leftarrow> wnested_live TY ua mass xs D den i g u;
     wforget xs;
     empty \<leftarrow> mop_dempty (wpair_assn TY) TY;
     RETURN (True,out,kept,empty,z) })"

definition wseed_heavy :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> wseed_record \<Rightarrow> wseed_record \<Rightarrow> (wseed_view,ecost) nrest" where
  "wseed_heavy TY ua x y = (case x of (a,xs) \<Rightarrow> case y of (b,ys) \<Rightarrow> doN {
     u \<leftarrow> wwide_filter TY ua xs;
     wforget xs;
     v \<leftarrow> wwide_filter TY ua ys;
     wforget ys;
     RETURN (False,False,u,v,(False,True,0,0,0,0),(False,True,0,0,0,0)) })"

definition wseed_view :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wvote \<Rightarrow> wseed_record \<Rightarrow> wseed_record \<Rightarrow> (wseed_view,ecost) nrest" where
  "wseed_view TY ua mass D den g u vote x y = (case vote of (f,h,out) \<Rightarrow>
    MIf h (wseed_heavy TY ua x y)
      (MIf out (wseed_light TY ua mass D den g u True x y) (wseed_light TY ua mass D den g u False y x)))"

sepref_register "wseed_light TYPE('l::len2)" "wseed_heavy TYPE('l::len2)" "wseed_view TYPE('l::len2)"

sepref_def wseed_light_impl is "uncurry8 (PR_CONST (wseed_light TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (wbcw TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l)"
  unfolding PR_CONST_def wseed_light_def by sepref_solver

sepref_def wseed_heavy_impl is "uncurry2 (PR_CONST (wseed_heavy TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l)"
  unfolding PR_CONST_def wseed_heavy_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseed_view_impl is "uncurry8 (PR_CONST (wseed_view TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (wbcw TYPE('l))\<^sup>k *\<^sub>a vote_assn\<^sup>k *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l)"
  unfolding PR_CONST_def wseed_view_def by sepref_solver

definition Kseed_view :: "(char list,nat) acost" where
  "Kseed_view = Kvseeds + Kbatch_slice + cost ''if'' 1"

lemma wfR2_Kseed_view: "wfR2 Kseed_view"
  unfolding Kseed_view_def by (simp add: wfR2_Kvseeds wfR2_Kbatch_slice)

lemma view_parts: "Kvseeds \<le> Kseed_view" "Kbatch_slice \<le> Kseed_view" "cost ''if'' 1 \<le> Kseed_view"
  unfolding Kseed_view_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma filter_view: "Kwide_filter \<le> Kseed_view"
  by (rule acost_le_trans_nat[OF slice_parts(1) view_parts(2)])

lemma view_empty:
  "mop_dempty (wpair_assn TYPE('l::len2)) TYPE('l) \<le>
      SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kseed_view)))"
  unfolding mop_dempty_def by (rule spec_oneK[OF order_refl], rule acost_le_trans_nat[OF _ filter_view])
    (unfold Kwide_filter_def, rule acost_le_add_left)


context vseed_rows
begin

definition view_ok :: "vresult \<Rightarrow> wseed_view \<Rightarrow> bool" where
  "view_ok s x \<longleftrightarrow> (case x of (light,out,ps,qs,v,w1) \<Rightarrow>
    if light then win = Some out \<and> map hrec ps = visible s out \<and> qs = [] \<and>
      (\<exists>z. full = Some z \<and> rabs (map hrec ps) (zab v) = sides z peel_width \<and>
        rabs (map hrec ps) (zab w1) = sides z inner_width)
    else win = None \<and> full = None \<and> map hrec ps = visible s True \<and> map hrec qs = visible s False)"

abbreviation "view_cost \<equiv> 408*payment+36"

lemma seed_light_spec:
  assumes ok: "recovered m stamp s" and chosen: "win = Some out" and recs: "x = vkept s out"
    and C: "vseed_const B m" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wseed_light TYPE('l) ua read_weights D S.den peel_width inner_width out x y \<le>
    SPECT (emb (view_ok s) (lift_acost ((view_cost + (1+0)) *m Kseed_view)))"
proof -
  obtain l i where ch: "S.choice out = Light_Cut l i"
    using light_record(2)[OF ok chosen] by (cases "S.choice out") auto
  obtain z where cut: "full = Some z" using selected_side unfolding chosen option.case by blast
  have eq: "batch_rank_abs (fst x) = Some (Light_Cut l i,charge)"
    unfolding recs by (rule light_record(1)[OF ok chosen, unfolded ch])
  have idx: "fst (snd (snd (snd (fst x)))) = i"
    using eq unfolding batch_rank_abs_def case_prod_unfold by (auto split: if_splits)
  note v = spec_weaken[OF live_offsets[OF ok chosen ch cut C fit] costmult_mono_right[OF view_parts(2)]]
  show ?thesis unfolding wseed_light_def case_prod_unfold wforget_ret nres_bind_left_identity idx[unfolded recs] recs
    apply (rule spec_bindK[OF v])
    apply (rule spec_bindK[OF view_empty], hypsubst)
    apply (rule spec_retK)
    subgoal premises h for pair _
    proof -
      obtain ps a z2 where pair: "pair = (ps,a,z2)" by (cases pair)
      show ?thesis unfolding pair fst_conv snd_conv view_ok_def prod.case if_True
        apply (intro conjI chosen refl)
        apply (rule conjunct1[OF h(1)[unfolded pair prod.case]])
        apply (rule exI[of _ z])
        by (rule conjI[OF cut conjunct2[OF h(1)[unfolded pair prod.case]]])
    qed
    done
qed

lemma clean_trace:
  assumes ok: "recovered m stamp s" and recs: "x = vkept s out"
    and C: "vseed_const B m" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wwide_filter TYPE('l) ua (snd x) \<le>
    SPECT (emb (\<lambda>ps. map hrec ps = visible s out) (lift_acost ((24*payment+2) *m Kseed_view)))"
proof -
  note data = retained_cost[OF ok C, where out=out, folded recs, unfolded length_map]
  have v: "\<forall>q\<in>set (snd x). snd q < length ua"
    using data(3) lengths(4) by (auto simp: hrec_def image_subset_iff)
  have f: "length (snd x)+length (snd x)+1 < max_snat LENGTH('l)"
    using data(1) cube_fit(3)[OF fit] by arith
  note cost = spec_weaken[OF wwide_filter_spec[OF v f] costmult_mono_right[OF filter_view]]
  show ?thesis
    apply (rule spec_moreK[OF spec_postK[OF cost]])
    subgoal by (simp only: recs live_records_hrec)
    using data(4) by arith
qed

lemma seed_heavy_spec:
  assumes ok: "recovered m stamp s" and chosen: "win = None"
    and x: "x = vkept s True" and y: "y = vkept s False"
    and C: "vseed_const B m" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wseed_heavy TYPE('l) ua x y \<le>
    SPECT (emb (view_ok s) (lift_acost ((view_cost + (1+0) + 1) *m Kseed_view)))"
proof -
  have none: "full = None" using selected_side unfolding chosen option.case .
  show ?thesis unfolding wseed_heavy_def case_prod_unfold wforget_ret nres_bind_left_identity
    apply (rule spec_moreK)
    apply (rule spec_bindK[OF clean_trace[OF ok x C fit]])
    apply (rule spec_bindK[OF clean_trace[OF ok y C fit]])
    apply (rule spec_retK[where n=0])
    subgoal unfolding view_ok_def prod.case if_False by (intro conjI chosen none; assumption)
    by arith
qed

lemma view_spec:
  assumes ok: "recovered m stamp s" and vote: "v = fst s"
    and x: "x = fst (snd s)" and y: "y = fst (snd (snd s))"
    and C: "vseed_const B m" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wseed_view TYPE('l) ua read_weights D S.den peel_width inner_width v x y \<le>
    SPECT (emb (view_ok s) (lift_acost ((view_cost + (1+0) + 1 + 1) *m Kseed_view)))"
proof -
  have vote': "vote_abs v = Some win" using ok unfolding recovered_def vote by blast
  have choice: "win = (if fst (snd v) then None else Some (snd (snd v)))"
    using vote' unfolding vote_abs_def case_prod_unfold by (auto split: if_splits)
  have a: "x = vkept s True" and b: "y = vkept s False"
    by (simp only: if_True x, simp only: if_False y)
  show ?thesis unfolding wseed_view_def case_prod_unfold
    apply (rule mif_K[OF _ _ view_parts(3)])
    subgoal by (rule seed_heavy_spec[OF ok _ a b C fit], simp only: choice if_True)
    apply (rule mif_K[OF _ _ view_parts(3)])
    subgoal by (rule seed_light_spec[OF ok _ a C fit], simp only: choice if_False)
    subgoal by (rule seed_light_spec[OF ok _ b C fit], simp only: choice if_False)
    done
qed

lemmas view_llvm = llvm_costed_refinement[OF
  wseed_view_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] view_spec]

end
end
