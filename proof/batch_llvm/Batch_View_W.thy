section \<open>One interface for light cuts and heavy endings\<close>
theory Batch_View_W
  imports Batch_Slices_W
begin

text \<open>A light answer contains the direction, a trace without the
  temporary source and four cursors. A heavy answer contains both
  filtered traces. Each branch releases both inputs.\<close>

type_synonym wseed_view = "bool \<times> bool \<times> (nat \<times> nat) list \<times> (nat \<times> nat) list \<times> wrs"
abbreviation "wseed_view_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a wrs_assn TY"

definition wseed_light :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    bool \<Rightarrow> wseed_record \<Rightarrow> wseed_record \<Rightarrow> (wseed_view,ecost) nrest" where
  "wseed_light TY ua mass D den g out x y = (case x of ((f,h,l,i,p),xs) \<Rightarrow> case y of (a,ys) \<Rightarrow> doN {
     wforget ys;
     (kept,z) \<leftarrow> wbatch_live TY ua mass xs D den i g;
     wforget xs;
     empty \<leftarrow> mop_dempty (wpair_assn TY) TY;
     RETURN (True,out,kept,empty,z) })"

definition wseed_heavy :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> wseed_record \<Rightarrow> wseed_record \<Rightarrow> (wseed_view,ecost) nrest" where
  "wseed_heavy TY ua x y = (case x of (a,xs) \<Rightarrow> case y of (b,ys) \<Rightarrow> doN {
     u \<leftarrow> wwide_filter TY ua xs;
     wforget xs;
     v \<leftarrow> wwide_filter TY ua ys;
     wforget ys;
     RETURN (False,False,u,v,(False,True,0,0,0,0)) })"

definition wseed_view :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wvote \<Rightarrow> wseed_record \<Rightarrow> wseed_record \<Rightarrow> (wseed_view,ecost) nrest" where
  "wseed_view TY ua mass D den g vote x y = (case vote of (f,h,out) \<Rightarrow>
    MIf h (wseed_heavy TY ua x y)
      (MIf out (wseed_light TY ua mass D den g True x y) (wseed_light TY ua mass D den g False y x)))"

sepref_register "wseed_light TYPE('l::len2)" "wseed_heavy TYPE('l::len2)" "wseed_view TYPE('l::len2)"

sepref_def wseed_light_impl is "uncurry7 (PR_CONST (wseed_light TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    bool1_assn\<^sup>k *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l)"
  unfolding PR_CONST_def wseed_light_def by sepref_solver

sepref_def wseed_heavy_impl is "uncurry2 (PR_CONST (wseed_heavy TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l)"
  unfolding PR_CONST_def wseed_heavy_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseed_view_impl is "uncurry7 (PR_CONST (wseed_view TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    vote_assn\<^sup>k *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d *\<^sub>a (wseed_record_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l)"
  unfolding PR_CONST_def wseed_view_def by sepref_solver

definition Kseed_view :: "(char list,nat) acost" where
  "Kseed_view = Kbatch_loop + Kbatch_slice + cost ''if'' 1"

lemma wfR2_Kseed_view: "wfR2 Kseed_view"
  unfolding Kseed_view_def by (simp add: wfR2_Kbatch_loop wfR2_Kbatch_slice)

lemma view_parts: "Kbatch_loop \<le> Kseed_view" "Kbatch_slice \<le> Kseed_view" "cost ''if'' 1 \<le> Kseed_view"
  unfolding Kseed_view_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma filter_view: "Kwide_filter \<le> Kseed_view"
  by (rule acost_le_trans_nat[OF slice_parts(1) view_parts(2)])

lemma view_empty:
  "mop_dempty (wpair_assn TYPE('l::len2)) TYPE('l) \<le>
      SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kseed_view)))"
  unfolding mop_dempty_def by (rule spec_oneK[OF order_refl], rule acost_le_trans_nat[OF _ filter_view])
    (unfold Kwide_filter_def, rule acost_le_add_left)


context batch_pair
begin

definition view_ok :: "wstate \<Rightarrow> wseed_view \<Rightarrow> bool" where
  "view_ok ws x \<longleftrightarrow> (case x of (light,out,ps,qs,v) \<Rightarrow>
    if light then win = Some out \<and> map hrec ps = visible out ws \<and> qs = [] \<and>
      (\<exists>z. full = Some z \<and> rabs (map hrec ps) (zab v) =
        Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U peel_width z))
    else win = None \<and> full = None \<and> map hrec ps = visible True ws \<and> map hrec qs = visible False ws)"

abbreviation "view_cost ws \<equiv> 27*(4*retry_mass ws)+19"

lemma seed_light_spec:
  assumes ok: "pair_ok ws" and chosen: "win = Some out" and recs: "seed_record_rel x (kept out ws)"
    and len: "length ua = N" "length reader_mass = N"
    and lim: "loop_fits (stamp ws) X" and fit: "2*X+4 < max_snat LENGTH('l::len2)"
  shows "wseed_light TYPE('l) ua reader_mass D (4*G*n) peel_width out x y \<le>
    SPECT (emb (view_ok ws) (lift_acost ((view_cost ws + (1+0)) *m Kseed_view)))"
proof -
  obtain l i where ch: "choice_of out = Light_Cut l i"
    using light_report(2)[OF ok chosen] by (cases "choice_of out") auto
  obtain z where cut: "full = Some z" using winner unfolding chosen option.case by blast
  have eq: "batch_rank_abs (fst x) = Some (Light_Cut l i,charge)" and ps: "snd (kept out ws) = map hrec (snd x)"
    using recs unfolding seed_record_rel_def light_report(1)[OF ok chosen] ch by blast+
  have idx: "fst (snd (snd (snd (fst x)))) = i"
    using eq unfolding batch_rank_abs_def case_prod_unfold by (auto split: if_splits)
  note v = spec_weaken[OF materialize_bound[OF ok chosen ch cut len ps lim fit] costmult_mono_right[OF view_parts(2)]]
  show ?thesis unfolding wseed_light_def case_prod_unfold wforget_ret nres_bind_left_identity idx
    apply (rule spec_bindK[OF v])
    apply (rule spec_bindK[OF view_empty])
    apply (rule spec_retK)
    unfolding view_ok_def prod.case if_True
    by (intro conjI chosen exI[of _ z] cut; blast)
qed

lemma clean_trace:
  assumes ok: "pair_ok ws" and recs: "seed_record_rel x (kept out ws)" and len: "length ua = N"
    and lim: "loop_fits (stamp ws) X" and fit: "2*X+4 < max_snat LENGTH('l::len2)"
  shows "wwide_filter TYPE('l) ua (snd x) \<le>
    SPECT (emb (\<lambda>ps. map hrec ps = visible out ws) (lift_acost ((3*(4*retry_mass ws)+2) *m Kseed_view)))"
proof -
  have p: "snd (kept out ws) = map hrec (snd x)" using recs unfolding seed_record_rel_def by blast
  note data = saved_trace[OF ok, where out=out, unfolded seed_trace_def]
  have a: "length (snd x) \<le> mass!src_id + retry_mass ws"
    and b: "set (map snd (map hrec (snd x))) \<subseteq> {..<N}" using data[unfolded p length_map] by (simp only: length_map; blast)+
  have v: "\<forall>q\<in>set (snd x). snd q < length ua" using b unfolding len by (auto simp: hrec_def)
  have m: "A.scan_fits (stamp ws) (retry_mass ws) X"
    by (rule round_fits(1)[OF lim _ retry_limits(3)[OF ok]]) simp
  have f: "length (snd x)+length (snd x)+1 < max_snat LENGTH('l)" using a A.scan_limits(2)[OF m] fit by arith
  have n: "length (snd x) \<le> 4*retry_mass ws" using a debit[OF retry_limits(1)[OF ok]] by arith
  note cost = spec_weaken[OF wwide_filter_spec[OF v f] costmult_mono_right[OF filter_view]]
  show ?thesis
    apply (rule spec_moreK[OF spec_postK[OF cost]])
    subgoal by (simp only: p live_records_hrec)
    by (intro add_le_mono mult_le_mono2 order_refl n)
qed

end
context batch_pair
begin

lemma seed_heavy_spec:
  assumes ok: "pair_ok ws" and chosen: "win = None"
    and x: "seed_record_rel x (kept True ws)" and y: "seed_record_rel y (kept False ws)"
    and len: "length ua = N"
    and lim: "loop_fits (stamp ws) X" and fit: "2*X+4 < max_snat LENGTH('l::len2)"
  shows "wseed_heavy TYPE('l) ua x y \<le>
    SPECT (emb (view_ok ws) (lift_acost ((view_cost ws + (1+0) + 1) *m Kseed_view)))"
proof -
  have none: "full = None" using winner unfolding chosen option.case .
  show ?thesis unfolding wseed_heavy_def case_prod_unfold wforget_ret nres_bind_left_identity
    apply (rule spec_moreK)
    apply (rule spec_bindK[OF clean_trace[OF ok x len lim fit]])
    apply (rule spec_bindK[OF clean_trace[OF ok y len lim fit]])
    apply (rule spec_retK[where n=0])
    subgoal unfolding view_ok_def prod.case if_False by (intro conjI chosen none; assumption)
    by arith
qed

end

context batch_pair
begin

lemma view_spec:
  assumes ok: "pair_ok ws" and vote: "vote_abs v = Some win"
    and x: "seed_record_rel x (fst (tval (saved ws)))" and y: "seed_record_rel y (fst (snd (tval (saved ws))))"
    and len: "length ua = N" "length reader_mass = N"
    and lim: "loop_fits (stamp ws) X" and fit: "2*X+4 < max_snat LENGTH('l::len2)"
  shows "wseed_view TYPE('l) ua reader_mass D (4*G*n) peel_width v x y \<le>
    SPECT (emb (view_ok ws) (lift_acost ((view_cost ws + (1+0) + 1 + 1) *m Kseed_view)))"
proof -
  have choice: "win = (if fst (snd v) then None else Some (snd (snd v)))"
    using vote unfolding vote_abs_def case_prod_unfold by (auto split: if_splits)
  have a: "seed_record_rel x (kept True ws)" and b: "seed_record_rel y (kept False ws)"
    by (simp only: if_True x, simp only: if_False y)
  show ?thesis unfolding wseed_view_def case_prod_unfold
    apply (rule mif_K[OF _ _ view_parts(3)])
    subgoal by (rule seed_heavy_spec[OF ok _ a b len(1) lim fit], simp only: choice if_True)
    apply (rule mif_K[OF _ _ view_parts(3)])
    subgoal by (rule seed_light_spec[OF ok _ a len lim fit], simp only: choice if_False)
    subgoal by (rule seed_light_spec[OF ok _ b len lim fit], simp only: choice if_False)
    done
qed

end

definition wbatch_locate :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wws \<Rightarrow> (wseed_view \<times> wws,ecost) nrest" where
  "wbatch_locate TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T a g ua ws = (case params of (D,M,L,G,n,den) \<Rightarrow> doN {
    (v,x,y,w') \<leftarrow> wbatch_recover TY r ltb st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt (D,M,L,G,n,den) src_id T a ua ws;
    cut \<leftarrow> wseed_view TY ua reader_mass D den g v x y;
    RETURN (cut,w') })"

sepref_register "wbatch_locate TYPE('l::len2)"

sepref_def wbatch_locate_impl is "uncurry18 (PR_CONST (wbatch_locate TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_view_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_locate_def by sepref_solver

context batch_instance
begin

abbreviation "locate_cost \<equiv> (12 * P.loop_price + 216) * search_payment + 24"
abbreviation "wlocate TY wsm \<equiv>
  wbatch_locate TY r ltb (aug_offsets True) (aug_dest True) (aug_indices True) (aug_offsets False)
    (aug_dest False) (aug_indices False) (cst@[0]) aug_mass read_weights btab
    (D,G.vol X,L,B.bG,rounds_n,4*B.bG*rounds_n) N P.pool_mass P.start_mass P.peel_width ua wsm"

lemma locate_payment:
  assumes state: "P.pair_ok ws"
  shows "P.loop_price * (12 * search_payment) + 2 + (P.view_cost ws + (1+0) + 1 + 1 + 0) \<le> locate_cost"
proof -
  have eq: "locate_cost = P.loop_price * (12 * search_payment) + 216 * search_payment + 24" by algebra
  show ?thesis unfolding eq using replay_paid[OF state] by arith
qed

theorem locate_time:
  assumes C: "bconst B" and t: "ep ws \<le> B" and state: "P.pair_ok ws" "wsr RK.K wsm ws"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "wlocate TYPE('l) wsm \<le> SPECT (emb (\<lambda>x. P.view_ok ws (fst x) \<and>
    wsr RK.K (snd x) (snd (snd (tval (P.saved ws))))) (lift_acost (locate_cost *m Kseed_view)))"
proof -
  note a = spec_weaken[OF recovery_time[OF C t state fit] costmult_mono_right[OF view_parts(1)]]
  have f: "(2*B+2+8)*(2*B+2+8)*(2*B+2+8) < max_snat LENGTH('l)" using fit(1) by (simp add: add_ac)
  note v = P.view_spec[OF state(1) _ _ _ fit_arrays(1,3) augmented_fits[OF C t] cube_fit(3)[OF f]]
  show ?thesis unfolding wbatch_locate_def prod.case case_prod_unfold fst_conv snd_conv
    apply (rule spec_moreK[OF _ locate_payment[OF state(1)]])
    apply (rule spec_bindK[OF a])
    apply (elim conjE)
    apply (erule replay_rel_def[THEN iffD1, THEN conjE])
    apply (elim conjE)
    apply (rule spec_bindK[OF v], assumption+)
    by (rule spec_retK) (simp only: fst_conv snd_conv; blast)
qed

lemmas wlocate_llvm =
  llvm_costed_refinement[OF wbatch_locate_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] locate_time]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_instance.wlocate_llvm wfR2_Kseed_view})
  then () else error "Unexpected oracle in the seeded cut"
\<close>
end
