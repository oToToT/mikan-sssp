section \<open>Applying a target decision\<close>
theory Batch_Advance_W
  imports Batch_Sequence
begin

type_synonym wstop = "bool \<times> (nat \<times> nat) list \<times> (nat \<times> nat) list"
type_synonym wprogress = "wcollected \<times> wstop"
abbreviation "wstop_assn TY \<equiv> bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a bkt_assn TY"
abbreviation "wprogress_assn TY \<equiv> wcollected_assn TY \<times>\<^sub>a wstop_assn TY"

definition wadvance :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> wseed_view \<Rightarrow>
    wcollected \<Rightarrow> (wprogress,ecost) nrest" where
  "wadvance TY N mass go view y = (case view of (lit,out,ps,qs,(f,h,a,j,p,q),(f2,h2,a2,j2,p2,q2)) \<Rightarrow>
    MIf go (MIf lit (doN {
       y' \<leftarrow> wapply_cut TY N mass (out,ps,(a,j,p,q),(a2,j2,p2,q2)) y;
       u \<leftarrow> mop_dempty (wpair_assn TY) TY;
       RETURN (y',False,u,qs) })
      (RETURN (y,True,ps,qs)))
    (RETURN (y,False,ps,qs)))"

sepref_register "wadvance TYPE('l::len2)"

sepref_def wadvance_impl is "uncurry4 (PR_CONST (wadvance TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
    *\<^sub>a (wseed_view_assn TYPE('l))\<^sup>d *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wprogress_assn TYPE('l)"
  unfolding PR_CONST_def wadvance_def by sepref_solver

definition Kadvance :: "(char list,nat) acost" where
  "Kadvance = Kvisit + Kwide_pass"

lemma wfR2_Kadvance: "wfR2 Kadvance"
  by (simp add: Kadvance_def wfR2_Kvisit wfR2_Kwide_pass)

lemma advance_parts: "Kvisit \<le> Kadvance" "Kwide_pass \<le> Kadvance"
  unfolding Kadvance_def by (rule acost_le_add_nat, rule acost_le_add_left)

lemma advance_if: "cost ''if'' 1 \<le> Kadvance"
  by (rule acost_le_trans_nat[OF pass_costs(3) advance_parts(2)])

context nested_word_ram
begin

definition stop_ok :: "nat set \<Rightarrow> nat set option \<Rightarrow> wstop \<Rightarrow> bool" where
  "stop_ok U h result \<longleftrightarrow> (case h of None \<Rightarrow> result = (False,[],[])
    | Some S \<Rightarrow> fst result \<and> heavy_on U S True (map hrec (fst (snd result))) \<and>
      heavy_on U S False (map hrec (snd (snd result))))"

definition progress_ok :: "nat \<Rightarrow> nat set \<Rightarrow> wstored list \<Rightarrow> nat \<Rightarrow> removal \<Rightarrow> wprogress \<Rightarrow> bool" where
  "progress_ok n A old i result y \<longleftrightarrow> (case result of (U,cs,h) \<Rightarrow>
     stop_ok U h (snd y) \<and> (\<exists>ts. stored_history A cs ts U \<and> length ts \<le> i \<and> collected n U (old@ts) (fst y)))"

end

context nested_word_ram
begin

lemma keep_progress:
  assumes hist: "stored_history A cs ts U" and len: "length ts \<le> i"
    and st: "collected n U (old@ts) y" and endp: "stop_ok U h v"
  shows "progress_ok n A old (Suc i) (U,cs,h) (y,v)"
  unfolding progress_ok_def prod.case fst_conv snd_conv
  by (intro conjI endp exI[of _ ts] hist st le_SucI[OF len])

lemma extend_progress:
  assumes hist: "stored_history A cs ts U" and len: "length ts \<le> i"
    and t: "stored_cut U z t" and st: "collected n (after_wide_cut U (Some z)) ((old@ts)@[t]) y"
  shows "progress_ok n A old (Suc i) (after_wide_cut U (Some z),cs@[z],None) (y,False,[],[])"
  unfolding progress_ok_def prod.case fst_conv snd_conv
  by (intro conjI exI[of _ "ts@[t]"] stored_history.extend[OF hist t]) (simp_all add: stop_ok_def len st[unfolded append_assoc])

lemma advance_light:
  assumes A: "A \<subseteq> V" and hist: "stored_history A cs ts U" and len: "length ts \<le> i"
    and st: "collected n U (old@ts) y" and space: "length old + i < n"
    and data: "length mass = N" "N < max_snat LENGTH('l::len2)" "n < max_snat LENGTH('l)"
    and go: "take_target Z U" and t: "stored_cut U z t" and cut: "target_search X Z U = Some z"
  shows "doN {
       y' \<leftarrow> wapply_cut TYPE('l) N mass t y;
       u \<leftarrow> mop_dempty (wpair_assn TYPE('l)) TYPE('l);
       RETURN (y',False,u,[]) } \<le>
    SPECT (emb (progress_ok n A old (Suc i) (advance_target X Z (U,cs,None)))
      (lift_acost ((visit_delta X A (U,cs,None) Z + 7) *m Kadvance)))"
proof -
  note U = history_size(2)[OF hist]
  have room: "length (old@ts) < n" using len space by simp
  note save = apply_cut[OF subset_trans[OF U A] st t room data]
  note empty = spec_weaken[OF view_empty[where 'l='l] costmult_mono_right[OF acost_le_trans_nat[OF visit_parts(2) advance_parts(1)]]]
  have dlt: "visit_delta X A (U,cs,None) Z + 7 = G.vol (U-after_wide_cut U (Some z))+6+(1+0)"
    unfolding visit_delta_def spent_change[OF U A] by (simp add: go cut)
  have step: "advance_target X Z (U,cs,None) = (after_wide_cut U (Some z),cs@[z],None)"
    unfolding advance_target_def by (simp add: go cut)
  show ?thesis unfolding step dlt
    apply (rule spec_bindK[OF spec_weaken[OF save costmult_mono_right[OF advance_parts(2)]]])
    apply (rule spec_bindK[OF empty], hypsubst)
    by (rule spec_retK, rule extend_progress[OF hist len t], assumption)
qed

end

context nested_word_ram
begin

theorem advance_bound:
  assumes A: "A \<subseteq> V" and hist: "stored_history A cs ts U" and len: "length ts \<le> i"
    and st: "collected n U (old@ts) y" and space: "length old + i < n"
    and data: "length mass = N" "N < max_snat LENGTH('l::len2)" "n < max_snat LENGTH('l)"
    and result: "if take_target Z U then visit_view_ok U (Z \<inter> U) (target_search X Z U) view
       else view = empty_view"
  shows "wadvance TYPE('l) N mass (take_target Z U) view y \<le>
    SPECT (emb (progress_ok n A old (Suc i) (advance_target X Z (U,cs,None)))
      (lift_acost ((visit_delta X A (U,cs,None) Z + 9) *m Kadvance)))"
proof -
  obtain lit out ps qs off f2 tail where tmp: "view = (lit,out,ps,qs,off,f2,tail)" by (cases view)
  obtain h2 a2 j2 p2 q2 where tail: "tail=(h2,a2,j2,p2,q2)" by (cases tail)
  obtain f h a j p q where val: "off=(f,h,a,j,p,q)" by (cases off)
  note v = tmp[unfolded val tail]
  let ?d = "visit_delta X A (U,cs,None) Z"
  have eq: "?d + 9 = ?d + 7 + 1 + 1" by arith
  show ?thesis unfolding wadvance_def v prod.case eq
    apply (rule mif_K[OF _ _ advance_if])
    apply (rule mif_K[OF _ _ advance_if])
    subgoal premises pr
    proof -
      note go = pr(1)
      have hit: "visit_view_ok U (Z \<inter> U) (target_search X Z U) (True,out,ps,qs,(f,h,a,j,p,q),(f2,h2,a2,j2,p2,q2))"
        using result[unfolded if_P[OF go] v] by (simp only: pr(2))
      obtain z where qs: "qs = []" and cut: "target_search X Z U = Some z" and t: "stored_cut U z (out,ps,(a,j,p,q),(a2,j2,p2,q2))"
        using stored_view[OF hit] by blast
      show ?thesis unfolding qs by (rule advance_light[OF A hist len st space data go t cut])
    qed
    subgoal premises pr
    proof -
      have hit: "visit_view_ok U (Z \<inter> U) (target_search X Z U) (False,out,ps,qs,(f,h,a,j,p,q),(f2,h2,a2,j2,p2,q2))"
        using result[unfolded if_P[OF pr(1)] v] by (simp only: pr(2))
      have heavy: "target_search X Z U = None" and ends: "stop_ok U (Some (Z \<inter> U)) (True,ps,qs)"
        using hit unfolding visit_view_ok_def stop_ok_def prod.case if_False by simp_all
      have step: "advance_target X Z (U,cs,None) = (U,cs,Some (Z \<inter> U))"
        by (simp add: advance_target_def pr(1) heavy)
      show ?thesis unfolding step by (rule spec_retK, rule keep_progress[OF hist len st ends])
    qed
    subgoal premises pr
    proof -
      have empty: "stop_ok U None (False,ps,qs)"
        using result[unfolded if_not_P[OF pr] v] by (simp add: stop_ok_def)
      show ?thesis unfolding spent_idle[OF disjI2[OF pr]]
        by (rule spec_retK, rule keep_progress[OF hist len st empty])
    qed
    done
qed

lemmas wadvance_llvm =
  llvm_costed_refinement[OF wadvance_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] advance_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms nested_word_ram.wadvance_llvm wfR2_Kadvance nested_word_ram.sum_loop_limits})
  then () else error "Unexpected oracle in applying the target decision"
\<close>
end
