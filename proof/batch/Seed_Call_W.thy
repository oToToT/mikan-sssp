section \<open>Seed installation, search and interpretation as one call\<close>
theory Seed_Call_W
  imports Peel_Result
begin

type_synonym wseed_cfg = "nat \<times> nat \<times> nat list \<times> nat list \<times> int list \<times> nat list \<times> nat list \<times> seed_params \<times> nat \<times> nat \<times> nat"
abbreviation "wseed_cfg_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a array_assn (sint_assn' TY)
    \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a seed_params_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"

type_synonym wfound = "wseed_view \<times> wseed_rows \<times> vworkspace"
abbreviation "wfound_assn TY \<equiv> wseed_view_assn TY \<times>\<^sub>a wseed_rows_assn TY \<times>\<^sub>a vworkspace_assn TY"

definition wfind_cut :: "'l::len2 itself \<Rightarrow> wseed_cfg \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list
   \<Rightarrow> nat \<Rightarrow> wseed_rows \<Rightarrow> vworkspace \<Rightarrow> (wfound,ecost) nrest" where
  "wfind_cut TY cfg T a ua vs j rows ws = (case cfg of (z,w,e1,e2,cst,rw,bt,(D,M,L,G,J,den),N,g,u) \<Rightarrow> doN {
    ((vote,x,y,ws),rows) \<leftarrow> wvseeds TY z w e1 e2 cst rw bt (D,M,L,G,J,den) N T a ua vs j rows ws;
    view \<leftarrow> wseed_view TY ua rw D den g u vote x y;
    RETURN (view,rows,ws) })"

sepref_register "wfind_cut TYPE('l::len2)"
sepref_def wfind_cut_impl is "uncurry7 (PR_CONST (wfind_cut TYPE('l::len2)))"
  :: "(wseed_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wfound_assn TYPE('l)"
  unfolding PR_CONST_def wfind_cut_def by sepref_solver

context band_ram
begin

abbreviation "seed_cfg M \<equiv> (vq_sentinel N,bits N,eid_ext True,eid_ext False,cst@[0],mass@[0,0],btab,
     seed_params_at M,N,cut_width False,cut_width True)"

definition found_cut where
  "found_cut m t U S ans (x::wfound) \<longleftrightarrow> visit_view_ok U S ans (fst x) \<and>
    usable_rows (fst (snd x)) \<and> (\<exists>j\<le>t. ready_wide m j (snd (snd x)))"

end

context vseed_rows
begin

theorem find_cut:
  assumes state: "vstate m t ws" and C: "vseed_const B m"
    and old: "length a = N" "h \<le> N" "\<And>v. v \<in> set a \<Longrightarrow> v<N"
    and patch: "j \<le> length vs" "seed_patch vs j a = extra"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "t+8*visit_debit U full+2 < max_snat LENGTH('l)"
  shows "wfind_cut TYPE('l) (seed_cfg M) pool_mass start_mass ua vs j (installed_rows a h) ws \<le>
    SPECT (emb (found_cut m (t+8*visit_debit U full+2) U seed_ids full)
      (lift_acost ((seed_rate*visit_debit U full+56) *m Kseed_view)))"
proof -
  have time: "t+8*charge+2 \<le> t+8*visit_debit U full+2" using payment_ge payment_bound by arith
  note seeds = spec_weaken[OF wvseeds_spec[OF state C old patch fit(1) le_less_trans[OF time fit(2)]]
    costmult_mono_right[OF view_parts(1)]]
  have rows: "usable_rows (installed_rows extra j)"
    unfolding usable_rows_def by (intro exI[of _ extra] exI[of _ j] conjI refl lengths ballI spare, assumption)
  show ?thesis unfolding wfind_cut_def prod.case if_True if_False
    apply (rule spec_moreK[OF _ seed_total_time])
    apply (rule spec_bindK[OF seeds], assumption)
    subgoal for x
    proof -
      assume ok: "recovered m (t+8*charge+2) (fst x) \<and> snd x = installed_rows extra j"
      note rec = conjunct1[OF ok]
      have timed: "\<exists>u\<le>t+8*visit_debit U full+2. vstate m u (recovered_ws (fst x))"
        using rec[unfolded recovered_def] time by (meson order_trans)
      note v = view_spec[OF rec refl refl refl C fit(1)]
      show ?thesis unfolding case_prod_unfold
        apply (rule spec_bindK[OF v])
        apply (rule spec_retK)
        unfolding found_cut_def fst_conv snd_conv
        by (intro conjI visit_result[OF rec _ C] timed rows[folded conjunct2[OF ok]], assumption)
    qed
    done
qed

lemmas find_cut_llvm = llvm_costed_refinement[OF
  wfind_cut_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] find_cut]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms find_cut_llvm grid_word_ram.cut_width_eq wfR2_Kseed_view})
  then () else error "Oracle in seeded call"
\<close>

end
end
