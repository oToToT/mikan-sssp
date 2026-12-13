section \<open>Visiting one entry of the target table\<close>
theory Batch_Visit_W
  imports Live_Target
begin

type_synonym wvisit = "bool \<times> wseed_view \<times> nat list \<times> wseed_rows \<times> vworkspace"
abbreviation "wvisit_assn TY \<equiv> bool1_assn \<times>\<^sub>a wseed_view_assn TY \<times>\<^sub>a wbcv TY
    \<times>\<^sub>a wseed_rows_assn TY \<times>\<^sub>a vworkspace_assn TY"

definition wscan_cfg :: "'l::len2 itself \<Rightarrow> wseed_cfg \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    nat list \<Rightarrow> (bool \<times> nat \<times> nat \<times> nat list,ecost) nrest" where
  "wscan_cfg TY cfg ua vs z buf = (case cfg of (_,_,_,_,_,rw,_) \<Rightarrow> wtarget_scan TY rw ua vs z buf)"

sepref_register "wscan_cfg TYPE('l::len2)"
sepref_def wscan_cfg_impl is "uncurry4 (PR_CONST (wscan_cfg TYPE('l::len2)))"
  :: "(wseed_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wscan_cfg_def by sepref_solver

definition wvisit :: "'l::len2 itself \<Rightarrow> wseed_cfg \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> wseed_rows \<Rightarrow> vworkspace \<Rightarrow> (wvisit,ecost) nrest" where
  "wvisit TY cfg T ua vs z buf rows ws = doN {
    (go,a,j,bf) \<leftarrow> wscan_cfg TY cfg ua vs z buf;
    MIf go (doN {
      (view,rs,wm) \<leftarrow> wfind_cut TY cfg T a ua bf j rows ws;
      RETURN (True,view,bf,rs,wm) })
      (doN {
        u \<leftarrow> mop_dempty (wpair_assn TY) TY;
        v \<leftarrow> mop_dempty (wpair_assn TY) TY;
        RETURN (False,(False,False,u,v,(False,True,0,0,0,0),(False,True,0,0,0,0)),bf,rows,ws) }) }"

sepref_register "wvisit TYPE('l::len2)"
sepref_def wvisit_impl is "uncurry7 (PR_CONST (wvisit TYPE('l::len2)))"
  :: "(wseed_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d
    *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wvisit_assn TYPE('l)"
  unfolding PR_CONST_def wvisit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kvisit :: "(char list,nat) acost" where
  "Kvisit = Ktarget + Kseed_view"

lemma wfR2_Kvisit: "wfR2 Kvisit"
  unfolding Kvisit_def by (simp add: wfR2_Kseed_view wfR2_Ktarget)

lemma visit_parts: "Ktarget \<le> Kvisit" "Kseed_view \<le> Kvisit"
  unfolding Kvisit_def by (rule acost_le_add_nat, rule acost_le_add_left)

abbreviation "empty_view \<equiv> (False,False,[],[],(False,True,0,0,0,0),(False,True,0,0,0,0)) :: wseed_view"

context nested_word_ram
begin

definition visit_ok :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> wvisit \<Rightarrow> bool" where
  "visit_ok X Z U t x \<longleftrightarrow> (case x of (go,v,bf,rs,wm) \<Rightarrow>
    go = take_target Z U \<and> (if go then visit_view_ok U (Z \<inter> U) (target_search X Z U) v
       else v = empty_view) \<and> length bf = N \<and> usable_rows rs \<and>
    (\<exists>j\<le>t+8*branch_debit X Z U+2. ready_wide m j wm))"

lemma visit_scan:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and U: "U \<subseteq> A"
    and M: "enabled X" and Z: "Z \<in> set (exact_targets X A)"
    and data: "length buf = N" "distinct vs" "set vs = Z"
    and ua: "U = {v. v < Suc (Suc N) \<and> ua!v}" "length ua = Suc (Suc N)"
    and mem: "ready_wide m t ws" "usable_rows rows"
    and fit: "t+8*branch_debit X Z U+2 < max_snat LENGTH('l)"
  shows "wvisit TYPE('l) (seed_cfg (G.vol X)) (G.vol U) ua vs (length vs) buf rows ws \<le>
    SPECT (emb (visit_ok X Z U t) (lift_acost (visit_price X Z U *m Kvisit)))"
proof -
  let ?ys = "marked_part ua vs"
  let ?j = "length ?ys" and ?bf = "target_copy ?ys buf"
  have ZA: "Z \<subseteq> A" and big: "G.vol X < 2^(Gr.tn+1)*G.vol Z" using grid_target_compact[OF X inv A Z] by blast+
  have ZV: "Z \<subseteq> V" using ZA A X by blast
  have pos: "0 < G.vol Z" by (rule ccontr) (use big in auto)
  note scan = target_bound[where extra_mass="[0,0]", OF data(2,3) ZV pos ua(1) mass_len ua(2) data(1) bounds(1) cube_fit(3)[OF word(1)]]
  have j: "?j \<le> N" by (rule order_trans[OF length_filter_le target_capacity(1)[OF data(2,3) ZV]])
  have len: "length ?bf = N" using j by (simp add: target_copy_def data(1))
  have take: "take ?j ?bf = ?ys" unfolding target_copy_def by simp
  have bound: "?j \<le> length ?bf" using len j by simp
  have distinct: "distinct (take ?j ?bf)" unfolding take by (rule distinct_filter[OF data(2)])
  have ids: "set (take ?j ?bf) = Z \<inter> U" unfolding take by (rule marked_vertices[OF data(3) ZV ua(1)])
  note empty = spec_weaken[OF view_empty[where 'l='l] costmult_mono_right[OF visit_parts(2)]]
  show ?thesis unfolding wvisit_def wscan_cfg_def prod.case
    apply (rule spec_bindK[OF spec_weaken[OF scan costmult_mono_right[OF visit_parts(1)]]], hypsubst)
    apply (simp only: prod.case)
    apply (rule mif_K[OF _ _ acost_le_trans_nat[OF view_parts(3) visit_parts(2)]])
    subgoal premises step for _
    proof -
      note run = search_target[OF X inv A U M Z step(1) ua len bound distinct ids mem fit]
      show ?thesis
        apply (rule spec_bindK[OF spec_weaken[OF run costmult_mono_right[OF visit_parts(2)]]])
        apply (simp only: case_prod_unfold)
        apply (rule spec_retK)
        by (simp only: visit_ok_def prod.case fst_conv snd_conv if_True step(1) found_cut_def len; blast)
    qed
    subgoal premises skip for _
    proof -
      have eq: "(2::nat)+0 = 1+(1+0)" by simp
      show ?thesis unfolding if_not_P[OF skip(1)]
        apply (subst eq)
        apply (rule spec_bindK[OF empty], hypsubst)
        apply (rule spec_bindK[OF empty], hypsubst)
        apply (rule spec_retK)
        unfolding visit_ok_def prod.case if_False
        by (intro conjI len mem exI[of _ t] refl) (simp_all add: skip)
    qed
    done
qed

lemmas wvisit_llvm =
  llvm_costed_refinement[OF wvisit_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] visit_scan]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wvisit_llvm wfR2_Kvisit})
  then () else error "Oracle in target visit"
\<close>

end
end
