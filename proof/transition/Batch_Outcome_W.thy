section \<open>Choosing between the heavy node and another division\<close>
theory Batch_Outcome_W
  imports Batch_Remaining_W
begin

type_synonym woutcome = "bool \<times> wsized_node \<times> nat list \<times> nat list"
abbreviation "woutcome_assn TY \<equiv> bool1_assn \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY"

definition woutcome :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow>
  nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wstop \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (woutcome,ecost) nrest" where
  "woutcome TY mass D d hg Ps np T s pa qa = (case s of (heavy,pts,qts) \<Rightarrow>
    MIf heavy (doN {
      ASSERT (5 < max_snat LENGTH('l));
      (nd,pa,qa) \<leftarrow> wthin_end TY mass D d hg Ps np T pts qts pa qa;
      RETURN (False,(3,5,nd),pa,qa) })
    (doN {
      wforget pts;
      wforget qts;
      nd \<leftarrow> wenode TY;
      RETURN (True,(0,0,nd),pa,qa) }))"

sepref_register "woutcome TYPE('l::len2)"

sepref_def woutcome_impl is "uncurry9 (PR_CONST (woutcome TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k
    *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wstop_assn TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a woutcome_assn TYPE('l)"
  unfolding PR_CONST_def woutcome_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "Koutcome \<equiv> Kthin + Kshape0"
lemma wfR2_Koutcome: "wfR2 Koutcome" by (simp add: wfR2_Kthin wfR2_Kshape0 wfR2_Khs)

abbreviation "vacant_node \<equiv> (([],1,0,[],0,0) :: wnode)"

context nested_word_ram
begin

abbreviation "wide_heavy_grid \<equiv> grid_words D Gr.G1 Gr.H1"

lemma sized_seed:
  assumes ok: "Wide.thin_result Ps U S pa qa (nd,p,q)"
    and scratch: "zeroed pa" "zeroed qa"
  shows "sized_node Ps (Wide.thin_node U S) (3,5,nd)" "zeroed p" "zeroed q"
proof -
  have hh: "wnode_full nd" "nabs (wnab Ps nd) = Wide.thin_node U S" "nsorted (wnab Ps nd)"
    using ok unfolding Wide.thin_result_at_def Wide.thin_at_end hab_def prod.case fst_conv by blast+
  show "sized_node Ps (Wide.thin_node U S) (3,5,nd)" unfolding sized_node_def prod.case
    by (intro conjI hh; simp add: Wide.thin_node_def Wide.thin_plan_def deep_band_node_def)
  show "zeroed p" "zeroed q" using ok scratch unfolding Wide.thin_result_at_def by simp_all
qed

definition outcome_ok where
  "outcome_ok Ps U opt x \<longleftrightarrow> (case x of (retry,nd,pa,qa) \<Rightarrow>
     zeroed pa \<and> zeroed qa \<and> (case opt of
       None \<Rightarrow> retry \<and> nd = (0,0,vacant_node)
     | Some S \<Rightarrow> \<not> retry \<and> sized_layout Ps (Wide.thin_node U S) nd))"

abbreviation "outcome_at Ty Ps U \<equiv> woutcome Ty mass D d wide_heavy_grid Ps (length Ps) (G.vol U)"

theorem outcome_bound:
  assumes X: "X \<subseteq> V" and U: "U \<subseteq> X" and big: "\<And>S. opt = Some S \<Longrightarrow> heavy_seed X U S"
    and Ps: "sorted_wrt (<) Ps" "set Ps = U"
    and stop: "stop_ok U opt s"
    and scratch: "zeroed pa" "zeroed qa"
  shows "outcome_at TYPE('l) Ps U s pa qa \<le>
    SPECT (emb (outcome_ok Ps U opt) (lift_acost ((316 * G.vol U + 280 + 1) *m Koutcome)))"
proof -
  have cmp: "cost ''if'' 1 \<le> Koutcome" by (rule acost_le_add_left_trans[OF Kshape0_parts(13)])
  show ?thesis
  proof (cases opt)
    case None
    have s: "s = (False,[],[])" using stop by (simp add: None stop_ok_def)
    note empty = wenode_spec[where 'l='l, OF acost_le_add_left_trans[where y=Kthin, OF Kshape0_parts(8)]]
    show ?thesis unfolding woutcome_def s prod.case
      apply (rule mif_K[OF _ _ cmp], simp)
      unfolding wforget_ret nres_bind_left_identity
      apply (rule spec_moreK[where a=2])
      apply (rule spec_bindK[OF empty, where b=0, unfolded add_0_right])
      apply (rule spec_retK)
      by (simp_all add: outcome_ok_def None scratch)
  next
    case (Some S)
    obtain pts qts where s: "s = (True,pts,qts)" using stop by (cases s) (auto simp: stop_ok_def Some)
    have fit5: "5 < max_snat LENGTH('l)" using shape_cube_fit(2)[OF word(1)] by arith
    have tr: "thin_trace U S True (map hrec pts)" "thin_trace U S False (map hrec qts)"
      using stop unfolding s stop_ok_def Some by simp_all
    note hit = wthin_wide_spec[OF subset_trans[OF U X] Ps grid_heavy[OF X U big[OF Some]] tr mass_len scratch bounds(1) word(1)]
    show ?thesis unfolding woutcome_def s prod.case
      apply (rule mif_K[OF _ _ cmp])
      apply (rule spec_assertK[OF fit5])
      apply (rule spec_bindK[OF spec_weaken[OF hit costmult_mono_right[OF acost_le_add_right_trans[OF acost_le_refl]]],
          where b=0, unfolded add_0_right])
      subgoal for z
        apply (cases z)
        apply (simp only: prod.case)
        apply (rule spec_retK)
        subgoal premises hh for nd p q
          by (simp only: outcome_ok_def prod.case Some option.case simp_thms sized_seed[OF hh(2) scratch])
        done
      by simp
  qed
qed

lemmas woutcome_llvm =
  llvm_costed_refinement[OF woutcome_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] outcome_bound]

end

end
