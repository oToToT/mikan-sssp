section \<open>Choosing between the heavy node and another division\<close>
theory Batch_Outcome_W
  imports Thin_Pair_W
begin

type_synonym woutcome = "bool \<times> wresidual \<times> nat list \<times> nat list"
abbreviation "woutcome_assn TY \<equiv> bool1_assn \<times>\<^sub>a wresidual_assn TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY"

definition woutcome :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow>
  nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wstop \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (woutcome,ecost) nrest" where
  "woutcome TY mass D d hg Ps np T s pa qa = (case s of (heavy,pts,qts) \<Rightarrow>
    MIf heavy (doN {
      (pair,pa,qa) \<leftarrow> wthin_pair TY mass D d hg Ps np T pts qts pa qa;
      RETURN (False,pair,pa,qa) })
    (doN {
      wforget pts;
      wforget qts;
      nd \<leftarrow> wenode TY;
      extra \<leftarrow> wenode TY;
      RETURN (True,((0,0,nd),(0,0,extra)),pa,qa) }))"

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

abbreviation "Koutcome \<equiv> 3 *m Kpair"
lemma wfR2_Koutcome: "wfR2 Koutcome" by (rule wfR2_costmult[OF wfR2_Kpair])
lemma outcome_ops: "Kshape0 \<le> Koutcome" by (rule le_nK[OF acost_le_add_left]) simp

context nested_word_ram
begin

definition outcome_ok where
  "outcome_ok Ps U opt x \<longleftrightarrow> (case x of (retry,nd,pa,qa) \<Rightarrow>
     zeroed pa \<and> zeroed qa \<and> (case opt of
       None \<Rightarrow> retry \<and> nd = no_residual
     | Some S \<Rightarrow> \<not> retry \<and> residual_layout Ps U opt (Wide.thin_node U S) nd))"

abbreviation "outcome_at Ty Ps U \<equiv> woutcome Ty mass D d wide_heavy_grid Ps (length Ps) (G.vol U)"

theorem outcome_bound:
  assumes X: "X \<subseteq> V" and U: "U \<subseteq> X" and big: "\<And>S. opt = Some S \<Longrightarrow> heavy_seed X U S"
    and Ps: "sorted_wrt (<) Ps" "set Ps = U"
    and stop: "stop_ok U opt s"
    and scratch: "zeroed pa" "zeroed qa"
  shows "outcome_at TYPE('l) Ps U s pa qa \<le>
    SPECT (emb (outcome_ok Ps U opt) (lift_acost ((316 * G.vol U + 280 + 1) *m Koutcome)))"
proof -
  have cmp: "cost ''if'' 1 \<le> Koutcome" by (rule acost_le_trans_nat[OF Kshape0_parts(13) outcome_ops])
  show ?thesis
  proof (cases opt)
    case None
    have s: "s = (False,[],[])" using stop by (simp add: None stop_ok_def)
    note empty = wenode_spec[where 'l='l, OF acost_le_trans_nat[OF Kshape0_parts(8) outcome_ops]]
    show ?thesis unfolding woutcome_def s prod.case
      apply (rule mif_K[OF _ _ cmp], simp)
      unfolding wforget_ret nres_bind_left_identity
      apply (rule spec_moreK[where a="2+2"])
      apply (rule spec_bindK[OF empty], hypsubst)
      apply (rule spec_bindK[OF empty, where b=0, unfolded add_0_right])
      apply (rule spec_retK)
      by (simp_all add: outcome_ok_def None scratch)
  next
    case (Some S)
    obtain pts qts where s: "s = (True,pts,qts)" using stop by (cases s) (auto simp: stop_ok_def Some)
    have tr: "thin_trace U S True (map hrec pts)" "thin_trace U S False (map hrec qts)"
      using stop unfolding s stop_ok_def Some by simp_all
    note hit = thin_pair_bound[OF subset_trans[OF U X] Ps grid_heavy[OF X U big[OF Some]] tr scratch]
    have time: "(3*(316 * G.vol U + 280)) *m Kpair = (316 * G.vol U + 280) *m Koutcome"
      by (simp only: costmult_assoc mult.commute)
    show ?thesis unfolding woutcome_def s prod.case
      apply (rule mif_K[OF _ _ cmp])
      apply (rule spec_bindK[OF hit[unfolded time], where b=0, unfolded add_0_right])
      subgoal premises h for z
      proof -
        obtain pair p q where z: "z=(pair,p,q)" by (cases z)
        show ?thesis unfolding z prod.case
          apply (rule spec_retK)
          using h scratch unfolding z outcome_ok_def thin_pair_ok_def Some prod.case option.case by auto
      qed
      by simp
  qed
qed

lemmas woutcome_llvm =
  llvm_costed_refinement[OF woutcome_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] outcome_bound]

end

end
