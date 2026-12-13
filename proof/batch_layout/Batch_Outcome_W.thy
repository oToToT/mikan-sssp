section \<open>Choosing between the heavy node and another division\<close>
theory Batch_Outcome_W
  imports Batch_Remaining_W "Mikan_Deep_LLVM.Deep_Judge_W"
begin

type_synonym woutcome = "bool \<times> wsized_node \<times> nat list \<times> nat list"
abbreviation "woutcome_assn TY \<equiv> bool1_assn \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpnat_assn TY"

definition woutcome :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
  nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wstop \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (woutcome,ecost) nrest" where
  "woutcome TY mass D d g h hs Ps np T s pa qa = (case s of (heavy,pts,qts) \<Rightarrow>
    MIf heavy (doN {
      ASSERT (5 < max_snat LENGTH('l));
      (nd,pa,qa) \<leftarrow> wseed_end TY mass D d g h hs Ps np T pts qts pa qa;
      RETURN (False,(3,5,nd),pa,qa) })
    (doN {
      wforget pts;
      wforget qts;
      nd \<leftarrow> wenode TY;
      RETURN (True,(0,0,nd),pa,qa) }))"

sepref_register "woutcome TYPE('l::len2)"

sepref_def woutcome_impl is "uncurry11 (PR_CONST (woutcome TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wstop_assn TYPE('l))\<^sup>d *\<^sub>a (cpnat_assn TYPE('l))\<^sup>d *\<^sub>a (cpnat_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a woutcome_assn TYPE('l)"
  unfolding PR_CONST_def woutcome_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "Koutcome \<equiv> Kseed_end + Kshape0"
lemma wfR2_Koutcome: "wfR2 Koutcome" by (simp add: wfR2_Kseed_end wfR2_Kshape0 wfR2_Khs)

lemma layout_sizes:
  "wnode_cards nd = (length (node_kids (nabs (wnab Ps nd))), length (node_outer (nabs (wnab Ps nd))))"
  by (cases nd rule: prod_cases6) (simp add: wnab_def wnode_cards_def nabs_def)

context band_ram
begin

lemma sized_seed:
  assumes ok: "seed_end_ok Ps U S (nd,pa,qa)"
  shows "sized_layout Ps (seed_node U S) (3,5,nd)" "zeroed pa" "zeroed qa"
proof -
  have hh: "wnode_full nd" "nabs (wnab Ps nd) = seed_node U S" "nsorted (wnab Ps nd)"
    using ok unfolding seed_end_ok_def hab_def prod.case fst_conv by blast+
  have sz: "wnode_cards nd = (3,5)"
    unfolding layout_sizes[where Ps=Ps] hh(2)
    by (simp add: seed_node_def seed_plan_def deep_band_node_def)
  show "sized_layout Ps (seed_node U S) (3,5,nd)" by (simp add: sized_layout_def hh sz)
  show "zeroed pa" "zeroed qa" using ok unfolding seed_end_ok_def by simp_all
qed

definition outcome_ok where
  "outcome_ok Ps U opt x \<longleftrightarrow> (case x of (retry,nd,pa,qa) \<Rightarrow>
     zeroed pa \<and> zeroed qa \<and> (case opt of
       None \<Rightarrow> retry \<and> nd = (0,0,vacant_node)
     | Some S \<Rightarrow> \<not> retry \<and> sized_layout Ps (seed_node U S) nd))"

abbreviation "outcome_at TY Ps U \<equiv> woutcome TY mass D d B.bG B.bH B.hS Ps (length Ps) (G.vol U)"

theorem outcome_bound:
  assumes X: "X \<subseteq> V" and U: "U \<subseteq> X" and big: "\<And>S. opt = Some S \<Longrightarrow> heavy_seed X U S"
    and Ps: "sorted_wrt (<) Ps" "set Ps = U"
    and stop: "stop_ok U opt s"
    and m: "length mass = N" and scratch: "zeroed pa" "zeroed qa"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "outcome_at TYPE('l) Ps U s pa qa \<le>
    SPECT (emb (outcome_ok Ps U opt) (lift_acost ((316 * G.vol U + 280 + 1) *m Koutcome)))"
proof -
  have cmp: "cost ''if'' 1 \<le> Koutcome" by (rule acost_le_add_left_trans[OF Kshape0_parts(13)])
  show ?thesis
  proof (cases opt)
    case None
    have s: "s = (False,[],[])" using stop by (simp add: None stop_ok_def)
    note empty = wenode_spec[where 'l='l, OF acost_le_add_left_trans[where y=Kseed_end, OF Kshape0_parts(8)]]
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
    have fit5: "5 < max_snat LENGTH('l)" using cube_fit(1)[OF fit] by arith
    note hit = seed_end_bound[OF X U big[OF Some] Ps stop[unfolded Some s] m scratch C fit]
    show ?thesis unfolding woutcome_def s prod.case
      apply (rule mif_K[OF _ _ cmp])
      apply (rule spec_assertK[OF fit5])
      apply (rule spec_bindK[OF spec_weaken[OF hit costmult_mono_right[OF acost_le_add_right_trans[OF acost_le_refl]]],
          where b=0, unfolded add_0_right])
      subgoal for z
        apply (cases z rule: prod_cases3)
        apply (simp only: prod.case)
        apply (rule spec_retK)
        by (simp add: outcome_ok_def Some sized_seed)
      by simp
  qed
qed

lemmas woutcome_llvm =
  llvm_costed_refinement[OF woutcome_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] outcome_bound]

end

end
