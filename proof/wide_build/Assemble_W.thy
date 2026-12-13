section \<open>The two wide layouts and the index of the solved child\<close>
theory Assemble_W
  imports Wide_Pair_W
begin

type_synonym wwide_node = "nat \<times> wsized_node \<times> wsized_node \<times> bool list \<times> nat list option list"
abbreviation "wwide_node_assn TY \<equiv> wbcw TY \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a wsized_node_assn TY
   \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a bk_assn TY"

type_synonym wwide_cfg = "nat \<times> nat \<times> grid_pair"
abbreviation "wwide_cfg_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a grid_pair_assn TY"

definition wassemble_wide :: "'l::len2 itself \<Rightarrow> wwide_cfg \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    wcollected \<Rightarrow> nat list option list \<Rightarrow> (wwide_node,ecost) nrest" where
  "wassemble_wide TY cfg n Ps np y bk = (case cfg of (d,D,(_,num,den,peel),(_,nmid,_,thin)) \<Rightarrow>
    case y of (ua,T,(nl,ls),(nr,rs)) \<Rightarrow> doN {
     (a,b,bk) \<leftarrow> wpaired_arrays TY d n Ps np ua (nl,ls) (nr,rs) bk;
     node \<leftarrow> wwide_limits TY D den num peel nl nr a;
     mid \<leftarrow> wwide_limits TY D den nmid thin nl nr b;
     RETURN (nl,node,mid,ua,bk) })"

sepref_register "wassemble_wide TYPE('l::len2)"

sepref_def wassemble_wide_impl is "uncurry5 (PR_CONST (wassemble_wide TYPE('l::len2)))"
  :: "(wwide_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wwide_node_assn TYPE('l)"
  unfolding PR_CONST_def wassemble_wide_def by sepref_solver

definition Kassemble :: "(char list,nat) acost" where "Kassemble = Kbuild_division + Kbatch_setup"
lemma wfR2_Kassemble: "wfR2 Kassemble" by (simp add: Kassemble_def wfR2_Kbatch_setup wfR2_Kbuild_division)
lemma assemble_parts: "Kbuild_division \<le> Kassemble" "Kbatch_setup \<le> Kassemble"
  unfolding Kassemble_def by (rule acost_le_add_nat, rule acost_le_add_left)

context nested_word_ram
begin

abbreviation "wide_cfg \<equiv> (d,D,grid_words D Gr.Go (grid_count Gr.en),grid_words D Gr.Gi (grid_mid_count Gr.en))"
abbreviation "wide_table mid ts U \<equiv> supply_limits mid (length ts) (packed_batch mid ts U)"
abbreviation "wide_result ts U ua bk \<equiv> (wide_index ts,wide_table False ts U,wide_table True ts U,ua,map Some bk)"

lemma wide_cfg_eq: "wide_cfg = (d,D,grid_words D Gr.Go Gr.J2,grid_words D Gr.Gi (Gr.G0*Gr.J2))"
  by (simp only: L_band)

lemma assemble_bound:
  assumes X: "X \<subseteq> V" and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and hist: "stored_history X cs ts U" and path: "cut_path (grid_recorded X Gr.en) X cs U"
    and st: "collected (wide_capacity X) U ts y" and init: "emptied N bk"
  shows "wassemble_wide TYPE('l) wide_cfg (wide_capacity X) Ps (length Ps) y (map Some bk) \<le>
    SPECT (emb (\<lambda>r. r = wide_result ts U (fst y) bk) (lift_acost ((468*G.vol X+82) *m Kassemble)))"
proof -
  let ?n = "wide_capacity X"
  let ?nl = "length (cuts_in True ts)"
  let ?nr = "length (cuts_in False ts)"
  have size: "length ts \<le> ?n" using history_size(1)[OF hist] grid_path_length[OF path X] by arith
  have room: "6*(?nl+?nr)+5 < max_snat LENGTH('l)"
    unfolding cuts_count using size wide_space(1)[OF X] by arith
  obtain ua where y: "y = (ua,G.vol U,cut_buffer ?n (cuts_in True ts),cut_buffer ?n (cuts_in False ts))"
    and mask: "wide_mask U ua" using st unfolding collected_def by (cases y) auto
  note tab = spec_weaken[OF paired_bound[OF X ps hist size mask init] costmult_mono_right[OF assemble_parts(1)]]
  have lim: "wwide_limits TYPE('l) D (grid_k Gr.en) (peel_blocks Gr.en mid) (grid_w Gr.en mid)
      ?nl ?nr (packed_batch mid ts U) \<le>
     SPECT (emb (\<lambda>r. r = wide_table mid ts U) (lift_acost (8 *m Kassemble)))" for mid
    by (subst cut_width_eq[symmetric], rule spec_weaken[OF limits_bound[OF room, unfolded cuts_count]
        costmult_mono_right[OF assemble_parts(2)]])
  show ?thesis unfolding wassemble_wide_def y prod.case fst_conv
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF tab], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF lim[of False, unfolded if_False]], hypsubst)
     apply (rule spec_bindK[OF lim[of True, unfolded if_True]], hypsubst)
     apply (rule spec_retK[where n=0], simp only: fst_conv if_False if_True)
    by simp
qed

abbreviation "full_middle X \<equiv> batch_assembly True X (grid_cuts X Gr.en)"

definition supplied_wide where
  "supplied_wide X Ps bk y \<longleftrightarrow> (case y of (i,x,z,ua,bs) \<Rightarrow>
    dispatch_index X i \<and> sized_node Ps (grid_wide X Gr.en) x \<and> sized_node Ps (full_middle X) z \<and>
    wide_mask (rest_set X) ua \<and> bs=map Some bk)"

theorem assemble_wide:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and on: "enabled X"
    and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and hist: "stored_history X (grid_cuts X Gr.en) ts (rest_set X)"
    and st: "collected (wide_capacity X) (rest_set X) ts y" and init: "emptied N bk"
  shows "wassemble_wide TYPE('l) wide_cfg (wide_capacity X) Ps (length Ps) y (map Some bk) \<le>
    SPECT (emb (supplied_wide X Ps bk) (lift_acost ((468*G.vol X+82) *m Kassemble)))"
proof -
  have M: "0 < G.vol X" by (rule less_le_trans[OF _ on]) simp
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  note path = grid_output(1)[OF X inv M e]
  note index = wide_dispatch[OF X inv M e hist]
  note a = packed_batch_node[where mid=False, OF X ps hist, unfolded wide_assembly]
  note b = packed_batch_node[where mid=True, OF X ps hist]
  have mask: "wide_mask (rest_set X) (fst y)" using st by (cases y) (simp add: collected_def)
  show ?thesis
    apply (rule spec_postK[OF assemble_bound[OF X ps hist path st init]])
    by (hypsubst, unfold supplied_wide_def prod.case, intro conjI index a b mask refl)
qed

lemmas wassemble_wide_llvm =
  llvm_costed_refinement[OF wassemble_wide_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] assemble_wide]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wassemble_wide_llvm skip_wide_slot wfR2_Kassemble})
  then () else error "Oracle in wide layout or dispatch"
\<close>

end
end
