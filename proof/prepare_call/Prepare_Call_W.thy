section \<open>Building a shape and returning the graph arrays to the recursive call\<close>
theory Prepare_Call_W
  imports "Mikan_Call_Parameters.Call_Parameters_W"
begin
hide_const (open) Correctness.cost

definition flat_build :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> seek_ws \<Rightarrow>
    (wsized_node \<times> seek_ws,ecost) nrest" where
  "flat_build TY levels n vs env = wbuild_division TY levels (n,vs) env"

lemma flat_build_rule[sepref_fr_rules]:
  "(uncurry3 (\<lambda>l n vs s. wbuild_division_impl l (n,vs) s),
    uncurry3 (PR_CONST (flat_build TYPE('l::len2)))) \<in>
    (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a seek_ws_assn TYPE('l)"
  apply (rule hfrefI)
  subgoal for y x
proof -
  obtain l n vs s where x: "x=(((l,n),vs),s)" by (cases x) auto
  obtain a b c t where y: "y=(((a,b),c),t)" by (cases y) auto
  show ?thesis
    using hfrefD[OF wbuild_division_impl.refine, of "((l,(n,vs)),s)" "((a,(b,c)),t)", OF TrueI]
    by (simp only: x y PR_CONST_def flat_build_def hfprod_fst_snd keep_drop_sels prod_assn_def
          prod.case uncurry_apply sep_conj_assoc)
qed
  done

sepref_register "flat_build TYPE('l::len2)"

type_synonym wregion_data = "wscale_info \<times> wlocal_input \<times> wbatch_input \<times> wrws \<times> wwide_ws"

abbreviation "region_data_assn TY \<equiv> scale_info_assn TY \<times>\<^sub>a local_input_assn TY \<times>\<^sub>a
   batch_input_assn TY \<times>\<^sub>a wrws_assn TY \<times>\<^sub>a wide_ws_assn TY"

definition wsmall_call :: "'l::len2 itself \<Rightarrow> wparameters \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   wregion_data \<Rightarrow> (wsized_node \<times> wregion_data,ecost) nrest" where
  "wsmall_call TY pars Ps np M data = (case data of (info,A,F,W,U) \<Rightarrow> doN {
     ASSERT (8 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     cfg \<leftarrow> winto_seek TY info pars M 2 A;
     (nd,cfg,W) \<leftarrow> flat_build TY 8 np Ps (cfg,W);
     A \<leftarrow> wout_seek TY cfg;
     RETURN (nd,info,A,F,W,U) })"

definition wlarge_call :: "'l::len2 itself \<Rightarrow> wparameters \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   wregion_data \<Rightarrow> (wshape_args \<times> wregion_data,ecost) nrest" where
  "wlarge_call TY pars Ps np M data = (case data of (info,A,F,W,U) \<Rightarrow> doN {
     (depth,fuel) \<leftarrow> wlimits TY info;
     cfg \<leftarrow> winto_seek TY info pars M fuel A;
     bc \<leftarrow> winto_drive TY info pars M (depth,fuel) F;
     (args,(cfg,W),U) \<leftarrow> wdrive_node TY bc Ps np M (cfg,W) U;
     A \<leftarrow> wout_seek TY cfg;
     F \<leftarrow> wout_drive TY bc;
     RETURN (args,info,A,F,W,U) })"

sepref_register "wsmall_call TYPE('l::len2)" "wlarge_call TYPE('l::len2)"

sepref_def wsmall_call_impl is "uncurry4 (PR_CONST (wsmall_call TYPE('l::len2)))"
  :: "(parameters_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_data_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a region_data_assn TYPE('l)"
  unfolding PR_CONST_def wsmall_call_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wlarge_call_impl is "uncurry4 (PR_CONST (wlarge_call TYPE('l::len2)))"
  :: "(parameters_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_data_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a shape_args_assn TYPE('l) \<times>\<^sub>a region_data_assn TYPE('l)"
  unfolding PR_CONST_def wlarge_call_def by sepref_solver

context nested_word_ram
begin

definition region_data where
  "region_data cutoff p data \<longleftrightarrow> (\<exists>W U. data=(scale_data cutoff,local_input,batch_input,W,U) \<and>
       split_memory p W \<and> batch_free p U)"

lemma region_data_mono: "increasing_memory (region_data cutoff)"
  unfolding region_data_def by (intro allI impI, elim exE conjE,
    intro exI conjI, assumption, erule split_memory_mono, assumption, erule batch_later, assumption)

abbreviation "small_prepare X \<equiv> build_price 1 X"
abbreviation "large_prepare X \<equiv> 2 + drive_time X"

lemma small_prepare_limit:
  assumes "0 < G.vol X"
  shows "small_prepare X \<le> 18003000 * Gr.tn * G.vol X"
proof -
  have a: "max 1 Gr.tn = Gr.tn" using Gr.nested_balance(1) by simp
  have lim: "build_rate 1 + 47 \<le> 18003000 * Gr.tn"
    using Gr.nested_balance(1) by (simp only: a distrib_right distrib_left mult_Suc mult.assoc; linarith)
  have "small_prepare X \<le> (build_rate 1 + 47) * G.vol X"
    using assms by (simp only: distrib_right; linarith)
  also have "\<dots> \<le> 18003000 * Gr.tn * G.vol X" by (rule mult_le_mono1[OF lim])
  finally show ?thesis .
qed

end

end
