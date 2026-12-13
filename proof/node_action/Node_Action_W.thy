section \<open>Choosing, building and executing the recursive node\<close>
theory Node_Action_W
  imports "Mikan_Call_Time.Call_Time"
begin
hide_const (open) Correctness.cost

type_synonym wregion_ws = "wregion_data node_ws"
type_synonym wregion_callback = "wregion_ws wbsolve_callback"
type_synonym wregion_reply = "wregion_data node_reply"
abbreviation "region_ws_assn TY \<equiv> node_ws_assn TY (region_data_assn TY)"
abbreviation "region_reply_assn TY \<equiv> node_out_assn TY (region_data_assn TY)"

definition wcall_config :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wregion_data
  \<Rightarrow> (wparameters \<times> bool \<times> nat,ecost) nrest" where
  "wcall_config TY vs n d data = (case data of (info,(_,ms,_),_) \<Rightarrow> doN {
     pars \<leftarrow> wparameters TY info d;
     (case info of (_,_,_,_,_,_,_,cutoff) \<Rightarrow> doN {
        (on,M) \<leftarrow> wgrid_gate TY ms vs n cutoff;
        RETURN (pars,on,M) }) })"

definition wsmall_action :: "'l::len2 itself \<Rightarrow> wregion_callback \<Rightarrow> wparameters \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wregion_ws \<Rightarrow> (wregion_reply,ecost) nrest" where
  "wsmall_action TY F pars vs n M env = (case env of (g,W,data) \<Rightarrow> doN {
     (nd,data) \<leftarrow> wsmall_call TY pars vs n M data;
     wrun_short TY F vs n nd (g,W,data) })"

definition wlarge_action :: "'l::len2 itself \<Rightarrow> wregion_callback \<Rightarrow> wparameters \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wregion_ws \<Rightarrow> (wregion_reply,ecost) nrest" where
  "wlarge_action TY F pars vs n M env = (case env of (g,W,data) \<Rightarrow> doN {
     (args,data) \<leftarrow> wlarge_call TY pars vs n M data;
     wrun_grid TY F vs n args (g,W,data) })"

definition wsplit_action :: "'l::len2 itself \<Rightarrow> wregion_callback \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wregion_ws \<Rightarrow> (wregion_reply,ecost) nrest" where
  "wsplit_action TY F vs n d env = (case env of (g,W,data) \<Rightarrow> doN {
     (pars,on,M) \<leftarrow> wcall_config TY vs n d data;
     MIf on (wlarge_action TY F pars vs n M (g,W,data))
       (wsmall_action TY F pars vs n M (g,W,data)) })"

sepref_register "wcall_config TYPE('l::len2)"

sepref_def wcall_config_impl is "uncurry3 (PR_CONST (wcall_config TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_data_assn TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a parameters_assn TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a wbcw TYPE('l)"
  unfolding PR_CONST_def wcall_config_def by sepref_solver

context
  fixes F :: wregion_callback and FI
  assumes F_rule:
    "(uncurry3 FI, uncurry3 (PR_CONST F)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a region_reply_assn TYPE('l)"
begin

lemmas action_refines[sepref_fr_rules] =
  wrun_short_impl.refine[OF F_rule] wrun_grid_impl.refine[OF F_rule]

sepref_register "wrun_short TYPE('l::len2) F" "wrun_grid TYPE('l::len2) F"
  "wsmall_action TYPE('l::len2) F" "wlarge_action TYPE('l::len2) F" "wsplit_action TYPE('l::len2) F"

sepref_def wsmall_action_impl is "uncurry4 (PR_CONST (wsmall_action TYPE('l::len2) F))"
  :: "(parameters_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_reply_assn TYPE('l)"
  unfolding PR_CONST_def wsmall_action_def by sepref_solver

sepref_def wlarge_action_impl is "uncurry4 (PR_CONST (wlarge_action TYPE('l::len2) F))"
  :: "(parameters_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_reply_assn TYPE('l)"
  unfolding PR_CONST_def wlarge_action_def by sepref_solver

sepref_def wsplit_action_impl is "uncurry3 (PR_CONST (wsplit_action TYPE('l::len2) F))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_reply_assn TYPE('l)"
  unfolding PR_CONST_def wsplit_action_def by sepref_solver

end

definition Knode_action :: "(char list,nat) acost" where
  "Knode_action = Kdrive_node + (Kdispatch + Kgrid_gate)"
lemma node_action_parts:
  "Kdrive_node \<le> Knode_action" "Kdispatch \<le> Knode_action" "Kgrid_gate \<le> Knode_action"
  "Kbatch_setup \<le> Knode_action"
  unfolding Knode_action_def by (fast intro: drive_parts acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Knode_action: "wfR2 Knode_action"
  by (simp add: Knode_action_def wfR2_Kdrive_node wfR2_Kdispatch wfR2_Kgrid_gate)

end
