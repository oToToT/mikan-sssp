section \<open>Allocating, running and releasing a complete correction\<close>
theory Correction_W
  imports "Mikan_Region_Solver.Region_Solver"
          "Mikan_Scratch_Time.Scratch_Time"
          "Mikan_Correction_Rows.Correction_Rows_W"
begin
hide_const (open) Correctness.cost

definition winitial_vertices :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "winitial_vertices TY n = nmap TY (snat_assn' TY) 0 n (\<lambda>i. RETURN i)"

definition wprepare_region :: "'l::len2 itself \<Rightarrow> row_dims \<Rightarrow> correction_input \<Rightarrow> int list \<Rightarrow> nat list
   \<Rightarrow> (wregion_ws,ecost) nrest" where
  "wprepare_region TY dims rows cst table = doN {
     g \<leftarrow> wrows_main TY dims rows cst;
     loc \<leftarrow> wrows_local TY dims rows cst table;
     seeds \<leftarrow> wrows_seeds TY dims rows;
     bat \<leftarrow> wrows_batch TY dims rows cst table;
     (case dims of (info,_,n2,_,_,_,_,cap,_) \<Rightarrow>
       case info of (n,z,w,L,b,e,t,cut) \<Rightarrow> doN {
         layer \<leftarrow> wnew_layer TY n;
         local_ws \<leftarrow> wnew_local TY n z cap;
         batch_ws \<leftarrow> wnew_batch TY n n2 z cap seeds;
         RETURN (g,layer,(n,z,w,L,b,e,t,cut),loc,bat,local_ws,batch_ws) }) }"

definition wfinish_region :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wregion_ws \<Rightarrow> (unit,ecost) nrest" where
  "wfinish_region TY n env = (case env of (g,layer,_,loc,bat,local_ws,batch_ws) \<Rightarrow> doN {
      wrows_dispose TY g loc bat;
      wdrop_layer TY n layer;
      wdrop_local TY n local_ws;
      wdrop_batch TY n batch_ws })"

definition wcorrection :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> correction_input \<Rightarrow> int list
    \<Rightarrow> (bool \<times> int list,ecost) nrest" where
  "wcorrection TY n m v rows cst = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 4*n < max_snat LENGTH('l));
     (dims,table) \<leftarrow> wrow_sizes TY n m v;
     env \<leftarrow> wprepare_region TY dims rows cst table;
     vs \<leftarrow> winitial_vertices TY n;
     d \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     (vs,ok,ls,env) \<leftarrow> wregion TY (vs,n,d,env);
     mop_free vs;
     wfinish_region TY n env;
     RETURN (ok,ls) }"

lemmas [sepref_fr_rules] = wregion_refine
sepref_register "winitial_vertices TYPE('l::len2)" "wprepare_region TYPE('l::len2)"
   "wfinish_region TYPE('l::len2)" "wregion TYPE('l::len2)" "wcorrection TYPE('l::len2)"

sepref_def winitial_vertices_impl is "PR_CONST (winitial_vertices TYPE('l::len2))"
  :: "(wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def winitial_vertices_def nmap_def wfor_def nres_bind_left_identity
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wprepare_region_impl is "uncurry3 (PR_CONST (wprepare_region TYPE('l::len2)))"
  :: "(dims_assn TYPE('l))\<^sup>k *\<^sub>a (correction_input_assn TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_ws_assn TYPE('l)"
  unfolding PR_CONST_def wprepare_region_def by sepref_solver

sepref_def wfinish_region_impl is "uncurry (PR_CONST (wfinish_region TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wfinish_region_def by sepref_solver

sepref_def wcorrection_impl is "uncurry4 (PR_CONST (wcorrection TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (correction_input_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wcorrection_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

definition Kcorrection :: "(char list,nat) acost" where
  "Kcorrection = Kregion + (Klevel + (Kpad + Kscratch))"
lemma correction_parts: "Kregion \<le> Kcorrection" "Klevel \<le> Kcorrection"
    "Kpad \<le> Kcorrection" "Kscratch \<le> Kcorrection" "cost ''mul'' 1 \<le> Kcorrection" "Kflat_copy \<le> Kcorrection"
  unfolding Kcorrection_def by (fast intro: pad_parts(2) region_parts(5)
    acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kcorrection: "wfR2 Kcorrection"
  by (simp add: Kcorrection_def wfR2_Kregion wfR2_Klevel wfR2_Kpad wfR2_Kscratch)

lemma initial_vertices:
  assumes "n < max_snat LENGTH('l::len2)"
  shows "winitial_vertices TYPE('l) n \<le>
    SPECT (emb (\<lambda>r. r=[0..<n]) (lift_acost ((2*n+1) *m Kflat_copy)))"
proof -
  have M: "simr (=) Kflat_copy (tmap 1 id [0..<n]) (winitial_vertices TYPE('l) n)"
  proof (unfold winitial_vertices_def, rule tmap_sim[OF _ assms, where B=mop_array_nth_cost])
    show "n=length [0..<n]" by simp
    show "i<n \<Longrightarrow> RETURNT i \<le> SPECT (emb (\<lambda>r. r = id ([0..<n] ! i)) (lift_acost mop_array_nth_cost))" for i
      using spec_retK[where n=1 and K=mop_array_nth_cost and x=i and P="\<lambda>r. r=id([0..<n]!i)"] by simp
    show "wfR2 mop_array_nth_cost" by simp
    show "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy" by (rule Kflat_copy_loop)
    show "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m Kflat_copy" by (rule Kflat_copy_alloc)
  qed
  show ?thesis using M unfolding simr_def tmap_eq tick_simps by (simp add: mult_2)
qed

end
