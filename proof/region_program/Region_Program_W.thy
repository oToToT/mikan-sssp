section \<open>Running a signed trial and choosing the recursive correction\<close>
theory Region_Program_W
  imports "Mikan_Region_Step.Region_Step"
begin
hide_const (open) Correctness.cost

type_synonym region_in = "nat list \<times> nat \<times> nat \<times> wregion_ws"
type_synonym region_out = "nat list \<times> wregion_reply"
type_synonym region_rec = "region_in \<Rightarrow> (region_out, ecost) nrest"
abbreviation "region_in_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a region_ws_assn TY"
abbreviation "region_out_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a region_reply_assn TY"

definition wregion_arg :: "region_rec \<Rightarrow> wregion_callback" where
  "wregion_arg H vs n incoming env = H (vs,n,incoming,env)"

definition wregion_test :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> bool,ecost) nrest" where
  "wregion_test TY n incoming = doN {
     ASSERT (16 < max_snat LENGTH('l) \<and> 4*n < max_snat LENGTH('l));
     four \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     d \<leftarrow> wmin TY incoming four;
     small \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) n 16;
     shallow \<leftarrow> SPECc2 ''icmp_slt'' (<) d 2;
     stop \<leftarrow> SPECc2 ''or'' (\<or>) small shallow;
     RETURN (d,stop) }"

definition wregion_try :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wregion_ws
    \<Rightarrow> (wregion_reply \<times> bool,ecost) nrest" where
  "wregion_try TY vs n env = (case env of (gr,(mb,ix,mm,sq),z) \<Rightarrow> doN {
     ((bad,done,ls),mb,ix) \<leftarrow> wgs_trial TY gr vs n mb ix;
     RETURN ((bad,ls,gr,(mb,ix,mm,sq),z),done) })"

definition wregion_nonempty :: "'l::len2 itself \<Rightarrow> wregion_callback \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wregion_ws \<Rightarrow> (wregion_reply,ecost) nrest" where
  "wregion_nonempty TY F vs n incoming env = doN {
     (d,stop) \<leftarrow> wregion_test TY n incoming;
     ((bad,ls,env),done) \<leftarrow> wregion_try TY vs n env;
     MIf bad (RETURN (False,ls,env))
       (MIf done (RETURN (True,ls,env))
         (MIf stop (RETURN (False,ls,env))
           (doN { mop_free ls; wsplit_action TY F vs n d env }))) }"

definition wregion_body :: "'l::len2 itself \<Rightarrow> region_rec \<Rightarrow> region_rec" where
  "wregion_body TY H z = (case z of (vs,n,incoming,env) \<Rightarrow> doN {
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
     r \<leftarrow> MIf empty
       (doN { ls \<leftarrow> wmsetup_labels TY 0; RETURN (True,ls,env) })
       (wregion_nonempty TY (wregion_arg H) vs n incoming env);
     RETURN (vs,r) })"

sepref_register "wregion_test TYPE('l::len2)" "wregion_try TYPE('l::len2)"
sepref_def wregion_test_impl is "uncurry (PR_CONST (wregion_test TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wregion_test_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wregion_try_impl is "uncurry2 (PR_CONST (wregion_try TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a region_reply_assn TYPE('l) \<times>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wregion_try_def by sepref_solver

context
  fixes F :: wregion_callback and FI
  assumes F_rule:
    "(uncurry3 FI, uncurry3 (PR_CONST F)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_out_assn TYPE('l)"
begin

lemmas split_rec[sepref_fr_rules] = wsplit_action_impl.refine[OF F_rule]
sepref_register "wsplit_action TYPE('l::len2) F" "wregion_nonempty TYPE('l::len2) F"

sepref_def wregion_nonempty_impl is "uncurry3 (PR_CONST (wregion_nonempty TYPE('l::len2) F))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_reply_assn TYPE('l)"
  unfolding PR_CONST_def wregion_nonempty_def by sepref_solver

end

context
  fixes H :: region_rec and HI
  assumes H_rule [sepref_fr_rules]:
    "(HI, PR_CONST H) \<in> (region_in_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a region_out_assn TYPE('l)"
begin

sepref_register "PR_CONST H" "wregion_arg H"
sepref_def wregion_arg_impl is "uncurry3 (PR_CONST (wregion_arg H))"
  :: "(mnat_assn TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (region_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_out_assn TYPE('l)"
  unfolding PR_CONST_def wregion_arg_def
  apply (subst PR_CONST_def[of H, symmetric])
  by sepref_solver

lemmas region_call_rule[sepref_fr_rules] = wregion_nonempty_impl.refine[OF wregion_arg_impl.refine]
sepref_register region_rec_nonempty: "wregion_nonempty TYPE('l::len2) (wregion_arg H)"
sepref_register "wregion_body TYPE('l::len2) H"

sepref_def wregion_body_impl is "PR_CONST (wregion_body TYPE('l::len2) H)"
  :: "(region_in_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a region_out_assn TYPE('l)"
  unfolding PR_CONST_def wregion_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end

definition Kregion :: "(char list,nat) acost" where
  "Kregion = Knode_action + (Kgs_trial_total + (cost ''call'' 1 +
    (blk_wm + (cost ''mul'' 1 + (cost ''icmp_sle'' 1 + cost ''or'' 1)))))"
lemma region_parts:
  "Knode_action \<le> Kregion" "Kgs_trial_total \<le> Kregion" "cost ''call'' 1 \<le> Kregion"
  "blk_wm \<le> Kregion" "cost ''mul'' 1 \<le> Kregion" "cost ''icmp_sle'' 1 \<le> Kregion"
  "cost ''icmp_slt'' 1 \<le> Kregion" "cost ''or'' 1 \<le> Kregion"
  "cost ''if'' 1 \<le> Kregion" "cost ''icmp_eq'' 1 \<le> Kregion" "cost'_narray_new 0 \<le> Kregion"
  unfolding Kregion_def blk_wm_def by (fast intro: acost_le_trans_nat[OF dispatch_parts(3) node_action_parts(2)]
     acost_le_trans_nat[OF dispatch_parts(5) node_action_parts(2)]
     acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kregion: "wfR2 Kregion"
  by (simp add: Kregion_def wfR2_Knode_action wfR2_Kgs_trial_total blk_wm_def)

lemma wregion_test_bound:
  assumes fit: "16 < max_snat LENGTH('l::len2)" "4*n < max_snat LENGTH('l)"
  shows "wregion_test TYPE('l) n incoming \<le> SPECT (emb (\<lambda>r. r=(min incoming (4*n), n\<le>16 \<or> min incoming (4*n)<2))
       (lift_acost (5 *m Kregion)))"
  unfolding wregion_test_def
  apply (rule spec_assertK, use fit in simp)
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF specc2_K[OF region_parts(5)]], hypsubst)
   apply (rule spec_bindK[OF wmin_K[OF region_parts(4)]], hypsubst)
   apply (rule spec_bindK[OF specc2_K[OF region_parts(6)]], hypsubst)
   apply (rule spec_bindK[OF specc2_K[OF region_parts(7)]], hypsubst)
   apply (rule spec_bindK[OF specc2_K[OF region_parts(8)]], hypsubst)
   apply (rule spec_retK[where n=0], rule refl)
  by simp

context word_rows
begin

abbreviation "try_post c X p \<equiv> (\<lambda>((bad,ls,env),done).
  wgs_run_observe (bad,done,ls) = scheduled_trial c (scheduled_vertices X) \<and> solver_state c p env)"

context fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int" and TY :: "'l::len2 itself"
  assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> c u v" and fit: "work_max c < max_snat LENGTH('l)"
begin

lemma trial_fits:
  assumes X: "X\<subseteq>V"
  shows "N < max_snat LENGTH('l)" "2 * length (to True) + 1 < max_snat LENGTH('l)"
     "16 < max_snat LENGTH('l)" "2 * length (scheduled_vertices X) + mag (costs c) < max_snat LENGTH('l)"
     "4 * length (scheduled_vertices X) < max_snat LENGTH('l)"
  by (insert solver_ceiling(3)[OF fit] credit_bounds(1,2)[of c] room_rows(1)[of True] npos
      card_mono[OF finite_lessThan X] region_list(2)[OF X];
      unfold card_lessThan distrib_left; linarith)+

lemma wregion_try_bound:
  assumes X: "X\<subseteq>V" and env: "solver_state c p w"
  shows "wregion_try TYPE('l) (scheduled_vertices X) (length (scheduled_vertices X)) w \<le>
      SPECT (emb (try_post c X p) (lift_acost (trial_price X *m Kregion)))"
proof -
  interpret S: signed_rows N "st True" "to True" "eid True" "costs c" edges c
    by (rule solver_signed[OF low fit], assumption)
  obtain gr W z where w: "w=(gr,W,z)" by (cases w)
  obtain sq where sq: "length sq=N" "W=layer_data N sq" "gr=solver_graph c" "solver_data c p z"
    using env unfolding w node_memory_def layer_clear_def prod.case by blast
  have vs: "set (scheduled_vertices X)\<subseteq>V" by (simp only: region_list(1)[OF X] X)
  note t = spec_weaken[OF S.wgs_trial_bound[OF distinct_sorted_list_of_set vs trial_fits(1,2,3,4)[OF X]]
      costmult_mono_right[OF region_parts(2)]]
  show ?thesis unfolding w sq wregion_try_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF t, where b=0])
     subgoal premises pre for r
     proof -
       obtain bad success ls mb ix where r: "r=((bad,success,ls),mb,ix)" by (cases r) auto
       show ?thesis unfolding r prod.case
         apply (rule spec_retK)
         using pre sq(1,4) unfolding r wgs_trial_observe_def prod.case node_memory_def layer_clear_def
         by (simp only: prod.inject, blast)
     qed
    by simp
qed

end
end

end
