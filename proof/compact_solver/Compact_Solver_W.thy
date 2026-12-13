section \<open>The complete signed solver on compact arrays\<close>
theory Compact_Solver_W
  imports "Mikan_Final_Conditions.Final_Conditions"
begin
hide_const (open) Correctness.cost

definition wscale_plan :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> int \<times> int,ecost) nrest" where
  "wscale_plan TY n W sv = doN {
    ASSERT (4 < max_snat LENGTH('l) \<and> 4*n+4 < max_snat LENGTH('l));
    w \<leftarrow> wpub_bits TY n;
    r \<leftarrow> wpub_bits TY W;
    ASSERT (w+1 < max_snat LENGTH('l));
    h \<leftarrow> SPECc2 ''add'' (+) w 1;
    ASSERT (sv \<le> h);
    sb \<leftarrow> SPECc2 ''sub'' (-) h sv;
    ASSERT (r+sb < max_snat LENGTH('l));
    k \<leftarrow> SPECc2 ''add'' (+) r sb;
    a \<leftarrow> wfinish_power TY sb;
    x \<leftarrow> SPECc2 ''mul'' (*) 4 n;
    cap \<leftarrow> SPECc2 ''add'' (+) x 4;
    c \<leftarrow> wint cap;
    RETURN (sb,k,a,c) }"

definition wfind_price :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> wscale_params \<Rightarrow> int list
     \<Rightarrow> (scale_status,ecost) nrest" where
  "wfind_price TY n m k src pars sc = doN {
     ASSERT ((2::int) \<in> sints LENGTH('l) \<and> (-2::int) \<in> sints LENGTH('l));
     lo \<leftarrow> SPECc2 ''sub'' (-) (0::int) 2;
     skip \<leftarrow> wscale_ge TY m sc lo;
     MIf skip (doN { q \<leftarrow> wmsetup_labels TY n; RETURN (True,q) }) (wscale_loop TY n k src pars) }"

definition wlast_pass :: "'l::len2 itself \<Rightarrow> scale_source \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_status
     \<Rightarrow> (wpub_result,ecost) nrest" where
  "wlast_pass TY src sc Tl sb sv state =
    (case state of (ok,q) \<Rightarrow> case src of (n,m,v,rows,wl,ef,et) \<Rightarrow>
     case rows of (ms,(st,to,eid),other) \<Rightarrow> doN {
       ASSERT (3 < max_snat LENGTH('l));
       r \<leftarrow> MIf ok (doN {
         g \<leftarrow> wfinish_power TY sv;
         (lab,seen) \<leftarrow> wdijkstra_prog TY n st to sc q;
         mop_free seen;
         ds \<leftarrow> wfinish_decode TY n sb sv g lab q Tl;
         mop_free lab;
         RETURN (3,ds) }) (doN {
         marks \<leftarrow> mop_array_new bool1_assn False 0;
         labels \<leftarrow> wmsetup_labels TY 0;
         RETURN (1,marks,labels) });
       mop_free q;
       RETURN r })"

definition wcompact_solver :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> int list \<Rightarrow> int list
     \<Rightarrow> (wpub_result,ecost) nrest" where
  "wcompact_solver TY n m W sv src raw Tl = doN {
     (sb,k,a,c) \<leftarrow> wscale_plan TY n W sv;
     sc \<leftarrow> wfinish_scaled TY m raw a;
     state \<leftarrow> wfind_price TY n m k src (a,k,c) sc;
     r \<leftarrow> wlast_pass TY src sc Tl sb sv state;
     mop_free sc;
     RETURN r }"

sepref_register "wscale_plan TYPE('l::len2)" "wfind_price TYPE('l::len2)"
  "wlast_pass TYPE('l::len2)" "wcompact_solver TYPE('l::len2)"

sepref_def wscale_plan_impl is "uncurry2 (PR_CONST (wscale_plan TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a
       wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wscale_plan_def apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wfind_price_impl is "uncurry5 (PR_CONST (wfind_price TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
       (scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a scale_status_assn TYPE('l)"
  unfolding PR_CONST_def wfind_price_def apply (annot_sint_const "TYPE('l)") by sepref_solver

sepref_def wlast_pass_impl is "uncurry5 (PR_CONST (wlast_pass TYPE('l::len2)))"
  :: "(scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_status_assn TYPE('l))\<^sup>d
        \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wlast_pass_def apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wcompact_solver_impl is "uncurry6 (PR_CONST (wcompact_solver TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
       (scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wcompact_solver_def by sepref_solver

definition Kcompact :: "(char list,nat) acost" where
  "Kcompact = Kscale + (Klevel + (Kpub_finish0 + (Kscale_ge + Kd)))"

lemma compact_parts:
  "Kscale \<le> Kcompact" "Klevel \<le> Kcompact" "Kpub_finish0 \<le> Kcompact"
  "Kscale_ge \<le> Kcompact" "Kd \<le> Kcompact"
  unfolding Kcompact_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kcompact: "wfR2 Kcompact"
  unfolding Kcompact_def by (simp add: wfR2_Kscale wfR2_Klevel wfR2_Kpub_finish0 wfR2_Kscale_ge wfR2_Kd)

lemmas compact_f = costmult_mono_right[OF compact_parts(3)]
lemmas compact_b = costmult_mono_right[OF compact_parts(2)]
lemmas compact_s = costmult_mono_right[OF compact_parts(1)]
lemmas compact_if = acost_le_trans_nat[OF Kpub_finish0_parts(11) compact_parts(3)]
lemmas compact_sub = specc2_K[OF acost_le_trans_nat[OF Kpub_finish0_parts(9) compact_parts(3)]]
lemmas compact_add = specc2_K[OF acost_le_trans_nat[OF Kpub_finish0_parts(8) compact_parts(3)]]
lemmas compact_mul = specc2_K[OF acost_le_trans_nat[OF Kpub_finish0_parts(7) compact_parts(3)]]

definition compact_cost :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "compact_cost n m v W k = scales_cost n m v k + tdrun_bound n m + 21*n + 9 * m + bits W + 32"

context scale_machine
begin

lemma scale_plan_bound:
  "wscale_plan TYPE('l) N W H.G.saved \<le>
   SPECT (emb (\<lambda>x. x=(shift_count,round_count,H.G.a,4*int N+4))
      (lift_acost ((bits N + bits W + 8) *m Kcompact)))"
proof -
  note a = spec_weaken[OF level_bits[OF fits(4,8)] compact_b]
  note b = spec_weaken[OF level_bits[OF fits(7,8)] compact_b]
  note pow = spec_weaken[OF wfinish_power_K[OF shift_fits[OF scale_shifts(5)] scale_shifts(5)] compact_f]
  have f: "4 < max_snat LENGTH('l) \<and> 4*N+4 < max_snat LENGTH('l)"
    "bits N + 1 < max_snat LENGTH('l)" "H.G.saved \<le> bits N+1"
    using fits(6) scale_shifts(3) H.G.certified_bits(1) by auto
  show ?thesis unfolding wscale_plan_def wint_def nres_bind_left_identity
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF f(1)])
     apply (rule spec_bindK[OF a], hypsubst)
     apply (rule spec_bindK[OF b], hypsubst)
     apply (rule spec_assertK[OF f(2)])
     apply (rule spec_bindK[OF compact_add], hypsubst)
     apply (rule spec_assertK[OF f(3)])
     apply (rule spec_bindK[OF compact_sub], hypsubst)
     apply (simp only: Suc_eq_plus1[symmetric])
     apply (rule spec_assertK[OF scale_shifts(1)])
     apply (rule spec_bindK[OF compact_add], hypsubst)
     apply (rule spec_bindK[OF pow], hypsubst)
     apply (rule spec_bindK[OF compact_mul], hypsubst)
     apply (rule spec_bindK[OF compact_add], hypsubst)
     apply (rule spec_retK[where n=0], simp)
    by simp
qed

lemma find_price_bound:
  "wfind_price TYPE('l) N arc_count round_count scale_data scale_parameters H.scaled \<le>
     SPECT (emb prepared_price (lift_acost ((1+(4*arc_count+1+(scales_cost N arc_count volume round_count+1))) *m Kcompact)))"
proof -
  have len: "length H.scaled=arc_count" by (simp add: raw_length)
  have signed: "(2::int) \<in> sints LENGTH('l) \<and> (-2::int) \<in> sints LENGTH('l)"
    by (intro conjI wsints) (use fits(8) in simp_all)
  note check = spec_weaken[OF wscale_ge_spec[OF fits(5) len] costmult_mono_right[OF compact_parts(4)]]
  note new = spec_weaken[OF wfinish_setup_K compact_f]
  note lp = spec_weaken[OF loop_bound compact_s]
  show ?thesis unfolding wfind_price_def
    apply (rule spec_assertK[OF signed])
    apply (rule spec_bindK[OF compact_sub], hypsubst)
    apply (simp only: diff_0)
    apply (rule spec_bindK[OF check], hypsubst)
    apply (rule mif_K[OF _ _ compact_if])
    subgoal premises skip
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF new], hypsubst, rule spec_retK[where n=0], rule idle_price[OF skip])
      by (simp add: scales_cost_def)
    subgoal by (rule spec_postK[OF lp], rule loop_price, assumption+)
    done
qed

end

context scale_machine
begin

definition compact_answer where
  "compact_answer x \<longleftrightarrow> (\<exists>r. grid_answer=Some r \<and> wpub_finish_rel N x r)"

lemma last_success:
  assumes got: "result_price=Some p"
    and run: "drun N (st True) (to True) H.scaled (H.price p)=Some (lab,fin,[])"
  shows "compact_answer (3,replicate N True,map (decode_one p lab) [0..<N])"
proof -
  have ans: "grid_answer=Some (Distances (map (\<lambda>i. Some (decode_one p lab i)) [0..<N]))"
    unfolding grid_answer_def solve_with_correction_def H.finish_heap_def
    by (simp only: got option.case run option.map prod.case comp_apply map_map comp_def)
  show ?thesis unfolding compact_answer_def
    by (rule exI, rule conjI[OF ans], rule wpub_finish_rel_finite)
qed

lemma last_bound:
  assumes got: "prepared_price state"
  shows "wlast_pass TYPE('l) scale_data H.scaled representatives shift_count H.G.saved state \<le>
    SPECT (emb compact_answer (lift_acost ((tdrun_bound N arc_count+19*N+6) *m Kcompact)))"
proof -
  obtain ok q where state: "state=(ok,q)" by (cases state)
  have f: "3<max_snat LENGTH('l)" using fits(6) by arith
  note pow = spec_weaken[OF wfinish_power_K[OF shift_fits[OF scale_shifts(6)] scale_shifts(6)] compact_f]
  have price: "prepared_price (ok,q)" using got by (simp only: state)
  show ?thesis
    unfolding state wlast_pass_def prod.case mop_free_def nres_bind_left_identity f_nres_bind_right_identity nres_bind_right_identity
    apply (rule spec_assertK[OF f])
    apply (rule spec_moreK)
     apply (rule mif_K[where n="1+(tdrun_bound N arc_count + (19*N+4+0))", OF _ _ compact_if])
     subgoal premises ok
     proof -
       obtain p where p: "q=H.price p" "result_price=Some p" "\<forall>u<N. mag (p u) \<le> M"
         using price ok by (simp only: prepared_price_def prod.case if_True; fast)
       note pre = finish_input[OF p(2,3)]
       note run = spec_weaken[OF final_pass[OF pre, unfolded rows_full] costmult_mono_right[OF compact_parts(5)]]
       show ?thesis unfolding p(1)
         apply (rule spec_bindK[OF pow], hypsubst)
         apply (rule spec_bindK[OF run])
         subgoal for _ x
           apply (cases x, simp only: prod.case)
           subgoal premises r for lab fin
             apply (rule spec_bindK[OF spec_weaken[OF finish_decode[OF pre r(1) p(3)] compact_f]], hypsubst)
             by (rule spec_retK, rule last_success[OF p(2) r(1)])
           done
         done
     qed
     subgoal premises bad
     proof -
       have none: "result_price=None" using price bad by (simp add: prepared_price_def)
       have ans: "grid_answer=Some Negative_Cycle"
         by (simp only: grid_answer_def solve_with_correction_def none option.case)
       have a: "compact_answer (1,ms,ls)" for ms ls unfolding compact_answer_def
         by (rule exI, rule conjI[OF ans], rule wpub_finish_rel_negative)
       note marks = spec_weaken[OF array_new_spec narray_new_K[OF
           acost_le_trans_nat[OF Kpub_finish0_parts(3) compact_parts(3)]]]
       note lab = spec_weaken[OF wfinish_setup_K compact_f]
       show ?thesis
         apply (rule spec_moreK)
          apply (rule spec_bindK[OF marks], hypsubst)
          apply (rule spec_bindK[OF lab], hypsubst)
          apply (rule spec_retK[where n=0], rule a)
         by arith
     qed
    by arith
qed

lemma compact_factor_fits:
  assumes "8 * ((v::nat) + 4) < bound"
  shows "v < bound"
proof -
  have h: "v+4 \<le> 8*(v+4)" by (rule le_trans[OF _ mult_le_mono1[of 1 8]]) simp_all
  show ?thesis by (rule le_less_trans[OF le_add1 le_less_trans[OF h assms]])
qed

theorem compact_bound:
  "wcompact_solver TYPE('l) N arc_count W H.G.saved scale_data raw representatives \<le>
     SPECT (emb compact_answer
       (lift_acost (compact_cost N arc_count volume W round_count *m Kcompact)))"
proof -
  have weights: "H.G.a*z \<in> sints LENGTH('l)" if z: "z\<in>set raw" for z
    by (rule scale_mag_fits[OF finish_weights[OF z] compact_factor_fits[OF fits(3)]])
  have mul: "wfinish_scaled TYPE('l) arc_count raw H.G.a \<le>
    SPECT (emb (\<lambda>x. x=H.scaled) (lift_acost ((5 * arc_count+2) *m Kcompact)))"
    by (rule spec_weaken[OF wfinish_scaled_K[OF fits(5) raw_length[symmetric]] compact_f], rule weights, assumption)
  show ?thesis unfolding wcompact_solver_def mop_free_def nres_bind_left_identity f_nres_bind_right_identity nres_bind_right_identity
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF scale_plan_bound], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF mul], hypsubst)
     apply (rule spec_bindK[OF find_price_bound], rule last_bound, assumption)
    using bits_le[of N] unfolding compact_cost_def by arith
qed

lemmas compact_llvm = llvm_costed_refinement[OF
  wcompact_solver_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] compact_bound]

end

ML_val \<open>if null (Thm_Deps.all_oracles @{thms scale_machine.compact_llvm}) then () else error "Oracle"\<close>

end
