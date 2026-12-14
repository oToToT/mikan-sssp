section \<open>Two correction attempts per bit in a timed LLVM loop\<close>
theory Cycle_Loop_W
  imports "Mikan_Cycle_Attempt.Cycle_Attempt_W" "Mikan_Compact_Solver.Compact_Solver_W"
begin
hide_const (open) Correctness.cost

definition wprobe_bit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> witness_status
    \<Rightarrow> (witness_status,ecost) nrest" where
  "wprobe_bit TY n src pars i state =
    (case state of (h,q) \<Rightarrow> case pars of (a,k,cap) \<Rightarrow> doN {
      ASSERT (i\<le>k);
      t \<leftarrow> SPECc2 ''sub'' (-) k i;
      ASSERT (1\<le>t);
      j \<leftarrow> SPECc2 ''sub'' (-) t 1;
      ASSERT (h+h \<in> sints LENGTH('l));
      d \<leftarrow> SPECc2 ''add'' (+) h h;
      z \<leftarrow> wprobe_double TY n q;
      mop_free q;
      mid \<leftarrow> wprobe_try TY src (a,j,cap) (d,z);
      wprobe_try TY src (a,j,cap) mid })"

definition wprobe_loop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> wscale_params
       \<Rightarrow> (witness_status,ecost) nrest" where
  "wprobe_loop TY n k src pars = doN {
      ASSERT ((2::int) \<in> sints LENGTH('l));
      q \<leftarrow> mop_array_new (sint_assn' TY) (0::int) n;
      wfor TY 0 k (wprobe_bit TY n src pars) (2,q) }"

sepref_register "wprobe_bit TYPE('l::len2)" "wprobe_loop TYPE('l::len2)"

sepref_def wprobe_bit_impl is "uncurry4 (PR_CONST (wprobe_bit TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (witness_status_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a witness_status_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_bit_def apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wprobe_loop_impl is "uncurry3 (PR_CONST (wprobe_loop TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_source_assn TYPE('l))\<^sup>k *\<^sub>a
      (wscale_params_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a witness_status_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_loop_def wfor_def
  apply (annot_sint_const "TYPE('l)")
  apply (annot_snat_const "TYPE('l)") by sepref_solver

definition probe_bit_cost where
  "probe_bit_cost n m v = 1+(1+(1+((2*n+1)+(attempt_cost n m v+attempt_cost n m v))))"

definition probe_loop_cost where
  "probe_loop_cost n m v k = n+1+(k*(probe_bit_cost n m v+1)+1)"

context scale_rows
begin

definition probe_inv :: "nat \<Rightarrow> witness_status \<Rightarrow> bool" where
  "probe_inv i state \<longleftrightarrow>
    (\<exists>h p. state=(h,H.price p) \<and> S.threshold_state (ccount-i) h p \<and> trial_size i 2 h p)"

lemma start_probe: "probe_inv 0 (2, replicate N 0)"
proof -
  have pr: "H.price (\<lambda>_.0) = replicate N 0" by (simp add: map_replicate_const)
  show ?thesis unfolding probe_inv_def by (intro exI[of _ 2] exI[of _ "\<lambda>_.0"])
    (simp only: pr size_initial diff_zero S.initial_state[unfolded card_lessThan] simp_thms)
qed

end

context cycle_machine
begin

abbreviation "loop_parameters \<equiv> cycle_params ccount"

lemma probe_bit_bound:
  assumes i: "i<ccount" and inv: "probe_inv i state"
  shows "wprobe_bit TYPE('l) N scale_data loop_parameters i state \<le>
    SPECT (emb (probe_inv (Suc i)) (lift_acost (probe_bit_cost N arc_count volume *m Kattempt)))"
proof -
  let ?j="ccount-Suc i"
  have cut: "ccount-i=Suc ?j" "1\<le>ccount-i" "?j \<le> ccount" "ccount-i-1=?j" using i by arith+
  obtain h p where z: "state=(h,H.price p)" "S.threshold_state (Suc ?j) h p" "trial_size i 2 h p"
    using inv unfolding probe_inv_def cut(1) by blast
  obtain h1 p1 where a: "S.probe ?j (2*h) (\<lambda>u.2*p u)=(h1,p1)"
    by (cases "S.probe ?j (2*h) (\<lambda>u.2*p u)")
  obtain h2 p2 where b: "S.probe ?j h1 p1=(h2,p2)"
    by (cases "S.probe ?j h1 p1")
  have ok: "S.admissible_price (Suc ?j) h p" using z(2) unfolding S.threshold_state_def by blast
  note p0 = S.double_price[OF ok]
  have p1: "S.admissible_price ?j h1 p1" using S.valid_probe[OF p0 a] by blast
  have s0: "trial_size (Suc i) (Suc 3) (2*h) (\<lambda>u.2*p u)" using size_double[OF z(3)] by simp
  have s1: "trial_size (Suc i) (Suc 2) h1 p1" using size_probe[OF p0 s0 a] by simp
  have s2: "trial_size (Suc i) 2 h2 p2" by (rule size_probe[OF p1 s1 b])
  have h: "h+h \<in> sints LENGTH('l)"
    using cfits_low(2)[OF cycle_magnitudes(1)[OF z(3) less_imp_le[OF i]]] by (simp only: mult_2)
  have hh: "h+h = 2*h" by simp
  note double = spec_weaken[OF probe_double[OF z(3) less_imp_le[OF i]] costmult_mono_right[OF attempt_parts(2)]]
  note first = try_bound[OF p0 s0 Suc_leI[OF i] cut(3), unfolded a prod.case]
  note second = try_bound[OF p1 s1 Suc_leI[OF i] cut(3), unfolded b prod.case]
  have step: "probe_inv (Suc i) (h2,H.price p2)" unfolding probe_inv_def
    by (intro exI[of _ h2] exI[of _ p2] conjI refl S.threshold_step[OF z(2) a b] s2)
  show ?thesis unfolding z(1) wprobe_bit_def prod.case probe_bit_cost_def mop_free_def nres_bind_left_identity
    apply (rule spec_assertK[OF less_imp_le[OF i]])
    apply (rule spec_bindK[OF specc2_K[OF attempt_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF cut(2)])
    apply (rule spec_bindK[OF specc2_K[OF attempt_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF h])
    apply (rule spec_bindK[OF specc2_K[OF attempt_parts(6)]], hypsubst)
    apply (rule spec_bindK[OF double], hypsubst)
    apply (simp only: cut(4) hh)
    apply (rule spec_bindK[OF first], hypsubst)
    by (rule spec_postK[OF second], hypsubst, rule step)
qed

theorem probe_loop_bound:
  "wprobe_loop TYPE('l) N ccount scale_data loop_parameters \<le>
    SPECT (emb (probe_inv ccount) (lift_acost (probe_loop_cost N arc_count volume ccount *m Kattempt)))"
proof -
  let ?c = "probe_bit_cost N arc_count volume"
  have paid: "?c *m Kattempt + for_it_cost \<le> (?c+1) *m Kattempt"
    unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl attempt_parts(8)])
  have lp: "wfor TYPE('l) 0 ccount (wprobe_bit TYPE('l) N scale_data loop_parameters) (2,replicate N 0) \<le>
    SPECT (emb (probe_inv ccount)
      (lift_acost ((sum_list (map (\<lambda>_. ?c+1) [0..<ccount])+1) *m Kattempt)))"
    by (rule wfor_nrule[where I=probe_inv and C="\<lambda>_. ?c *m Kattempt", OF zero_le cycle_shifts(1) start_probe])
      (rule wfR2_costmult[OF wfR2_Kattempt], rule probe_bit_bound, assumption+, rule paid, rule attempt_parts(9))
  note new = spec_weaken[OF array_new_spec narray_new_K[OF attempt_parts(7)]]
  show ?thesis unfolding wprobe_loop_def probe_loop_cost_def
    apply (rule spec_assertK, rule wsints, use fits(8) in simp)
    apply (rule spec_bindK[OF new], hypsubst)
    using lp by (simp only: sum_list_triv length_upt diff_zero mult.commute of_nat_id)
qed

lemmas probe_loop_llvm = llvm_costed_refinement[OF
  wprobe_loop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] probe_loop_bound]

end

definition wthreshold_plan :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int \<times> int,ecost) nrest" where
  "wthreshold_plan TY n W = doN {
    ASSERT (4 < max_snat LENGTH('l) \<and> 4*n+4 < max_snat LENGTH('l));
    w \<leftarrow> wpub_bits TY n;
    r \<leftarrow> wpub_bits TY W;
    ASSERT (2+3*w < max_snat LENGTH('l));
    z \<leftarrow> SPECc2 ''mul'' (*) 3 w;
    b \<leftarrow> SPECc2 ''add'' (+) 2 z;
    ASSERT (r+b < max_snat LENGTH('l));
    k \<leftarrow> SPECc2 ''add'' (+) r b;
    a \<leftarrow> wfinish_power TY b;
    x \<leftarrow> SPECc2 ''mul'' (*) 4 n;
    cap \<leftarrow> SPECc2 ''add'' (+) x 4;
    c \<leftarrow> wint cap;
    RETURN (k,a,c) }"

definition wthreshold_final :: "'l::len2 itself \<Rightarrow> scale_source \<Rightarrow> int \<Rightarrow> int \<Rightarrow> witness_status
    \<Rightarrow> (int list,ecost) nrest" where
  "wthreshold_final TY src a cap state = (case src of (n,m,v,rows,wl,ef,et) \<Rightarrow>
    case state of (h,q) \<Rightarrow> doN {
      ASSERT ((2::int) \<in> sints LENGTH('l) \<and> h-2 \<in> sints LENGTH('l));
      t \<leftarrow> SPECc2 ''sub'' (-) h (2::int);
      c \<leftarrow> wprobe_fill TY wl ef et q a 0 cap t m;
      mop_free q;
      RETURN c })"

definition wthreshold_rows :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scale_source \<Rightarrow> (int list,ecost) nrest" where
  "wthreshold_rows TY n W src = doN {
     (k,a,cap) \<leftarrow> wthreshold_plan TY n W;
     state \<leftarrow> wprobe_loop TY n k src (a,k,cap);
     wthreshold_final TY src a cap state }"

sepref_register "wthreshold_plan TYPE('l::len2)" "wthreshold_final TYPE('l::len2)" "wthreshold_rows TYPE('l::len2)"

sepref_def wthreshold_plan_impl is "uncurry (PR_CONST (wthreshold_plan TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a
       wbcw TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wthreshold_plan_def apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wthreshold_final_impl is "uncurry3 (PR_CONST (wthreshold_final TYPE('l::len2)))"
  :: "(scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
       (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (witness_status_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wthreshold_final_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)") by sepref_solver

sepref_def wthreshold_rows_impl is "uncurry2 (PR_CONST (wthreshold_rows TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_source_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wthreshold_rows_def by sepref_solver

definition Kthreshold :: "(char list,nat) acost" where
  "Kthreshold = Kcompact + Kattempt"

lemma threshold_parts: "Kcompact \<le> Kthreshold" "Kattempt \<le> Kthreshold"
  unfolding Kthreshold_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kthreshold: "wfR2 Kthreshold"
  unfolding Kthreshold_def by (simp add: wfR2_Kcompact wfR2_Kattempt)

definition threshold_cost where
  "threshold_cost n m v W = (bits n + bits W + 8) +
    (probe_loop_cost n m v (bits W + cycle_bits n) + (1+(2 * m+1)))"

context cycle_machine
begin

lemma threshold_plan:
  "wthreshold_plan TYPE('l) N W \<le>
   SPECT (emb (\<lambda>x. x=(ccount,cmult,4*int N+4))
      (lift_acost ((bits N + bits W + 8) *m Kcompact)))"
proof -
  note a = spec_weaken[OF level_bits[OF fits(4,8)] compact_b]
  note b = spec_weaken[OF level_bits[OF fits(7,8)] compact_b]
  note pow = spec_weaken[OF wfinish_power_K[OF shift_fits[OF cycle_shifts(4)] cycle_shifts(4)] compact_f]
  have f: "4 < max_snat LENGTH('l) \<and> 4*N+4 < max_snat LENGTH('l)" using fits(6) by auto
  show ?thesis unfolding wthreshold_plan_def wint_def nres_bind_left_identity
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF f])
     apply (rule spec_bindK[OF a], hypsubst)
     apply (rule spec_bindK[OF b], hypsubst)
     apply (rule spec_assertK[OF cycle_shifts(3)[unfolded cycle_bits_def]])
     apply (rule spec_bindK[OF compact_mul], hypsubst)
     apply (rule spec_bindK[OF compact_add], hypsubst)
     apply (simp only: cycle_bits_def[symmetric])
     apply (rule spec_assertK[OF cycle_shifts(1)])
     apply (rule spec_bindK[OF compact_add], hypsubst)
     apply (rule spec_bindK[OF pow], hypsubst)
     apply (rule spec_bindK[OF compact_mul], hypsubst)
     apply (rule spec_bindK[OF compact_add], hypsubst)
     apply (rule spec_retK[where n=0], simp)
    by simp
qed

definition threshold_result where
  "threshold_result cs \<longleftrightarrow> (\<exists>h p. S.threshold_state 0 h p \<and> cs = costs (S.probe_cost 0 h p))"

lemma threshold_final:
  assumes ok: "probe_inv ccount state"
  shows "wthreshold_final TYPE('l) scale_data cmult (4*int N+4) state \<le>
    SPECT (emb threshold_result (lift_acost ((1+(2*arc_count+1)) *m Kattempt)))"
proof -
  have diff: "ccount-ccount=0" by simp
  obtain h p where q: "state=(h,H.price p)" "S.threshold_state 0 h p" "trial_size ccount 2 h p"
    using ok[unfolded probe_inv_def diff] by (elim exE conjE) (rule that, assumption+)
  note t = cfits_low(3)[OF cycle_magnitudes(1)[OF q(3) order_refl]]
  note row = spec_weaken[OF probe_row[OF q(3) order_refl zero_le] costmult_mono_right[OF attempt_parts(2)]]
  show ?thesis unfolding wthreshold_final_def q(1) prod.case wprobe_fill_def mop_free_def
      nres_bind_left_identity f_nres_bind_right_identity nres_bind_right_identity
    apply (rule spec_assertK, intro conjI, rule wsints, use fits(8) in simp, rule t)
    apply (rule spec_bindK[OF specc2_K[OF attempt_parts(4)]], hypsubst)
    by (rule spec_postK[OF row], hypsubst) (unfold threshold_result_def, intro exI[of _ h] exI[of _ p] conjI q(2) refl)
qed

theorem threshold_bound:
  "wthreshold_rows TYPE('l) N W scale_data \<le>
    SPECT (emb threshold_result (lift_acost (threshold_cost N arc_count volume W *m Kthreshold)))"
proof -
  note a = spec_weaken[OF threshold_plan costmult_mono_right[OF threshold_parts(1)]]
  note b = spec_weaken[OF probe_loop_bound costmult_mono_right[OF threshold_parts(2)]]
  show ?thesis unfolding wthreshold_rows_def threshold_cost_def
    apply (rule spec_bindK[OF a], hypsubst, simp only: prod.case)
    by (rule spec_bindK[OF b], rule spec_weaken[OF threshold_final costmult_mono_right[OF threshold_parts(2)]], assumption)
qed

lemmas threshold_llvm = llvm_costed_refinement[OF
  wthreshold_rows_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] threshold_bound]

end

ML_val \<open>if null (Thm_Deps.all_oracles @{thms cycle_machine.threshold_llvm}) then () else error "Oracle"\<close>

end
