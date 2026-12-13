section \<open>One correction attempt with a variable distance threshold\<close>
theory Cycle_Attempt_W
  imports "Mikan_Cycle_Probe.Cycle_Probe_W"
begin
hide_const (open) Correctness.cost

type_synonym witness_status = "int \<times> int list"
abbreviation "witness_status_assn TY \<equiv> sint_assn' TY \<times>\<^sub>a mlab_assn TY"

definition wprobe_fill where
  "wprobe_fill TY wl ef et q a j cap t m =
    wprobe_costs TY (wl,ef,et,q) (a,j,cap,t) m"

sepref_register "wprobe_fill TYPE('l::len2)"

sepref_def wprobe_fill_impl is "uncurry8 (PR_CONST (wprobe_fill TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
    *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
    *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_fill_def wprobe_costs_def nmap_def wfor_def wprobe_edge_def prod.case
  apply (annot_sint_const "TYPE('l)")
  apply (annot_snat_const "TYPE('l)") by sepref_solver

definition wprobe_accept :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> scale_status \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list
      \<Rightarrow> (witness_status,ecost) nrest" where
  "wprobe_accept TY n result h t q = (case result of (ok,ys) \<Rightarrow> MIf ok
     (doN { z \<leftarrow> wprobe_sum TY n q ys; mop_free ys; mop_free q; RETURN (t,z) })
     (doN { mop_free ys; RETURN (h,q) }))"

definition wprobe_try :: "'l::len2 itself \<Rightarrow> scale_source \<Rightarrow> wscale_params \<Rightarrow> witness_status
    \<Rightarrow> (witness_status,ecost) nrest" where
  "wprobe_try TY src pars state = (case state of (h,q) \<Rightarrow> doN {
    ASSERT ((2::int) \<in> sints LENGTH('l));
    high \<leftarrow> SPECc2 ''icmp_slt'' (<) (2::int) h;
    MIf high
     (case src of (n,m,v,rows,wl,ef,et) \<Rightarrow> case pars of (a,j,cap) \<Rightarrow> doN {
       ASSERT (h-2 \<in> sints LENGTH('l));
       t \<leftarrow> SPECc2 ''sub'' (-) h (2::int);
       c \<leftarrow> wprobe_fill TY wl ef et q a j cap t m;
       out \<leftarrow> wcorrection TY n m v rows c;
       mop_free c;
       wprobe_accept TY n out h t q })
     (RETURN (h,q)) })"

sepref_register "wprobe_accept TYPE('l::len2)" "wprobe_try TYPE('l::len2)"

sepref_def wprobe_accept_impl is "uncurry4 (PR_CONST (wprobe_accept TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (scale_status_assn TYPE('l))\<^sup>d *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
     *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a witness_status_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_accept_def by sepref_solver

sepref_def wprobe_try_impl is "uncurry2 (PR_CONST (wprobe_try TYPE('l::len2)))"
  :: "(scale_source_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
      *\<^sub>a (witness_status_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a witness_status_assn TYPE('l)"
  unfolding PR_CONST_def wprobe_try_def apply (annot_sint_const "TYPE('l)") by sepref_solver

definition Kattempt :: "(char list,nat) acost" where
  "Kattempt = Kcorrection + (Kprobe_map + (cost ''if'' 1 + (cost ''sub'' 1 +
        (cost ''icmp_slt'' 1 + (cost ''add'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))))))"

lemma attempt_parts:
  "Kcorrection \<le> Kattempt" "Kprobe_map \<le> Kattempt" "cost ''if'' 1 \<le> Kattempt"
  "cost ''sub'' 1 \<le> Kattempt" "cost ''icmp_slt'' 1 \<le> Kattempt" "cost ''add'' 1 \<le> Kattempt"
  "cost'_narray_new 1 \<le> Kattempt" "for_it_cost \<le> Kattempt" "for_exit_cost \<le> Kattempt"
  unfolding Kattempt_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kattempt: "wfR2 Kattempt"
  unfolding Kattempt_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_Kcorrection wfR2_Kprobe_map)

definition attempt_cost where
  "attempt_cost n m v = 1+((1+((2 * m+1)+(correction_time n m v+((2*n+1+0)+1))))+1)"

context cycle_machine
begin

abbreviation "attempted j h p \<equiv> (case S.probe j h p of (t,q) \<Rightarrow> (t,H.price q))"
abbreviation "cycle_params j \<equiv> (cmult,j,4*int N+4)"

lemma probe_correction:
  assumes ok: "S.admissible_price j h p"
  shows "wcorrection TYPE('l) N arc_count volume source_rows (costs (S.probe_cost j h p)) \<le>
     SPECT (emb (\<lambda>x. mround_result x=grid_solve (S.probe_cost j h p))
       (lift_acost (correction_time N arc_count volume *m Kattempt)))"
proof -
  have fit: "work_max (S.probe_cost j h p) < max_snat LENGTH('l)"
    unfolding capacity by (rule le_less_trans[OF correction_fits[OF probe_mag[OF ok]] room])
  show ?thesis by (rule spec_weaken[OF correction_bound[OF S.probe_range(1)[OF ok] fit]
       costmult_mono_right[OF attempt_parts(1)]])
qed

lemma attempt_accept:
  assumes ok: "S.admissible_price j h p" and size: "trial_size i (Suc r) h p"
    and i: "i\<le>ccount" and high: "2<h"
    and out: "mround_result state=grid_solve (S.probe_cost j h p)"
  shows "wprobe_accept TYPE('l) N state h (h-2) (H.price p) \<le>
    SPECT (emb (\<lambda>x. x=attempted j h p) (lift_acost (((2*N+1+0)+1) *m Kattempt)))"
proof -
  let ?c = "S.probe_cost j h p"
  obtain good ys where state: "state=(good,ys)" by (cases state)
  have low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> ?c u v" by (rule S.probe_range(1)[OF ok])
  have checked: "list_all (\<lambda>z. -2 \<le> z) (costs ?c)" unfolding checked_costs using low by auto
  show ?thesis unfolding state wprobe_accept_def prod.case mop_free_def nres_bind_left_identity
  proof (rule mif_K[OF _ _ attempt_parts(3)])
    assume good
    have ans: "grid_solve ?c = Return ys" using out state \<open>good\<close> by (simp add: mround_result_def)
    have val: "valid_region edges ?c V [0..<N] ys" using grid_root_answer[where c="?c", OF low]
      by (simp only: ans region_answer_def mresult.case)
    have len: "length ys=N" using val unfolding valid_region_def by auto
    have corr: "grid_correct ?c = Some ((!) ys)"
      by (simp only: grid_correct_def checked ans if_True done_labels.simps option.map)
    have z: "S.probe j h p = (h-2,\<lambda>u. p u + ys!u)" using high by (simp add: S.probe_def corr)
    note a = size_probe[OF ok size z]
    note add = spec_weaken[OF probe_sum[OF a i len] costmult_mono_right[OF attempt_parts(2)]]
    show "(doN {q \<leftarrow> wprobe_sum TYPE('l) N (H.price p) ys; RETURN (h-2,q)}) \<le>
       SPECT (emb (\<lambda>x. x=attempted j h p) (lift_acost ((2*N+1+0) *m Kattempt)))"
      by (rule spec_bindK[OF add], hypsubst, rule spec_retK) (simp only: z prod.case)
  next
    assume "\<not>good"
    have fail: "grid_solve ?c = NegCycle" using out state \<open>\<not>good\<close> by (simp add: mround_result_def)
    have corr: "grid_correct ?c = None"
      by (simp only: grid_correct_def checked fail if_True done_labels.simps option.map)
    show "RETURN (h,H.price p) \<le>
       SPECT (emb (\<lambda>x. x=attempted j h p) (lift_acost ((2*N+1+0) *m Kattempt)))"
      by (rule spec_retK) (use high in \<open>simp add: S.probe_def corr\<close>)
  qed
qed

lemma try_bound:
  assumes ok: "S.admissible_price j h p" and size: "trial_size i (Suc r) h p"
    and i: "i\<le>ccount" and j: "j\<le>ccount"
  shows "wprobe_try TYPE('l) scale_data (cycle_params j) (h,H.price p) \<le>
    SPECT (emb (\<lambda>x. x=attempted j h p) (lift_acost (attempt_cost N arc_count volume *m Kattempt)))"
proof -
  have two: "(2::int)\<in>sints LENGTH('l)" by (rule wsints) (use fits(8) in simp)
  note t = cfits_low(3)[OF cycle_magnitudes(1)[OF size i]]
  note row = spec_weaken[OF probe_row[OF size i j] costmult_mono_right[OF attempt_parts(2)]]
  note run = probe_correction[OF ok]
  show ?thesis
    unfolding wprobe_try_def prod.case attempt_cost_def wprobe_fill_def mop_free_def nres_bind_left_identity
    apply (rule spec_assertK[OF two])
    apply (rule spec_bindK[OF specc2_K[OF attempt_parts(5)]], hypsubst)
    apply (rule mif_K[OF _ _ attempt_parts(3)])
    subgoal premises high
      apply (rule spec_assertK[OF t])
      apply (rule spec_bindK[OF specc2_K[OF attempt_parts(4)]], hypsubst)
      apply (rule spec_bindK[OF row], hypsubst)
      by (rule spec_bindK[OF run], rule attempt_accept[OF ok size i high], assumption)
    by (rule spec_retK) (simp add: S.probe_def)
qed

end

end
