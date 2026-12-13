section \<open>From a completed division to the next remainder\<close>
theory Batch_Stage_W
  imports Batch_Table_Bill "Mikan_Deep_LLVM.Deep_Retry_W"
begin

definition wclear_targets :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wexact_table \<Rightarrow> (unit,ecost) nrest" where
  "wclear_targets TY n xs = wrelease TY (\<lambda>(vs,z). mop_free vs) 0 n xs"

sepref_register "wclear_targets TYPE('l::len2)"

sepref_def wclear_targets_impl is "uncurry (PR_CONST (wclear_targets TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wexact_table_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wclear_targets_def wrelease_def wrelease_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma release_prefix:
  assumes free: "\<And>x. dispose x = RETURNT ()" and top: "hi = length xs" "hi < max_snat LENGTH('l::len2)"
  shows "wrelease TYPE('l) dispose 0 hi (map Some xs @ replicate spare None) \<le>
     SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length xs+1) *m Kouter_drop)))"
proof -
  let ?rows = "map Some xs @ replicate spare None"
  let ?I = "\<lambda>j ys. ys = replicate j None @ drop j ?rows"
  have len: "hi \<le> length ?rows" and le: "0 \<le> hi" using top by simp_all
  have L: "wfor TYPE('l) 0 hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<hi]) + 1) *m Kouter_drop)))"
  proof (rule wfor_nrule[OF le top(2), where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I 0 ?rows" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m Kouter_drop"
      unfolding Kouter_drop_def costmult_one by (rule acost_le_add_right_trans[OF acost_le_refl])
    show "for_exit_cost \<le> Kouter_drop" unfolding Kouter_drop_def by (rule acost_le_add_left)
  next
    fix j ys assume j: "0 \<le> j" "j < hi" and ys: "?I j ys"
    have i: "j < length ?rows" using len j by arith
    have live: "?rows ! j \<noteq> None" using j top(1) by (simp add: nth_append)
    note E = rnone_step[OF i]
    have P: "j < length ys" "ys ! j \<noteq> None" using ys E i live by simp_all
    show "wrelease_body dispose j ys \<le> SPECT (emb (?I (Suc j)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wrelease_body_spec[OF free P]]) (simp only: ys E)
  qed
  have F: "set (replicate hi None @ drop hi ?rows) \<subseteq> {None}"
    by (simp add: top(1) set_replicate_conv_if)
  have B: "wfor TYPE('l) 0 hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((length xs+1) *m Kouter_drop)))"
    using L by (simp add: sum_list_triv top(1))
  show ?thesis unfolding wrelease_def
    apply (rule spec_bindK[where b=0, OF B, unfolded add_0_right], hypsubst)
    by (rule oarray_free_K[OF F])
qed

lemma clear_targets:
  assumes fit: "length ts < max_snat LENGTH('l::len2)"
  shows "wclear_targets TYPE('l) (length ts) (exact_cells n ts) \<le> SPECT
     (emb (\<lambda>r. r = ()) (lift_acost ((length ts+1) *m Kouter_drop)))"
proof -
  let ?xs = "map (\<lambda>vs. (vs,length vs)) ts"
  have free: "(\<lambda>(vs,z). mop_free vs) x = RETURNT ()" for x :: "nat list \<times> nat"
    by (cases x, simp add: mop_free_def)
  have len: "length ts = length ?xs" by simp
  note clear = release_prefix[OF free len fit, where spare="n-length ts"]
  show ?thesis unfolding wclear_targets_def using clear by (simp only: comp_def map_map length_map)
qed


definition wstage :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wrows \<Rightarrow> wcollected \<Rightarrow> wauxiliary
    \<Rightarrow> (bool \<times> wrows \<times> wremoval,ecost) nrest" where
  "wstage TY r lt e1 e2 cst read_mass bt params N g mass tau M A k rows y aux = doN {
     fuel \<leftarrow> wpub_pow2 TY tau;
     (rows,num,C,table) \<leftarrow> wtable TY mass M fuel k rows;
     ps \<leftarrow> mop_dempty (wpair_assn TY) TY;
     qs \<leftarrow> mop_dempty (wpair_assn TY) TY;
     (ok,table,result) \<leftarrow> wplan_pass TY r lt e1 e2 cst read_mass bt params N g mass tau M A C num
       (table,(y,False,ps,qs),aux);
     wclear_targets TY num table;
     RETURN (ok,rows,result) }"

sepref_register "wstage TYPE('l::len2)"

sepref_def wstage_impl is "uncurry17 (PR_CONST (wstage TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wrows_assn TYPE('l))\<^sup>d
    *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (wauxiliary_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a wrows_assn TYPE('l) \<times>\<^sub>a wremoval_assn TYPE('l)"
  unfolding PR_CONST_def wstage_def by sepref_solver

definition Kstage :: "(char list,nat) acost" where
  "Kstage = Kchoose + Kplan_pass + Kouter_drop"

lemma wfR2_Kstage: "wfR2 Kstage"
  by (simp add: Kstage_def wfR2_Kchoose wfR2_Kplan_pass wfR2_Kouter_drop)

lemma stage_parts: "Kchoose \<le> Kstage" "Kplan_pass \<le> Kstage" "Kouter_drop \<le> Kstage"
  unfolding Kstage_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma stage_power:
  assumes p: "2^tau < max_snat LENGTH('l::len2)"
  shows "wpub_pow2 TYPE('l) tau \<le> SPECT (emb (\<lambda>x. x = 2^tau) (lift_acost (1 *m Kstage)))"
proof -
  have shift: "tau < LENGTH('l)" using p unfolding max_snat_def by simp
  have k: "cost ''shl'' 1 \<le> Kstage"
    by (rule acost_le_trans_nat[OF setup_parts(1) acost_le_trans_nat[OF plan_parts(1) stage_parts(2)]])
  show ?thesis unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF shift p])
    using specc2_K[OF k, of "(<<)" "1::nat" tau] by (simp only: wpub_shift_one)
qed

context band_ram
begin

abbreviation "stage_at TY X A count0 \<equiv> wstage TY r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
    (visit_params X) N (batch_w e_pass) mass (2^e_pass) (G.vol X) (G.vol A) count0"

definition stage_ok where
  "stage_ok rows n X A old t x \<longleftrightarrow>
    fst x = accepts X e_pass A \<and> fst (snd x) = rows \<and>
    removal_ok n A old t (if fst x then 0 else length (exact_targets X A)) (batch_round X e_pass A) (snd (snd x))"

abbreviation "stage_limit A \<equiv> (2*seed_rate+143)*G.vol A + 32"

lemma stage_sum:
  assumes len: "k' \<le> G.vol A"
  shows "1+((84*G.vol A+21)+(1+(1+(pass_limit A + (k'+1+0))))) \<le> stage_limit A"
proof -
  have eq: "1+((84*a+21)+(1+(1+((s+58)*a+7 + (a+1+0))))) = (s+143)*a + 32" for a s :: nat by algebra
  show ?thesis by (subst eq[symmetric], intro add_le_mono len order_refl)
qed

lemma release_selected:
  assumes rs: "division_rows X A rs" and sz: "length (exact_targets X A) < max_snat LENGTH('l::len2)"
  shows "wclear_targets TYPE('l) (length (exact_targets X A)) (filled_table X rs) \<le>
    SPECT (emb (\<lambda>x. x = ()) (lift_acost ((length (exact_targets X A)+1) *m Kstage)))"
proof -
  have eq: "length (exact_targets X A) = length (target_rows X rs)" unfolding table_targets[OF rs, symmetric] by simp
  show ?thesis unfolding eq by (rule spec_weaken[OF clear_targets[OF sz[unfolded eq]] costmult_mono_right[OF stage_parts(3)]])
qed

end

context band_ram
begin

theorem stage_credits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and rows: "rows_match rs rows" "division_rows X A rs"
    and space: "length old + length (exact_targets X A) \<le> n"
    and st: "collected n A old y" and aux: "auxiliary_ok t aux"
    and C: "bconst B" and clk: "t + 18*G.vol A \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "stage_at TYPE('l) X A (length rs) rows y aux \<le>
    SPECT (emb (stage_ok rows n X A old t) (lift_acost (stage_limit A *m Kstage)))"
proof -
  have f: "2*B+2+8 < max_snat LENGTH('l)" by (rule cube_fit(1)) (use fit(1) in \<open>simp add: add_ac\<close>)
  have bf: "B < max_snat LENGTH('l)" using f by arith
  have xb: "G.vol X \<le> B" by (rule bconst_T1[OF C order_trans[OF G.vol_mono[OF X subset_refl] Tm]])
  have power: "(2::nat)^(2^e_pass) < max_snat LENGTH('l)"
    by (rule le_less_trans[OF power_increasing le_less_trans[OF on le_less_trans[OF xb bf]]]) simp_all
  have M: "0 < G.vol X" by (rule less_le_trans[OF _ on]) simp
  have sz: "length (exact_targets X A) < max_snat LENGTH('l)" using space fit(3) by arith
  note tab = batch_table_credits[OF X inv A rows data(1) C bf]
  note call = plan_bound[OF X inv A M b data supplied_targets(1)[OF rows(2)] space st aux C clk fit]
  have view: "Kseed_view \<le> Kstage"
    by (rule acost_le_trans_nat[OF visit_view acost_le_trans_nat[OF advance_parts(1)
       acost_le_trans_nat[OF plan_parts(2) stage_parts(2)]]])
  note empty = spec_weaken[OF view_empty[where 'l='l] costmult_mono_right[OF view]]
  note clear = release_selected[OF rows(2) sz]
  show ?thesis unfolding wstage_def
    apply (rule spec_moreK[OF _ stage_sum[OF target_list_size(2)[OF X inv A]]])
    apply (rule spec_bindK[OF stage_power[OF power]], hypsubst)
    apply (rule spec_bindK[OF spec_weaken[OF tab costmult_mono_right[OF stage_parts(1)]]], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF empty], hypsubst)+
    apply (rule spec_bindK[OF spec_weaken[OF call costmult_mono_right[OF stage_parts(2)]]])
    subgoal premises h for _ _ _ _ x
    proof -
      have tab: "fst (snd x) = filled_table X rs" using h unfolding planned_def step_ok_def by blast
      have ok: "stage_ok rows n X A old t (fst x,rows,snd (snd x))"
        using h unfolding planned_def step_ok_def stage_ok_def fst_conv snd_conv by blast
      show ?thesis unfolding case_prod_unfold tab
        by (rule spec_bindK[OF clear], rule spec_retK, rule ok)
    qed
    done
qed

lemmas wstage_llvm =
  llvm_costed_refinement[OF wstage_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] stage_credits]

end

context band_ram
begin

theorem all_stage_limits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "sum_list (map stage_limit (pass_list X e_pass)) \<le>
    (2*seed_rate+143) * (4*G.vol X) + 32 * Suc (3*e_pass)"
    "sum_list (map (\<lambda>A. 18*G.vol A) (pass_list X e_pass)) \<le> 72*G.vol X"
    "sum_list (map (\<lambda>A. length (exact_targets X A)) (pass_list X e_pass)) \<le> 4*G.vol X"
proof -
  let ?As = "pass_list X e_pass"
  have sum: "sum_list (map (\<lambda>A. u*G.vol A+v) As) =
     u * sum_list (map G.vol As) + v*length As" for u v As
  proof (induction As)
    case Nil show ?case by simp
  next
    case (Cons a As)
    show ?case unfolding list.map sum_list.Cons length_Cons Cons.IH by (simp only: distrib_left mult_Suc_right add_ac)
  qed
  note mass = batch_divisions(3)[where e=e_pass, OF X inv]
  show "sum_list (map stage_limit ?As) \<le>
    (2*seed_rate+143) * (4*G.vol X) + 32 * Suc (3*e_pass)"
    unfolding sum by (intro add_le_mono mult_le_mono2 batch_divisions(2,3)[OF X inv])
  show "sum_list (map (\<lambda>A. 18*G.vol A) ?As) \<le> 72*G.vol X"
    using sum[of 18 0 ?As] mass by (simp only: add_0_right mult_zero_left; arith)
  have count: "length (exact_targets X A) \<le> G.vol A" if "A \<in> set ?As" for A
    by (rule target_list_size(2)[OF X inv division_trace_bound(4)[OF X inv _ that]], rule seed_search_removes, assumption+)
  show "sum_list (map (\<lambda>A. length (exact_targets X A)) ?As) \<le> 4*G.vol X"
    by (rule order_trans[OF sum_list_mono mass]) (rule count, assumption)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wstage_llvm band_ram.all_stage_limits wfR2_Kstage})
  then () else error "Unexpected oracle in the complete target stage"
\<close>
end
