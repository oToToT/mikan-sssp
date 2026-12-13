section \<open>Executing one step of a removal pass\<close>
theory Batch_Process_W
  imports Batch_Advance_W
begin

type_synonym wauxiliary = "nat list \<times> wseed_rows \<times> wws"
type_synonym wremoval = "wprogress \<times> wauxiliary"
abbreviation "wauxiliary_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a wseed_rows_assn TY \<times>\<^sub>a wws_assn TY"
abbreviation "wremoval_assn TY \<equiv> wprogress_assn TY \<times>\<^sub>a wauxiliary_assn TY"

definition wprocess :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcollected \<Rightarrow> wauxiliary
    \<Rightarrow> (wremoval,ecost) nrest" where
  "wprocess TY r lt e1 e2 cst read_mass bt params N g mass vs z y aux =
    (case y of (ua,T,ls,rs) \<Rightarrow> case aux of (bf,rows,ws) \<Rightarrow> doN {
       (go,v,buf,rows',ws') \<leftarrow> wvisit TY r lt e1 e2 cst read_mass bt params N T g ua vs z bf rows ws;
       result \<leftarrow> wadvance TY N mass go v (ua,T,ls,rs);
       RETURN (result,buf,rows',ws') })"

sepref_register "wprocess TYPE('l::len2)"

sepref_def wprocess_impl is "uncurry14 (PR_CONST (wprocess TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (wauxiliary_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wremoval_assn TYPE('l)"
  unfolding PR_CONST_def wprocess_def by sepref_solver


context band_ram
begin

definition auxiliary_ok :: "nat \<Rightarrow> wauxiliary \<Rightarrow> bool" where
  "auxiliary_ok t aux \<longleftrightarrow> (case aux of (bf,rows,wm) \<Rightarrow>
    length bf = N \<and> usable_rows rows \<and> (\<exists>ws. ready_wide ws \<and> wsr RK.K wm ws \<and> ep ws \<le> t))"

abbreviation "visit_clock A t i result \<equiv> t + 16*spent_mass A result + 2*i"

definition removal_ok :: "nat \<Rightarrow> nat set \<Rightarrow> wcut list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> removal \<Rightarrow> wremoval \<Rightarrow> bool" where
  "removal_ok n A old t i result m \<longleftrightarrow>
    progress_ok n A old i result (fst m) \<and> auxiliary_ok (visit_clock A t i result) (snd m)"

lemma next_clock_bound:
  fixes x y u v a i t :: nat
  assumes "x \<le> y + 8*a + 2" "y \<le> t + 16*u + 2*i" "a \<le> 2*v"
  shows "x \<le> t + 16*(u+v) + 2*Suc i"
  using assms by arith

lemma next_auxiliary:
  assumes U: "U \<subseteq> A" and A: "A \<subseteq> V"
    and clk: "ep ws \<le> visit_clock A t i (U,cs,None)"
    and post: "visit_ok X Z U ws (go,v,bf,rs,wm)"
  shows "auxiliary_ok (visit_clock A t (Suc i) (advance_target X Z (U,cs,None))) (bf,rs,wm)"
proof -
  obtain w' where d: "length bf = N" "usable_rows rs" "wsr RK.K wm w'" "ready_wide w'"
      "ep w' \<le> ep ws + 8*branch_debit X Z U + 2" using post unfolding visit_ok_def prod.case by blast
  have cap: "ep w' \<le> visit_clock A t (Suc i) (advance_target X Z (U,cs,None))"
    unfolding spent_progress[OF U A] by (rule next_clock_bound[OF d(5) clk visit_paid[OF U A]])
  show ?thesis unfolding auxiliary_ok_def prod.case by (intro conjI exI[of _ w'] d cap)
qed

abbreviation "process_cost Z j \<equiv> 4 * G.vol Z + 48 + (2*seed_rate+1)*j"

lemma process_charge:
  assumes U: "U \<subseteq> A" and A: "A \<subseteq> V"
  shows "visit_price X Z U + (visit_delta X A (U,cs,None) Z + 9 + 0) \<le>
     process_cost Z (visit_delta X A (U,cs,None) Z)"
proof -
  let ?d = "visit_delta X A (U,cs,None) Z"
  have pay: "seed_rate * branch_debit X Z U \<le> seed_rate * (2 * ?d)"
    by (rule mult_le_mono2[OF visit_paid[OF U A]])
  have eq: "(2 * seed_rate+1)*?d = seed_rate * (2 * ?d) + ?d" by (subst distrib_right, simp only: mult_ac mult_1_left)
  have basic: "4*z + (((if g then p+38 else 2)+0)+1)+(j+9+0) \<le> 4*z+48+(s+j)"
    if "r \<le> s" "g \<Longrightarrow> r=p" for z p j s r :: nat and g :: bool
    using that by (cases g; simp; arith)
  show ?thesis unfolding eq by (rule basic[OF pay]) simp
qed

end

context band_ram
begin

abbreviation "process_at TY X vs \<equiv> wprocess TY r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
    (visit_params X) N (batch_w (batch_exponent b)) mass vs (length vs)"

theorem process_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and b: "6 \<le> b"
    and Z: "Z \<in> set (targets X (2^batch_exponent b) A)"
    and data: "length mass = N" "Tm < length btab" "distinct vs" "set vs = Z"
    and hist: "stored_history A cs ts U" and len: "length ts \<le> i"
    and st: "collected n U (old@ts) y" and space: "length old + i < n"
    and aux: "auxiliary_ok (visit_clock A t i (U,cs,None)) aux"
    and C: "bconst B" and clk: "visit_clock A t i (U,cs,None) \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "process_at TYPE('l) X vs y aux \<le>
    SPECT (emb (removal_ok n A old t (Suc i) (advance_target X Z (U,cs,None)))
      (lift_acost (process_cost Z (visit_delta X A (U,cs,None) Z) *m Kadvance)))"
proof -
  note U = history_size(2)[OF hist]
  note AV = subset_trans[OF A X]
  obtain ua ls rs where mask: "wide_mask U ua" and y: "y = (ua,G.vol U,ls,rs)"
    using st unfolding collected_def by (cases y) auto
  have ua: "U = {v. v < Suc (Suc N) \<and> ua!v}" "length ua = Suc (Suc N)" using mask unfolding wide_mask_def by blast+
  obtain bf rows wm ws where arg: "aux = (bf,rows,wm)" and dta: "length bf = N" "usable_rows rows" "ready_wide ws" "wsr RK.K wm ws"
      "ep ws \<le> visit_clock A t i (U,cs,None)"
    using aux unfolding auxiliary_ok_def by (cases aux) auto
  have f: "2*B+2+8 < max_snat LENGTH('l)" by (rule cube_fit(1)) (use fit(1) in \<open>simp add: add_ac\<close>)
  have nb: "N \<le> B" using C unfolding bconst_def by blast
  have nf: "N < max_snat LENGTH('l)" using nb f by arith
  note v = visit_scan[OF X inv A U M b Z data(1) dta(1) data(3,4) ua data(2) C order_trans[OF dta(5) clk] dta(3,4,2) fit(1,2)]
  note act = advance_bound[OF AV hist len st[unfolded y] space data(1) nf fit(3), where X=X and Z=Z]
  note clock = next_auxiliary[OF U AV dta(5), where X=X and Z=Z]
  show ?thesis unfolding wprocess_def y arg prod.case
    apply (rule spec_moreK[OF _ process_charge[OF U AV]])
    apply (rule spec_bindK[OF spec_weaken[OF v costmult_mono_right[OF advance_parts(1)]]])
    subgoal for x
      apply (cases x)
      subgoal for go v0 buf rs' wm'
        apply (simp only: prod.case)
        subgoal premises pr
        proof -
          have go: "go = take_target Z U" using pr unfolding visit_ok_def prod.case by blast
          note post = pr(1)[unfolded go]
          note a0 = act[OF conjunct1[OF conjunct2[OF post[unfolded visit_ok_def prod.case]]]]
          show ?thesis unfolding go
            apply (rule spec_bindK[OF a0])
            apply (rule spec_retK)
            unfolding removal_ok_def fst_conv snd_conv
            by (rule conjI[OF _ clock[OF post]], assumption)
        qed
        done
      done
    done
qed

lemmas wprocess_llvm =
  llvm_costed_refinement[OF wprocess_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] process_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wprocess_llvm wfR2_Kadvance})
  then () else error "Unexpected oracle in the target step"
\<close>
end
