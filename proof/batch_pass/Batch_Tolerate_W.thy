section \<open>The stopping rule on machine words\<close>
theory Batch_Tolerate_W
  imports Batch_Pass_W
begin

text \<open>The exact mass is a sum over the targets of this particular
  division, before any wide cuts. Two quotients avoid both products
  in the abstract stopping rule. Equality accepts in both tests.\<close>

definition wtolerate :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "wtolerate TY tau M A C = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> tau \<noteq> 0);
     half \<leftarrow> SPECc2 ''udiv'' (div) A 2;
     small \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) C half;
     MIf small (RETURN True) (doN {
        cap \<leftarrow> SPECc2 ''udiv'' (div) M tau;
        SPECc2 ''icmp_sle'' (\<le>) C cap }) }"

definition wplan_pass :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wremoval_loop
    \<Rightarrow> (bool \<times> wremoval_loop,ecost) nrest" where
  "wplan_pass TY r lt e1 e2 cst read_mass bt params N g mass tau M A C num acc = doN {
     yes \<leftarrow> wtolerate TY tau M A C;
     MIf yes (RETURN (True,acc)) (doN {
       result \<leftarrow> wremove TY r lt e1 e2 cst read_mass bt params N g mass num acc;
       RETURN (False,result) }) }"

sepref_register "wtolerate TYPE('l::len2)" "wplan_pass TYPE('l::len2)"

sepref_def wtolerate_impl is "uncurry3 (PR_CONST (wtolerate TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wtolerate_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wplan_pass_impl is "uncurry16 (PR_CONST (wplan_pass TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wremoval_loop_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a wremoval_loop_assn TYPE('l)"
  unfolding PR_CONST_def wplan_pass_def by sepref_solver

lemma tolerate_quotients:
  assumes t: "tau \<noteq> 0"
  shows "tolerate M tau A C \<longleftrightarrow> C \<le> A div 2 \<or> C \<le> M div tau"
  unfolding tolerate_def using t by (simp add: less_eq_div_iff_mult_less_eq mult.commute)

lemma tolerate_bound:
  assumes f: "2 < max_snat LENGTH('l::len2)" "tau \<noteq> 0"
  shows "wtolerate TYPE('l) tau M A C \<le>
    SPECT (emb (\<lambda>x. x = tolerate M tau A C) (lift_acost (5 *m Kbatch_setup)))"
proof -
  have eq: "(5::nat) = 1+(1+((1+1)+1))" by simp
  show ?thesis unfolding wtolerate_def tolerate_quotients[OF f(2)]
    apply (subst eq, rule spec_assertK[OF conjI[OF f]])
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(7)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(3)]], hypsubst)
    apply (rule mif_K[OF _ _ setup_parts(6)])
    apply (rule spec_retK, simp)
    apply (rule spec_bindK[OF specc2_K[OF setup_parts(7)]], hypsubst)
    by (rule spec_postK[OF specc2_K[OF setup_parts(3)]], simp)
qed

lemmas wtolerate_llvm =
  llvm_costed_refinement[OF wtolerate_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] tolerate_bound]

definition Kplan_pass :: "(char list,nat) acost" where "Kplan_pass = Kbatch_setup + Kadvance"
lemma wfR2_Kplan_pass: "wfR2 Kplan_pass" by (simp add: Kplan_pass_def wfR2_Kbatch_setup wfR2_Kadvance)
lemma plan_parts: "Kbatch_setup \<le> Kplan_pass" "Kadvance \<le> Kplan_pass"
  unfolding Kplan_pass_def by (rule acost_le_add_nat, rule acost_le_add_left)


context band_ram
begin

abbreviation "e_pass \<equiv> batch_exponent b"
abbreviation "test_mass X A \<equiv> sum_list (map G.vol (exact_targets X A))"
abbreviation "round_at TY X A \<equiv> wplan_pass TY r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
    (visit_params X) N (batch_w e_pass) mass (2^e_pass) (G.vol X) (G.vol A) (test_mass X A) (length (exact_targets X A))"

definition planned where
  "planned table n X A old t x \<longleftrightarrow> fst x = accepts X e_pass A \<and>
    step_ok table n A old t (if fst x then 0 else length (exact_targets X A)) (batch_round X e_pass A) (snd x)"

abbreviation "pass_limit A \<equiv> (2*seed_rate+58)*G.vol A + 7"

theorem plan_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and table: "exact_table (exact_targets X A) table"
    and space: "length old + length (exact_targets X A) \<le> n"
    and st: "collected n A old y" and aux: "auxiliary_ok t aux"
    and C: "bconst B" and clk: "t + 18*G.vol A \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "round_at TYPE('l) X A (table,(y,False,[],[]),aux) \<le>
    SPECT (emb (planned table n X A old t) (lift_acost (pass_limit A *m Kplan_pass)))"
proof -
  have f: "2*B+2+8 < max_snat LENGTH('l)" by (rule cube_fit(1)) (use fit(1) in \<open>simp add: add_ac\<close>)
  have two: "2 < max_snat LENGTH('l)" using f by arith
  have tau: "(2::nat)^e_pass \<noteq> 0" by simp
  note test = tolerate_bound[where M="G.vol X" and A="G.vol A" and C="test_mass X A", OF two tau]
  note call = remove_bound[OF X inv A M b data table space st aux C clk fit]
  have eq: "pass_limit A = 5+((((2*seed_rate+58)*G.vol A+1)+0)+1)" by arith
  show ?thesis unfolding wplan_pass_def
    apply (subst eq)
    apply (rule spec_bindK[OF spec_weaken[OF test costmult_mono_right[OF plan_parts(1)]]], hypsubst)
    apply (rule mif_K[OF _ _ acost_le_trans_nat[OF advance_if plan_parts(2)]])
    subgoal premises yes
      by (rule spec_retK, insert initial_step[where X=X and table=table, OF st aux] yes, simp add: planned_def batch_round_def)
    apply (rule spec_bindK[OF spec_weaken[OF call costmult_mono_right[OF plan_parts(2)]]])
    by (rule spec_retK, simp add: planned_def batch_round_def)
qed

lemmas wplan_pass_llvm =
  llvm_costed_refinement[OF wplan_pass_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] plan_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wtolerate_llvm band_ram.wplan_pass_llvm wfR2_Kplan_pass})
  then () else error "Unexpected oracle in the tolerance test and conditional removal pass"
\<close>

context band_ram
begin

theorem all_pass_limits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  shows "sum_list (map pass_limit (pass_list X e_pass)) \<le>
    (2*seed_rate+58) * (4*G.vol X) + 7 * Suc (3*e_pass)"
proof -
  have sum: "sum_list (map pass_limit As) =
     (2*seed_rate+58) * sum_list (map G.vol As) + 7*length As" for As
  proof (induction As)
    case Nil show ?case by simp
  next
    case (Cons a As)
    show ?case unfolding list.map sum_list.Cons length_Cons Cons.IH by (simp only: distrib_left mult_Suc_right add_ac)
  qed
  show ?thesis unfolding sum
    by (intro add_le_mono mult_le_mono2 batch_divisions(2,3)[OF X inv])
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.all_pass_limits})
  then () else error "Unexpected oracle in the pass limits"
\<close>
end
