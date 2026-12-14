section \<open>The first passing index of the middle interval\<close>
theory Nested_Loop_W
  imports Nested_Scan_W
begin

type_synonym wmid = "nat \<times> bool \<times> wquad"
abbreviation "wmid_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a wquad_assn TY"

definition wmid_cond :: "nat \<Rightarrow> wmid \<Rightarrow> (bool,ecost) nrest" where
  "wmid_cond hi x = (case x of (i,h,u) \<Rightarrow> wpcond hi (i,0,0,h))"

definition wmid_step :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wmid \<Rightarrow> (wmid,ecost) nrest" where
  "wmid_step TY mass pts bt L T g D S x = (case x of (i,h,u) \<Rightarrow> doN {
      ok \<leftarrow> wquad_test TY bt L T g u;
      MIf ok (RETURN (i,True,u)) (doN {
        ASSERT (i+1 < max_snat LENGTH('l));
        j \<leftarrow> SPECc2 ''add'' (+) i 1;
        v \<leftarrow> wnext4 TY mass pts D S g j u;
        RETURN (j,False,v) }) })"

definition wmid_loop :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wmid \<Rightarrow> (wmid,ecost) nrest" where
  "wmid_loop TY mass pts bt L T g hi D S x = monadic_WHILEIT (\<lambda>_. True)
     (wmid_cond hi) (wmid_step TY mass pts bt L T g D S) x"

sepref_register wmid_cond "wmid_step TYPE('l::len2)" "wmid_loop TYPE('l::len2)"
sepref_def wmid_cond_impl is "uncurry wmid_cond"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wmid_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wmid_cond_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wmid_step_impl is "uncurry8 (PR_CONST (wmid_step TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wmid_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wmid_assn TYPE('l)"
  unfolding PR_CONST_def wmid_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wmid_loop_impl is "uncurry9 (PR_CONST (wmid_loop TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wmid_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wmid_assn TYPE('l)"
  unfolding PR_CONST_def wmid_loop_def by sepref_solver

context cap_word_reader
begin

abbreviation "mid_find g i hi \<equiv> List.find (band_cut_test L T g wt) [i..<hi]"
abbreviation "mid_result g i hi \<equiv> (case mid_find g i hi of None \<Rightarrow> (hi,False,quad g hi) | Some j \<Rightarrow> (j,True,quad g j))"

lemma mid_step:
  assumes g: "0 < g" "g \<le> G" and u: "Suc i+g \<le> 4*G*n"
  shows "wmid_step TYPE('l) mass pts bt L T g D S (i,False,quad g i) \<le>
    capped_word (if band_cut_test L T g wt i then (i,True,quad g i) else (Suc i,False,quad g (Suc i)))
      (6*(visits g (Suc i)-visits g i)+34)"
proof -
  have j: "i+1 = Suc i" by simp
  show ?thesis unfolding wmid_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF quad_test[OF g(2)]], hypsubst)
     apply (rule cpass_if)
      apply (rule spec_retK, simp only: if_True)
     apply (rule spec_assertK, use seek_bounds(2)[OF u] in arith)
     apply (rule spec_bindK[OF cpass_add], hypsubst, simp only: j)
     apply (rule spec_bindK[OF next4_step[OF g(1) u]], hypsubst)
     apply (rule spec_retK[where n=0], simp only: if_False)
    by arith
qed

lemma mid_unroll:
  assumes cont: "\<not>hit \<and> i<hi \<Longrightarrow> bindT (wmid_step TYPE('l) mass pts bt L T g D S (i,hit,x)) (wmid_loop TYPE('l) mass pts bt L T g hi D S) \<le> capped_word y t"
    and exit: "\<not>(\<not>hit \<and> i<hi) \<Longrightarrow> (i,hit,x) = y"
  shows "wmid_loop TYPE('l) mass pts bt L T g hi D S (i,hit,x) \<le> capped_word y (1+(1+(t+1)))"
proof -
  have call: "SPECT [() \<mapsto> cost ''call'' 1] \<le> capped_word () 1"
    by (rule spec_oneK[OF _ capped_ops(6)]) (simp add: lift_acost_cost one_enat_def SPECT_single_emb')
  note guard = spec_oneK[OF wpcond_spec[unfolded SPECT_single_emb'] capped_ops(9)]
  show ?thesis unfolding wmid_loop_def
    apply (subst monadic_WHILEIT_unfold)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_assertK, simp)
    apply (simp only: wmid_cond_def prod.case)
    apply (rule spec_bindK[OF guard], hypsubst)
    apply (rule cpass_if)
     apply (rule cont[unfolded wmid_loop_def], assumption)
    by (rule spec_retK, rule exit, assumption)
qed

lemma mid_final:
  assumes exit: "hit \<or> hi \<le> i"
  shows "wmid_loop TYPE('l) mass pts bt L T g hi D S (i,hit,x) \<le> capped_word (i,hit,x) 3"
  apply (rule spec_moreK)
   apply (rule mid_unroll[where t=0])
    apply (use exit in auto)
  done

text \<open>The costs of advancing the four cursors telescope separately
  from the constant cost for each tested shell.\<close>

lemma mid_telescope:
  fixes a b c i hi :: nat
  assumes "a \<le> b" "b \<le> c" "i < hi"
  shows "1 + (1 + (6*(b-a)+34 + (37*(hi-Suc i)+6*(c-b)+3) + 1)) \<le>
      37*(hi-i)+6*(c-a)+3"
  using assms by arith

abbreviation "mid_work g i hi \<equiv> 37*(hi-i)+6*(visits g hi-visits g i)+3"

lemma mid_bound:
  assumes g: "0 < g" "g \<le> G" and u: "hi+g \<le> 4*G*n" and i: "i \<le> hi"
  shows "wmid_loop TYPE('l) mass pts bt L T g hi D S (i,False,quad g i) \<le> capped_word (mid_result g i hi) (mid_work g i hi)"
  using i
proof (induction "hi-i" arbitrary: i rule: less_induct)
  case less
  show ?case
  proof (cases "i < hi")
    case False
    have eq: "i=hi" using False less.prems by arith
    have endpt: "mid_result g hi hi = (hi,False,quad g hi)" by simp
    show ?thesis unfolding eq endpt by (rule spec_moreK[OF mid_final]) simp_all
  next
    case i: True
    have rng: "Suc i+g \<le> 4*G*n" using i u by arith
    have found: "mid_find g i hi = (if band_cut_test L T g wt i then Some i else mid_find g (Suc i) hi)"
      by (subst upt_conv_Cons[OF i]) simp
    let ?x = "if band_cut_test L T g wt i then (i,True,quad g i) else (Suc i,False,quad g (Suc i))"
    have tail: "wmid_loop TYPE('l) mass pts bt L T g hi D S ?x \<le> capped_word (mid_result g i hi) (mid_work g (Suc i) hi)"
    proof (cases "band_cut_test L T g wt i")
      case True
      show ?thesis unfolding found if_P[OF True] option.case by (rule spec_moreK[OF mid_final]) simp_all
    next
      case False
      have dec: "hi - Suc i < hi - i" using i by arith
      show ?thesis unfolding found if_not_P[OF False] by (rule less.hyps[OF dec Suc_leI[OF i]])
    qed
    show ?thesis
      apply (rule spec_moreK)
       apply (rule mid_unroll)
        apply (rule spec_bindK[OF mid_step[OF g rng]], hypsubst, rule tail)
       apply (use i in fastforce)
      by (rule mid_telescope[OF visits_mono visits_mono[OF Suc_leI[OF i]] i]) simp
  qed
qed

end

end
