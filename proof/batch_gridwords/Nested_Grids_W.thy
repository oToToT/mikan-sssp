section \<open>Two peels on a common machine grid\<close>
theory Nested_Grids_W
  imports Grid_Gate_W
begin

text \<open>The wide block count uses twice the usual denominator.
  Both peel configurations encode the same shell count. The second
  divides its width by the ratio while multiplying its count by that
  ratio. The heavy ending uses this same ratio with its own block count.\<close>

definition wnested_grids :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (grid_pair,ecost) nrest" where
  "wnested_grids TY b L e D = doN {
    ASSERT (2 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 5 < max_snat LENGTH('l) \<and>
      2*b < max_snat LENGTH('l) \<and> 3*b < max_snat LENGTH('l) \<and> 5*b < max_snat LENGTH('l) \<and>
      e + 1 < max_snat LENGTH('l) \<and> 2*L < max_snat LENGTH('l));
    a \<leftarrow> SPECc2 ''mul'' (*) 2 b;
    u \<leftarrow> SPECc2 ''mul'' (*) 3 b;
    z \<leftarrow> SPECc2 ''mul'' (*) 5 b;
    r \<leftarrow> wpub_pow2 TY a;
    g \<leftarrow> wpub_pow2 TY u;
    h \<leftarrow> wpub_pow2 TY z;
    q \<leftarrow> SPECc2 ''add'' (+) e 1;
    m \<leftarrow> SPECc2 ''mul'' (*) 2 L;
    n \<leftarrow> wgrid_count TY m h q;
    ASSERT (r*n < max_snat LENGTH('l));
    j \<leftarrow> SPECc2 ''mul'' (*) r n;
    outer \<leftarrow> wgrid_make TY D h n;
    inner \<leftarrow> wgrid_make TY D g j;
    RETURN (outer,inner) }"

sepref_register "wnested_grids TYPE('l::len2)"
sepref_def wnested_grids_impl is "uncurry3 (PR_CONST (wnested_grids TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a grid_pair_assn TYPE('l)"
  unfolding PR_CONST_def wnested_grids_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context separate_grids
begin

lemma nested_denominators:
  "4*Gi*(G0*J2) = 4*Go*J2"
  "4*Go*J2 \<le> 1736*L*G0"
proof -
  show "4*Gi*(G0*J2) = 4*Go*J2" by (simp only: nested_widths(3) mult.assoc)
  have "4*Go*J2 \<le> 4*Go*(97*G1)" by (rule mult_le_mono2[OF nested_count])
  also have "\<dots> = 388*L*x"
  proof -
    have eq: "x^9 = x*L" using power_Suc[of x 8] by simp
    show ?thesis by (simp add: mult_ac power_add[symmetric] eq)
  qed
  also have "\<dots> \<le> 1736*L*G0"
    by (intro mult_le_mono order_refl) (simp_all add: power2_eq_square)
  finally show "4*Go*J2 \<le> 1736*L*G0" .
qed

abbreviation "nested_words D \<equiv> (grid_words D Go J2, grid_words D Gi (G0*J2))"

lemma wnested_grids_spec:
  assumes fit: "1736*L*G0 < max_snat LENGTH('l::len2)"
  shows "wnested_grids TYPE('l) b L en D \<le> grid_cost (nested_words D) 20"
proof -
  let ?M = "max_snat LENGTH('l)"
  have pos: "1 \<le> G0" "0 < Gi" "0 < Go" "0 < J2" "0 < G0*J2"
    by (simp_all add: capped_count_def)
  have bound: "24*L < ?M" using mult_le_mono2[OF pos(1), of "1736*L"] fit by arith
  have small: "L < ?M" using bound by arith
  have g: "G0 < ?M" "Gi < ?M" "Go < ?M"
    by (rule le_less_trans[OF _ small], rule power_increasing, simp, simp)+
  have pow: "(2::nat)^(2*b) = G0" "(2::nat)^(3*b) = Gi" "(2::nat)^(5*b) = Go"
    by (simp only: power_mult[symmetric] mult.commute)+
  have k: "8*b < L" using less_exp[of "8*b"] by (simp only: power_mult[symmetric] mult.commute)
  have outer: "4*Go*J2 < ?M" by (rule le_less_trans[OF nested_denominators(2) fit])
  have inner: "4*Gi*(G0*J2) < ?M" unfolding nested_denominators(1) by (rule outer)
  have one: "1 \<le> 4*Go" "1 \<le> 4*Gi" by simp_all
  have n: "J2 < ?M" and j: "G0*J2 < ?M"
    using mult_le_mono1[OF one(1), of J2] mult_le_mono1[OF one(2), of "G0*J2"] outer inner by arith+
  have l: "0 < 2*L" "12*(2*L) < ?M" using bound by simp_all
  have e_eq: "en + 1 = Suc en" by simp
  note c = wgrid_count_spec[OF pos(3) l n]
  note out = wgrid_make_spec[where D=D, OF pos(3,4) outer]
  note inr = wgrid_make_spec[where D=D, OF pos(2,5) inner]
  show ?thesis unfolding wnested_grids_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use k bound bpos nested_depth(3) in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)+
     apply (rule spec_bindK[OF wbatch_power[OF g(1)[folded pow(1)]]], hypsubst)
     apply (rule spec_bindK[OF wbatch_power[OF g(2)[folded pow(2)]]], hypsubst)
     apply (rule spec_bindK[OF wbatch_power[OF g(3)[folded pow(3)]]], hypsubst)
     apply (rule spec_bindK[OF grid_add], hypsubst)
     apply (rule spec_bindK[OF grid_mul], hypsubst, simp only: pow e_eq)
     apply (rule spec_bindK[OF c], hypsubst)
     apply (rule spec_assertK[OF j])
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF out], hypsubst)
     apply (rule spec_bindK[OF inr], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemmas wnested_grids_llvm =
  llvm_costed_refinement[OF wnested_grids_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wnested_grids_spec]

end

lemma wnested_grids_credits: "Sum_any (the_acost (20 *m Kbatch_setup)) = 180"
  unfolding Kbatch_setup_def Kdeep_choice_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms separate_grids.wnested_grids_llvm wnested_grids_credits
    separate_grids.nested_denominators}) then () else error "Unexpected oracle in the nested grids"
\<close>

end
