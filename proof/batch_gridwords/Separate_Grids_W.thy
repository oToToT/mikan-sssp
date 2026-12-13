section \<open>Computing the two grids on machine words\<close>
theory Separate_Grids_W
  imports "Mikan_Word_Ops.Trial_W" "Mikan_Batch_Grids.Nested_Grid"
begin

hide_const (open) Correctness.cost

abbreviation "wgs_nat TY \<equiv> array_assn (snat_assn' TY)"

type_synonym grid_config = "nat \<times> nat \<times> nat \<times> nat"

abbreviation "grid_config_assn TY \<equiv>
  snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

definition wpub_pow2 :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_pow2 TY k = doN {
    ASSERT (k < LENGTH('l) \<and> (1::nat) << k < max_snat LENGTH('l));
    SPECc2 ''shl'' (<<) 1 k }"

sepref_register "wpub_pow2 TYPE('l::len2)"

sepref_def wpub_pow2_impl is "PR_CONST (wpub_pow2 TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_pow2_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wpub_shift_one: "(1::nat) << k = 2 ^ k"
  by (simp add: shiftl_def push_bit_eq_mult)

definition Kdeep_choice :: "(char list,nat) acost" where
  "Kdeep_choice = cost ''shl'' 1 + (cost ''add'' 1 + (cost ''icmp_sle'' 1 +
    (cost ''sub'' 1 + (mop_array_nth_cost + cost ''if'' 1))))"

lemma Kdeep_parts:
  "cost ''shl'' 1 \<le> Kdeep_choice" "cost ''add'' 1 \<le> Kdeep_choice"
  "cost ''icmp_sle'' 1 \<le> Kdeep_choice" "cost ''sub'' 1 \<le> Kdeep_choice"
  "mop_array_nth_cost \<le> Kdeep_choice" "cost ''if'' 1 \<le> Kdeep_choice"
  unfolding Kdeep_choice_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kbatch_setup :: "(char list,nat) acost" where
  "Kbatch_setup = Kdeep_choice + cost ''udiv'' 1 + cost ''mul'' 1"

lemma wfR2_Kbatch_setup: "wfR2 Kbatch_setup"
  unfolding Kbatch_setup_def Kdeep_choice_def by simp

lemma setup_parts:
  "cost ''shl'' 1 \<le> Kbatch_setup" "cost ''add'' 1 \<le> Kbatch_setup"
  "cost ''icmp_sle'' 1 \<le> Kbatch_setup" "cost ''sub'' 1 \<le> Kbatch_setup"
  "mop_array_nth_cost \<le> Kbatch_setup" "cost ''if'' 1 \<le> Kbatch_setup"
  "cost ''udiv'' 1 \<le> Kbatch_setup" "cost ''mul'' 1 \<le> Kbatch_setup"
  unfolding Kbatch_setup_def
  by (fast intro: Kdeep_parts acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wbatch_power:
  assumes pow: "2^j < max_snat LENGTH('l::len2)"
  shows "wpub_pow2 TYPE('l) j \<le> SPECT (emb (\<lambda>r. r = 2^j) (lift_acost (1 *m Kbatch_setup)))"
proof -
  have "j < LENGTH('l) - 1" using pow unfolding max_snat_def by simp
  then have shift: "j < LENGTH('l)" by simp
  show ?thesis unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF shift pow])
    using specc2_K[OF setup_parts(1), of "(<<)" "1::nat" j]
    by (simp only: wpub_shift_one)
qed

text \<open>Each grid uses the four fields of the wide-grid interface.
  They store the block width parameter, the block count, the number of
  shells and the peel thickness. The two heavy grids have the same
  shell count, but different peel thicknesses.\<close>

abbreviation "grid_cost y n \<equiv> SPECT (emb (\<lambda>r. r = y) (lift_acost (n *m Kbatch_setup)))"
abbreviation "grid_words D g n \<equiv> (g,n,4*g*n,D div (4*n))"

lemmas grid_add = specc2_K[OF setup_parts(2)]
lemmas grid_le = specc2_K[OF setup_parts(3)]
lemmas grid_sub = specc2_K[OF setup_parts(4)]
lemmas grid_if = mif_K[OF _ _ setup_parts(6)]
lemmas grid_div = specc2_K[OF setup_parts(7)]
lemmas grid_mul = specc2_K[OF setup_parts(8)]

definition wgrid_make :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (grid_config,ecost) nrest" where
  "wgrid_make TY D g n = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 4*n < max_snat LENGTH('l) \<and> 4*n*g < max_snat LENGTH('l));
     f \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     den \<leftarrow> SPECc2 ''mul'' (*) f g;
     ASSERT (f \<noteq> 0);
     peel \<leftarrow> SPECc2 ''udiv'' (div) D f;
     RETURN (g,n,den,peel) }"

sepref_register "wgrid_make TYPE('l::len2)"
sepref_def wgrid_make_impl is "uncurry2 (PR_CONST (wgrid_make TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a grid_config_assn TYPE('l)"
  unfolding PR_CONST_def wgrid_make_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wgrid_make_spec:
  assumes g: "0 < g" and n: "0 < n" and fit: "4*g*n < max_snat LENGTH('l::len2)"
  shows "wgrid_make TYPE('l) D g n \<le> grid_cost (grid_words D g n) 3"
proof -
  have s: "4*n*g < max_snat LENGTH('l)" using fit by (simp add: mult_ac)
  have gp: "1 \<le> g" using g by arith
  have t: "4*n < max_snat LENGTH('l)" using s mult_le_mono2[OF gp, of "4*n"] by linarith
  show ?thesis unfolding wgrid_make_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use n t s in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)+
     apply (rule spec_assertK, use n in simp)
     apply (rule spec_bindK[OF grid_div], hypsubst)
     apply (rule spec_retK[where n=0], simp add: mult_ac)
    by simp
qed

definition wgrid_count :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wgrid_count TY L g q = doN {
     ASSERT (12 < max_snat LENGTH('l) \<and> 12*L < max_snat LENGTH('l) \<and> g \<noteq> 0);
     m \<leftarrow> SPECc2 ''mul'' (*) 12 L;
     h \<leftarrow> SPECc2 ''udiv'' (div) m g;
     r \<leftarrow> wpub_pow2 TY q;
     ASSERT (q*h < max_snat LENGTH('l) \<and> r+q*h < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''mul'' (*) q h;
     SPECc2 ''add'' (+) r t }"

sepref_register "wgrid_count TYPE('l::len2)"
sepref_def wgrid_count_impl is "uncurry2 (PR_CONST (wgrid_count TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wgrid_count_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wgrid_count_spec:
  assumes pos: "0 < g" "0 < L"
    and fit: "12*L < max_snat LENGTH('l::len2)" "capped_count L g q < max_snat LENGTH('l)"
  shows "wgrid_count TYPE('l) L g q \<le> grid_cost (capped_count L g q) 5"
proof -
  have pow: "2^q < max_snat LENGTH('l)" using fit(2) unfolding capped_count_def by arith
  show ?thesis unfolding wgrid_count_def capped_count_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use pos fit(1) in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF grid_div], hypsubst)
     apply (rule spec_bindK[OF wbatch_power[OF pow]], hypsubst)
     apply (rule spec_assertK, use fit(2)[unfolded capped_count_def] in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule grid_add)
    by simp
qed

type_synonym grid_pair = "grid_config \<times> grid_config"

abbreviation "grid_pair_assn TY \<equiv> grid_config_assn TY \<times>\<^sub>a grid_config_assn TY"

context separate_grids
begin

lemma grid_denominators:
  "4*G0*N0 \<le> 1736*L*G0" "4*G0*H0 \<le> 1736*L*G0" "4*Go*He \<le> 1736*L*G0"
proof -
  have gp: "1 \<le> G0" by simp
  have heavy: "1536*L \<le> 1736*L*G0" using mult_le_mono2[OF gp, of "1736*L"] by arith
  show "4*G0*H0 \<le> 1736*L*G0" using heavy by (simp only: mult.assoc balances; arith)
  have "4*Go*He = 1536*L" by (simp only: mult_ac power_add[symmetric]; simp)
  then show "4*Go*He \<le> 1736*L*G0" using heavy by simp
  have "4*G0*N0 \<le> 4*G0*(384*L)" by (rule mult_le_mono2[OF local_count])
  also have "\<dots> = 1536*L*G0" by (simp add: mult_ac)
  finally show "4*G0*N0 \<le> 1736*L*G0" by linarith
qed

end

definition wseparate_grids :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (grid_pair \<times> grid_config,ecost) nrest" where
  "wseparate_grids TY b D = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 5 < max_snat LENGTH('l) \<and> 8 < max_snat LENGTH('l) \<and>
       2*b < max_snat LENGTH('l) \<and> 5*b < max_snat LENGTH('l) \<and> 8*b < max_snat LENGTH('l));
     a \<leftarrow> SPECc2 ''mul'' (*) 2 b;
     h \<leftarrow> SPECc2 ''mul'' (*) 5 b;
     k \<leftarrow> SPECc2 ''mul'' (*) 8 b;
     g \<leftarrow> wpub_pow2 TY a;
     t \<leftarrow> wpub_pow2 TY h;
     L \<leftarrow> wpub_pow2 TY k;
     ASSERT (384 < max_snat LENGTH('l) \<and> 384*L < max_snat LENGTH('l) \<and> b \<noteq> 0 \<and> g \<noteq> 0 \<and> t \<noteq> 0);
     m \<leftarrow> SPECc2 ''mul'' (*) 384 L;
     n \<leftarrow> SPECc2 ''udiv'' (div) m b;
     l \<leftarrow> SPECc2 ''udiv'' (div) m g;
     r \<leftarrow> SPECc2 ''udiv'' (div) m t;
     local \<leftarrow> wgrid_make TY D g n;
     center \<leftarrow> wgrid_make TY D g l;
     seed \<leftarrow> wgrid_make TY D t r;
     RETURN ((local,center),seed) }"

sepref_register "wseparate_grids TYPE('l::len2)"
sepref_def wseparate_grids_impl is "uncurry (PR_CONST (wseparate_grids TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a grid_pair_assn TYPE('l) \<times>\<^sub>a grid_config_assn TYPE('l)"
  unfolding PR_CONST_def wseparate_grids_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context separate_grids
begin

abbreviation "separate_words D \<equiv>
  ((grid_words D G0 N0,grid_words D G0 H0), grid_words D Go He)"

lemma wseparate_grids_spec:
  assumes fit: "1736*L*G0 < max_snat LENGTH('l::len2)"
  shows "wseparate_grids TYPE('l) b D \<le> grid_cost (separate_words D) 39"
proof -
  let ?M = "max_snat LENGTH('l)"
  have pos: "0 < G0" "0 < Go" "0 < L" "1 \<le> G0" "0 < N0" "0 < H0" "0 < He"
    by (simp_all add: less_max_iff_disj)
  have bound: "384*L < ?M" "L < ?M" using mult_le_mono2[OF pos(4), of "1736*L"] fit by arith+
  have g: "G0 < ?M" "Go < ?M" by (rule le_less_trans[OF _ bound(2)], rule power_increasing, simp, simp)+
  have pow: "(2::nat)^(2*b) = G0" "(2::nat)^(5*b) = Go" "(2::nat)^(8*b) = L"
    by (simp only: power_mult[symmetric] mult.commute)+
  have k: "8*b < ?M" using less_exp[of "8*b"] bound unfolding pow(3) by arith
  have local: "384*L div G0 = H0" by (subst balances(3)[symmetric]) simp
  have seed: "384*L div Go = He"
  proof -
    have "384*L = He*Go" by (simp only: mult.assoc nested_widths(4))
    then show ?thesis by (subst \<open>384*L = He*Go\<close>) simp
  qed
  note f = le_less_trans[OF _ fit]
  note left = wgrid_make_spec[OF pos(1,5) f[OF grid_denominators(1)], unfolded local_balance(1)]
  note center = wgrid_make_spec[OF pos(1,6) f[OF grid_denominators(2)]]
  note right = wgrid_make_spec[OF pos(2,7) f[OF grid_denominators(3)]]
  note p = wbatch_power[OF g(1)[folded pow(1)]]
  note r = wbatch_power[OF g(2)[folded pow(2)]]
  note s = wbatch_power[OF bound(2)[folded pow(3)]]
  show ?thesis unfolding wseparate_grids_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use k bpos in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)+
     apply (rule spec_bindK[OF p], hypsubst)
     apply (rule spec_bindK[OF r], hypsubst)
     apply (rule spec_bindK[OF s], hypsubst, simp only: pow)
     apply (rule spec_assertK, use bpos bound pos in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF grid_div], hypsubst)+
     apply (simp only: local_balance(1) local seed)
     apply (rule spec_bindK[OF left], hypsubst)
     apply (rule spec_bindK[OF center], hypsubst)
     apply (rule spec_bindK[OF right], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemmas wseparate_grids_llvm =
  llvm_costed_refinement[OF wseparate_grids_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wseparate_grids_spec]

end

lemma wseparate_grids_credits: "Sum_any (the_acost (39 *m Kbatch_setup)) = 351"
  unfolding Kbatch_setup_def Kdeep_choice_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms separate_grids.wseparate_grids_llvm wseparate_grids_credits
    wfR2_Kbatch_setup}) then () else error "Unexpected oracle in the two grids"
\<close>

end
