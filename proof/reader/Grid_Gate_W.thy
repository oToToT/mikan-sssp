section \<open>Testing when the two-grid split applies\<close>
theory Grid_Gate_W
  imports Separate_Grids_W
begin

primrec btab_dp :: "nat \<Rightarrow> nat list" where
  "btab_dp 0 = []"
| "btab_dp (Suc y) = (let a = btab_dp y in a @ [if y = 0 then 0 else Suc (a ! (y div 2))])"

lemma btab_dp: "length (btab_dp y) = y \<and> (\<forall>x<y. btab_dp y ! x = bits x)"
proof (induction y)
  case 0 then show ?case by simp
next
  case (Suc y)
  have b: "bits y = (if y = 0 then 0 else Suc (bits (y div 2)))" by (rule bits.simps)
  have h: "y \<noteq> 0 \<Longrightarrow> btab_dp y ! (y div 2) = bits (y div 2)" using Suc by simp
  have l: "length (btab_dp (Suc y)) = Suc y" using Suc by (simp add: Let_def)
  have last: "btab_dp (Suc y) ! y = bits y" using Suc h b by (simp add: Let_def nth_append)
  have prev: "\<forall>x<y. btab_dp (Suc y) ! x = bits x" using Suc by (simp add: Let_def nth_append)
  have "\<forall>x<Suc y. btab_dp (Suc y) ! x = bits x" using last prev less_Suc_eq by auto
  then show ?case using l by simp
qed

text \<open>The cutoff is a power of two. A direct shift can overflow
  when the graph is too small for any region to qualify. Look up the
  bit length of the graph volume before shifting. A zero cutoff tells
  the region test to select the band solver everywhere.\<close>

definition grid_config_of :: "nat \<Rightarrow> nat \<Rightarrow> grid_config" where
  "grid_config_of v b = (let e = nested_exponent b; t = 2^e; m = 2^(2*t)
     in (if m \<le> v then m else 0,e,t,Suc (3*e)))"

lemma grid_cutoff_exact:
  fixes b :: nat
  assumes mass: "m \<le> v"
  defines "cutoff \<equiv> fst (grid_config_of v b)"
  shows "(0 < cutoff \<and> cutoff \<le> m) \<longleftrightarrow> (2::nat)^(2*2^nested_exponent b) \<le> m"
  using mass unfolding cutoff_def grid_config_of_def Let_def by (auto split: if_splits)

lemma grid_power_test:
  "k+1 \<le> bits v \<longleftrightarrow> (2::nat)^k \<le> v"
proof
  assume "k+1 \<le> bits v"
  then show "2^k \<le> v" using bits_le_of_less[of v k] by arith
next
  assume "2^k \<le> v"
  then have "(2::nat)^k < 2^bits v" by (rule le_less_trans[OF _ less_two_power_bits])
  then show "k+1 \<le> bits v" by simp
qed

definition wgrid_setup :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (grid_config,ecost) nrest" where
  "wgrid_setup TY bt v b = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and>
       8 < max_snat LENGTH('l) \<and> 16 < max_snat LENGTH('l) \<and> 8*b < max_snat LENGTH('l) \<and>
       0 < 16*b \<and> 16*b < max_snat LENGTH('l));
     i \<leftarrow> SPECc2 ''mul'' (*) 8 b;
     L \<leftarrow> wpub_pow2 TY i;
     j0 \<leftarrow> SPECc2 ''mul'' (*) 16 b;
     x \<leftarrow> SPECc2 ''udiv'' (div) L j0;
     y \<leftarrow> mop_array_nth bt x;
     ASSERT (1 \<le> y);
     z \<leftarrow> SPECc2 ''sub'' (-) y 1;
     e \<leftarrow> SPECc2 ''udiv'' (div) z 2;
     t \<leftarrow> wpub_pow2 TY e;
     ASSERT (2*t < max_snat LENGTH('l) \<and> 2*t+1 < max_snat LENGTH('l) \<and>
       3*e < max_snat LENGTH('l) \<and> 3*e+1 < max_snat LENGTH('l));
     k \<leftarrow> SPECc2 ''mul'' (*) 2 t;
     j \<leftarrow> SPECc2 ''add'' (+) k 1;
     p \<leftarrow> SPECc2 ''mul'' (*) 3 e;
     count \<leftarrow> SPECc2 ''add'' (+) p 1;
     r \<leftarrow> mop_array_nth bt v;
     used \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) j r;
     cutoff \<leftarrow> MIf used (wpub_pow2 TY k) (RETURN 0);
     RETURN (cutoff,e,t,count) }"

sepref_register "wgrid_setup TYPE('l::len2)"
sepref_def wgrid_setup_impl is "uncurry2 (PR_CONST (wgrid_setup TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a grid_config_assn TYPE('l)"
  unfolding PR_CONST_def wgrid_setup_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma wgrid_cutoff_spec:
  assumes fit: "v < max_snat LENGTH('l::len2)"
  shows "MIf (k+1 \<le> bits v) (wpub_pow2 TYPE('l) k) (RETURNT 0) \<le>
    grid_cost (if 2^k \<le> v then 2^k else 0) (1+1)"
  unfolding grid_power_test
  apply (rule grid_if)
   apply (rule spec_postK[OF wbatch_power], rule le_less_trans[OF _ fit], assumption, simp)
  by (rule spec_retK, simp)

context separate_grids
begin

lemma wgrid_setup_spec:
  assumes table: "bt = btab_dp (Suc (max v L))"
    and fit: "L < max_snat LENGTH('l::len2)" "v < max_snat LENGTH('l)"
  shows "wgrid_setup TYPE('l) bt v b \<le> grid_cost (grid_config_of v b) 16"
proof -
  let ?x = "L div (16*b)"
  have below: "?x < Suc (max v L)" "v < Suc (max v L)"
    using div_le_dividend[of L "16*b"] by arith+
  have index: "v < length bt" and bits_at_v: "bt!v = bits v"
    and slot: "?x < length bt" and bits_at_x: "bt!?x = bits ?x"
    using btab_dp[of "Suc (max v L)", folded table] below by auto
  have eq: "(2::nat)^(8*b) = L" by (simp only: power_mult[symmetric] mult.commute)
  have k: "8*b < L" using less_exp[of "8*b"] by (simp only: eq)
  have pos: "16*b*1 \<le> 16*b*tn^2" by (rule mult_le_mono2) simp
  then have j: "16*b \<le> L" using nested_balance(2) by arith
  have nz: "1 \<le> bits ?x"
  proof -
    have "0 < ?x" using j bpos by (simp add: div_greater_zero_iff)
    then show ?thesis by (simp add: bits_pos)
  qed
  have t: "tn < max_snat LENGTH('l)" by (rule le_less_trans[OF nested_depth(2) fit(1)])
  have bound: "4*tn < max_snat LENGTH('l)"
    by (rule le_less_trans[OF nested_depth(1)], rule le_less_trans[OF _ fit(1)], rule power_increasing) simp_all
  have e_eq: "(bits ?x - 1) div 2 = en" by (simp only: nested_exponent_def deficit_def)
  show ?thesis unfolding wgrid_setup_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use fit(1) bpos k j in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF wbatch_power[OF fit(1)[folded eq]]], hypsubst, simp only: eq)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF grid_div], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF slot setup_parts(5)]], hypsubst, simp only: bits_at_x)
     apply (rule spec_assertK[OF nz])
     apply (rule spec_bindK[OF grid_sub], hypsubst)
     apply (rule spec_bindK[OF grid_div], hypsubst, simp only: e_eq)
     apply (rule spec_bindK[OF wbatch_power[OF t]], hypsubst)
     apply (rule spec_assertK, use bound less_exp[of en] nested_balance(1) in arith)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF grid_add], hypsubst)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF grid_add], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF index setup_parts(5)]], hypsubst, simp only: bits_at_v)
     apply (rule spec_bindK[OF grid_le], hypsubst)
     apply (rule spec_bindK[OF wgrid_cutoff_spec[OF fit(2)]], hypsubst)
     apply (rule spec_retK[where n=0], simp add: grid_config_of_def Let_def)
    by simp
qed

lemmas wgrid_setup_llvm =
  llvm_costed_refinement[OF wgrid_setup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wgrid_setup_spec]

end

lemma wgrid_setup_credits: "Sum_any (the_acost (16 *m Kbatch_setup)) = 144"
  unfolding Kbatch_setup_def Kdeep_choice_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms separate_grids.wgrid_setup_llvm wgrid_setup_credits grid_cutoff_exact})
  then () else error "Unexpected oracle in the two-grid cutoff"
\<close>

text \<open>In the solver the exponent comes from the bit length of
  the graph volume. The following bound supplies the word-size
  premise for all four grids, independently of the current region.\<close>

lemma grid_word_size:
  "1736 * band_levels v * ((2::nat)^band_bits v)^2 \<le> 113770496 * (Suc (bits v))^2"
proof -
  have g: "((2::nat)^band_bits v)^2 \<le> band_levels v"
    unfolding band_levels_def by (rule power_increasing) simp_all
  note l = band_levels_le[of v]
  have coeff: "1736 * (256 * u) * (256 * u) = 113770496 * u^2" for u :: nat
    by (simp add: mult_ac power2_eq_square)
  have "1736 * band_levels v * ((2::nat)^band_bits v)^2 \<le>
      1736 * (256 * Suc (bits v)) * (256 * Suc (bits v))"
    by (rule mult_le_mono[OF mult_le_mono2[OF l] order_trans[OF g l]])
  also have "\<dots> = 113770496 * (Suc (bits v))^2" by (rule coeff)
  finally show ?thesis .
qed

lemma wgrid_setup_public:
  assumes table: "bt = btab_dp (Suc (max v (band_levels v)))"
    and fit: "band_levels v < max_snat LENGTH('l::len2)" "v < max_snat LENGTH('l)"
  shows "wgrid_setup TYPE('l) bt v (band_bits v) \<le> grid_cost (grid_config_of v (band_bits v)) 16"
  by (rule separate_grids.wgrid_setup_spec[OF separate_grids.intro[OF band_levels_bound(2)] table[unfolded band_levels_def]
      fit(1)[unfolded band_levels_def] fit(2)])

lemma fold_add: "fold (\<lambda>x a. a + g x) xs a = a + sum_list (map g xs)"
  by (induction xs arbitrary: a) (simp_all add: add.assoc)

subsection \<open>Passes over the piece\<close>

definition wsumb :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wsumb TY mass Ps i a = doN {
     v \<leftarrow> mop_array_nth Ps i;
     m \<leftarrow> mop_array_nth mass v;
     ASSERT (a + m < max_snat LENGTH('l));
     SPECc2 ''add'' (+) a m }"

definition wsum :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wsum TY mass Ps np = wfor TY 0 np (wsumb TY mass Ps) 0"

sepref_register "wsumb TYPE('l::len2)" "wsum TYPE('l::len2)"

sepref_def wsumb_impl is "uncurry3 (PR_CONST (wsumb TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wsumb_def
  by sepref

sepref_def wsum_impl is "uncurry2 (PR_CONST (wsum TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wsum_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition blk_sb :: "(char list, nat) acost" where
  "blk_sb = mop_array_nth_cost + mop_array_nth_cost + cost ''add'' 1"

lemma wfR2_blk_sb: "wfR2 blk_sb" unfolding blk_sb_def by simp

lemma wsumb_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length mass" and f: "a + mass ! (Ps ! i) < max_snat LENGTH('l::len2)"
  shows "wsumb TYPE('l) mass Ps i a \<le> SPECT (emb (\<lambda>r. r = a + mass ! (Ps ! i)) (lift_acost blk_sb))"
  unfolding wsumb_def SPECc2_def mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_sb_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use i v f in simp; fail))+
  done

lemma sum_take_le: "sum_list (map (g :: 'a \<Rightarrow> nat) (take n xs)) \<le> sum_list (map g xs)"
proof -
  have "sum_list (map g xs) = sum_list (map g (take n xs)) + sum_list (map g (drop n xs))"
    by (metis append_take_drop_id map_append sum_list_append)
  then show ?thesis by simp
qed

lemma wsum_simr:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length mass"
    and S: "sum_list (map ((!) mass) Ps) < max_snat LENGTH('l)"
    and K: "blk_sb + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (step (2 * length Ps + 1) (sum_list (map ((!) mass) Ps))) (wsum TYPE('l) mass Ps np)"
proof -
  let ?f = "\<lambda>x a. a + mass ! x"
  have e: "simr (=) K (step (2 * length Ps + 1) (sum_list (map ((!) mass) Ps))) (wsum TYPE('l) mass Ps np)
      \<longleftrightarrow> simr (=) K (tfoldl 2 ?f Ps 0) (wsum TYPE('l) mass Ps np)"
    by (rule simr_cong) (simp_all add: tfoldl_parts fold_add)
  have T: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 2 ?f Ps 0) (wfor TYPE('l) 0 (length Ps) (wsumb TYPE('l) mass Ps) 0)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length Ps < max_snat LENGTH('l)" using np by simp
    show "(0::nat) = 0" "True" by simp_all
    show "wfR2 blk_sb" by (rule wfR2_blk_sb)
    show "blk_sb + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K" by (rule K(1), rule K(2))
  next
    fix i t assume i: "i < length Ps" and t: "t = fold ?f (take i Ps) 0"
    have ts: "t = sum_list (map ((!) mass) (take i Ps))" using t by (simp add: fold_add)
    have sl: "t + mass ! (Ps ! i) = sum_list (map ((!) mass) (take (Suc i) Ps))"
      using i ts by (simp add: take_Suc_conv_app_nth)
    have f: "t + mass ! (Ps ! i) < max_snat LENGTH('l)"
      using sl sum_take_le[of "(!) mass" "Suc i" Ps] S by linarith
    have v: "Ps ! i < length mass" using V i by simp
    show "wsumb TYPE('l) mass Ps i t \<le> SPECT (emb (\<lambda>t'. t' = ?f (Ps ! i) (fold ?f (take i Ps) 0) \<and> True) (lift_acost blk_sb))"
      using wsumb_spec[OF i v f] t by simp
  qed
  show ?thesis unfolding e unfolding wsum_def np(1) by (rule simr_rel[OF T]) simp
qed

text \<open>The scan visits each vertex once. Its sum is returned for
  use as the mass of the next division. The positivity test
  handles the global disable case, including the empty region.\<close>

definition wgrid_gate :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (bool \<times> nat,ecost) nrest" where
  "wgrid_gate TY mass vs n cutoff = doN {
    total \<leftarrow> wsum TY mass vs n;
    used \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) 1 cutoff;
    active \<leftarrow> MIf used (SPECc2 ''icmp_sle'' (\<le>) cutoff total) (RETURN False);
    RETURN (active,total) }"

sepref_register "wgrid_gate TYPE('l::len2)"
sepref_def wgrid_gate_impl is "uncurry3 (PR_CONST (wgrid_gate TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wgrid_gate_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kgrid_gate :: "(char list,nat) acost" where
  "Kgrid_gate = ((blk_sb + for_it_cost) + (for_exit_cost + cost ''icmp_sle'' 1)) + cost ''if'' 1"

lemma wfR2_Kgrid_gate: "wfR2 Kgrid_gate" by (simp add: Kgrid_gate_def blk_sb_def for_it_cost_def for_exit_cost_def)

lemma grid_gate_parts:
  "blk_sb + for_it_cost \<le> Kgrid_gate" "for_exit_cost \<le> Kgrid_gate"
  "cost ''icmp_sle'' 1 \<le> Kgrid_gate" "cost ''if'' 1 \<le> Kgrid_gate"
  unfolding Kgrid_gate_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma grid_compare:
  "MIf (1 \<le> c) (SPECc2 ''icmp_sle'' (\<le>) c m) (RETURNT False) \<le>
    SPECT (emb (\<lambda>r. r = (0 < c \<and> c \<le> (m::nat))) (lift_acost ((1+1) *m Kgrid_gate)))"
  apply (rule mif_K[OF _ _ grid_gate_parts(4)])
   apply (rule spec_postK[OF specc2_K[OF grid_gate_parts(3)]], simp)
  by (rule spec_retK, simp)

context word_rows
begin

abbreviation "grid_cutoff \<equiv> fst (grid_config_of volume bandb)"

lemma wgrid_gate_spec:
  assumes vs: "distinct vs" "set vs \<subseteq> V"
    and fit: "N < max_snat LENGTH('l::len2)" "volume < max_snat LENGTH('l)"
  shows "wgrid_gate TYPE('l) masses vs (length vs) grid_cutoff \<le>
    SPECT (emb (\<lambda>r. r = ((2::nat)^(2*2^nested_exponent bandb) \<le> region_mass (set vs),region_mass (set vs)))
      (lift_acost ((2 * length vs + 4) *m Kgrid_gate)))"
proof -
  note small = deep_region_mass[OF vs]
  have v: "\<forall>i\<in>set vs. i < length masses" using vs(2) by (auto simp: masses_def)
  have pay: "blk_sb + for_it_cost \<le> 2 *m Kgrid_gate" "for_exit_cost \<le> 1 *m Kgrid_gate"
    by (rule le_nK[OF grid_gate_parts(1)], simp, rule le_nK[OF grid_gate_parts(2)], simp)
  note sum = wsum_simr[OF refl le_less_trans[OF small(2) fit(1)] v le_less_trans[OF small(1) fit(2)] pay,
      unfolded simr_def tick_simps]
  note eq = sum_list_distinct_conv_sum_set[OF vs(1)]
  note answer = grid_cutoff_exact[where b=bandb, OF small(1)[unfolded eq]]
  show ?thesis unfolding wgrid_gate_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF sum], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF grid_gate_parts(3)]], hypsubst)
     apply (rule spec_bindK[OF grid_compare], hypsubst)
     apply (rule spec_retK[where n=0], simp only: eq answer)
    by simp
qed

lemmas wgrid_gate_llvm =
  llvm_costed_refinement[OF wgrid_gate_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wgrid_gate_spec]

end

lemma wgrid_gate_credits: "Sum_any (the_acost ((2*n+4) *m Kgrid_gate)) = (2*n+4)*14"
  unfolding Kgrid_gate_def blk_sb_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms word_rows.wgrid_gate_llvm wfR2_Kgrid_gate wgrid_gate_credits
      grid_word_size wgrid_setup_public}) then () else error "Unexpected oracle in the grid test"
\<close>

end
