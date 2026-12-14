section \<open>Computing the table of bit lengths and the grid size\<close>
theory Level_Table_W
  imports "Mikan_Local_Arrays.Cut_Tables" "Mikan_Aligned_Init.Aligned_Init_W"
begin
hide_const (open) Correctness.cost

definition wwrite_bits :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "wwrite_bits TY i g = doN {
     ASSERT (2 < max_snat LENGTH('l));
     zero \<leftarrow> SPECc2 ''icmp_eq'' (=) i 0;
     a \<leftarrow> MIf zero (RETURN 0) (doN {
       j \<leftarrow> SPECc2 ''udiv'' (div) i 2;
       h \<leftarrow> mop_array_nth g j;
       ASSERT (h+1 < max_snat LENGTH('l));
       SPECc2 ''add'' (+) h 1 });
     mop_array_upd g i a }"

definition wbit_lengths :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wbit_lengths TY n = doN {
     a \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     wfor TY 0 n (wwrite_bits TY) a }"

sepref_register "wbit_lengths TYPE('l::len2)"
sepref_def wbit_lengths_impl is "PR_CONST (wbit_lengths TYPE('l::len2))"
  :: "(wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wbit_lengths_def wwrite_bits_def wfor_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

definition prefix_bits where
  "prefix_bits n i g \<longleftrightarrow> length g=n \<and> (\<forall>j<i. g!j=bits j)"

lemma write_bits:
  assumes i: "i<n" and fit: "n < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and g: "prefix_bits n i g"
  shows "wwrite_bits TYPE('l) i g \<le> SPECT (emb (prefix_bits n (Suc i)) (lift_acost (6 *m Kveb)))"
proof -
  have len: "length g=n" using g unfolding prefix_bits_def by simp
  have ix: "i < length g" "i div 2 < length g" using len i by arith+
  have step: "bits i = g!(i div 2) + 1" if "i\<noteq>0"
  proof -
    have "i div 2 < i" using that by arith
    then have "g!(i div 2)=bits (i div 2)" using g unfolding prefix_bits_def by blast
    then show ?thesis using bits_pos[of i] that by simp
  qed
  have bound: "g!(i div 2) + 1 < max_snat LENGTH('l)" if "i\<noteq>0"
    using bits_le[of i] step[OF that] fit i by arith
  have upd: "prefix_bits n (Suc i) (g[i:=bits i])"
    using g i unfolding prefix_bits_def by (auto simp: nth_list_update less_Suc_eq)
  show ?thesis unfolding wwrite_bits_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF fit(2)])
     apply (rule spec_bindK[OF vcmp], hypsubst)
     apply (rule spec_bindK[where P="\<lambda>a. a = bits i"])
      apply (rule vif[where n="1+(1+1)"])
       apply (rule spec_retK, simp)
      apply (rule spec_bindK[OF vdiv], hypsubst)
      apply (rule spec_bindK[OF vnth[OF ix(2)]], hypsubst)
      apply (rule spec_assertK, rule bound, assumption)
      apply (rule spec_postK[OF vadd], hypsubst, rule sym, rule step, assumption)
     apply hypsubst
     apply (rule spec_postK[OF vstore[OF ix(1)]], simp add: upd)
    by simp
qed

lemma bit_lengths:
  assumes n: "n < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "wbit_lengths TYPE('l) n \<le>
     SPECT (emb (\<lambda>g. g=btab_dp n) (lift_acost (((n+1)+(n+1)) *m Kaqinit)))"
proof -
  have loop: "wfor TYPE('l) 0 n (wwrite_bits TYPE('l)) (replicate n 0) \<le>
      SPECT (emb (prefix_bits n n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n])+1) *m Kaqinit)))"
    by (rule wfor_nrule[OF zero_le n(1), where I="prefix_bits n" and C="\<lambda>_. 6 *m Kveb"])
       (simp add: prefix_bits_def, rule wfR2_costmult[OF wfR2_Kveb], rule write_bits[OF _ n],
        assumption+, simp only: costmult_one aqinit_parts, rule aqinit_parts)
  have sum: "sum_list (map (\<lambda>_. 1::nat) ys) = length ys" for ys :: "nat list" by (induction ys) simp_all
  note new = spec_weaken[OF array_new_spec narray_new_K[OF aqinit_parts(3)]]
  show ?thesis unfolding wbit_lengths_def
    apply (rule spec_bindK[OF new], hypsubst)
    apply (rule spec_postK[OF loop[unfolded sum length_upt diff_zero]])
    by (rule nth_equalityI) (use btab_dp[of n] in \<open>auto simp: prefix_bits_def\<close>)
qed

definition wprevious :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wprevious TY x = doN {
     zero \<leftarrow> SPECc2 ''icmp_eq'' (=) x 0;
     MIf zero (RETURN 0) (doN { ASSERT (1\<le>x); SPECc2 ''sub'' (-) x 1 }) }"

definition wgrid_depth :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat,ecost) nrest" where
  "wgrid_depth TY v = doN {
     ASSERT (8 < max_snat LENGTH('l));
     a \<leftarrow> wpub_bits TY v;
     p \<leftarrow> wprevious TY a;
     h \<leftarrow> wpub_bits TY p;
     k \<leftarrow> wprevious TY h;
     q \<leftarrow> SPECc2 ''udiv'' (div) k 8;
     ASSERT (q+1 < max_snat LENGTH('l) \<and> 8*(q+1) < max_snat LENGTH('l));
     b \<leftarrow> SPECc2 ''add'' (+) q 1;
     r \<leftarrow> SPECc2 ''mul'' (*) 8 b;
     L \<leftarrow> wpub_pow2 TY r;
     high \<leftarrow> SPECc2 ''icmp_slt'' (<) v L;
     n \<leftarrow> MIf high (RETURN L) (RETURN v);
     ASSERT (n+1 < max_snat LENGTH('l));
     sz \<leftarrow> SPECc2 ''add'' (+) n 1;
     RETURN (b,L,sz) }"

sepref_register "wprevious TYPE('l::len2)" "wgrid_depth TYPE('l::len2)"

sepref_def wprevious_impl is "PR_CONST (wprevious TYPE('l::len2))"
  :: "(wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l)"
  unfolding PR_CONST_def wprevious_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wgrid_depth_impl is "PR_CONST (wgrid_depth TYPE('l::len2))"
  :: "(wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l)"
  unfolding PR_CONST_def wgrid_depth_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

lemma previous: "wprevious TYPE('l::len2) x \<le> vcost (x-1) 3"
  unfolding wprevious_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF vcmp], hypsubst)
   apply (rule vif[where n=1])
    apply (rule spec_retK, simp)
   apply (rule spec_assertK, arith, rule vsub)
  by simp

definition Klevel :: "(char list,nat) acost" where
  "Klevel = Kaqinit + (Kbatch_setup + 3 *m Kpub_bits)"
lemma wfR2_Klevel: "wfR2 Klevel"
  by (simp add: Klevel_def wfR2_Kaqinit wfR2_Kbatch_setup wfR2_wpub_bits)
lemma level_parts: "Kaqinit \<le> Klevel" "Kbatch_setup \<le> Klevel" "3 *m Kpub_bits \<le> Klevel"
  "Kveb \<le> Klevel" "cost ''if'' 1 \<le> Klevel"
  unfolding Klevel_def by (fast intro: aqinit_parts(4) acost_le_trans_nat[OF Kveb_ops(3) aqinit_parts(4)]
    acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "level_cost x t \<equiv> SPECT (emb (\<lambda>r. r=x) (lift_acost (t *m Klevel)))"

lemma level_bits:
  assumes "x < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "wpub_bits TYPE('l) x \<le> level_cost (bits x) (bits x+1)"
  by (rule spec_weaken[OF wpub_bits_simr[OF assms, unfolded simr_def tbits_val tbits_time]
      costmult_mono_right[OF level_parts(3)]])
lemmas level_pow = spec_weaken[OF wbatch_power costmult_mono_right[OF level_parts(2)]]
lemmas level_prev = spec_weaken[OF previous costmult_mono_right[OF level_parts(4)]]
lemmas level_add = spec_weaken[OF vadd costmult_mono_right[OF level_parts(4)]]
lemmas level_mul = spec_weaken[OF vmul costmult_mono_right[OF level_parts(4)]]
lemmas level_div = spec_weaken[OF vdiv costmult_mono_right[OF level_parts(4)]]
lemmas level_lt = spec_weaken[OF va_lt costmult_mono_right[OF level_parts(4)]]

lemma grid_depth:
  assumes fit: "Suc (max v (band_levels v)) < max_snat LENGTH('l::len2)" "8 < max_snat LENGTH('l)"
  shows "wgrid_depth TYPE('l) v \<le> level_cost (band_bits v,band_levels v,Suc (max v (band_levels v))) (2*v+18)"
proof -
  let ?L = "band_levels v"
  let ?p = "bits v - 1"
  let ?q = "(bits ?p - 1) div 8"
  have v: "v<max_snat LENGTH('l)" "?p<max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    using fit bits_le[of v] max.cobounded1[of v ?L] by arith+
  have b: "?q+1 = band_bits v" by (simp add: band_bits_def)
  have l: "(2::nat)^(8*(?q+1)) = ?L" by (simp only: b band_levels_pow)
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have g: "i < (2::nat)^i" for i using grow[of i] by linarith
  have ld: "?L < max_snat LENGTH('l)" by (rule le_less_trans[OF max.cobounded2], rule less_trans[OF _ fit(1)], rule lessI)
  have e: "8*band_bits v < ?L" unfolding band_levels_pow by (rule g)
  have width: "?q+1 < max_snat LENGTH('l) \<and> 8*(?q+1) < max_snat LENGTH('l)"
    unfolding b using e ld by linarith
  have depth: "(2::nat)^(8*(?q+1)) < max_snat LENGTH('l)" unfolding l by (rule ld)
  have lim: "max v ?L+1<max_snat LENGTH('l)" using fit(1) by simp
  note pow = level_pow[OF depth, unfolded l]
  have high: "MIf (v < ?L) (RETURNT ?L) (RETURNT v) \<le> level_cost (max v ?L) (0+1)"
    by (rule mif_K[OF _ _ level_parts(5)]) (rule spec_retK, simp add: max_def)+
  show ?thesis unfolding wgrid_depth_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF fit(2)])
     apply (rule spec_bindK[OF level_bits[OF v(1,3)]], hypsubst)
     apply (rule spec_bindK[OF level_prev], hypsubst)
     apply (rule spec_bindK[OF level_bits[OF v(2,3)]], hypsubst)
     apply (rule spec_bindK[OF level_prev], hypsubst)
     apply (rule spec_bindK[OF level_div], hypsubst)
     apply (rule spec_assertK[OF width])
     apply (rule spec_bindK[OF level_add], hypsubst)
     apply (rule spec_bindK[OF level_mul], hypsubst)
     apply (rule spec_bindK[OF pow], hypsubst)
     apply (rule spec_bindK[OF level_lt], hypsubst)
     apply (rule spec_bindK[OF high], hypsubst)
     apply (rule spec_assertK[OF lim])
     apply (rule spec_bindK[OF level_add], hypsubst)
     apply (rule spec_retK[where n=0], simp add: band_bits_def)
    using bits_le[of v] bits_le[of ?p] by linarith
qed

end
