section \<open>A grid for cuts around surviving compact leaves\<close>
theory Batch_Grid
  imports Batch_Setup "Mikan_Deep_RAM.Deep_Wide_Grid"
begin

text \<open>The deficit bound for a surviving seed set is twice the
  depth. The block count therefore uses the next exponent. Reuse the
  depth from setup as the second summand in the last addition.\<close>

definition tbatch_grid :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> nat \<times> nat \<times> nat) tick" where
  "tbatch_grid L b e tau D = do {
     twice \<leftarrow> step 1 (b+b);
     shift \<leftarrow> step 1 (twice+4);
     g \<leftarrow> step 1 (2^shift);
     x \<leftarrow> step 1 (12*L);
     y \<leftarrow> step 1 (x div g);
     h \<leftarrow> step 1 (e+1);
     t \<leftarrow> step 1 (h*y);
     j \<leftarrow> step 1 (tau+t);
     n \<leftarrow> step 1 (j+tau);
     f \<leftarrow> step 1 (4*n);
     den \<leftarrow> step 1 (f*g);
     peel \<leftarrow> step 1 (D div f);
     tret (g,n,den,peel) }"

lemma tbatch_grid_time: "ttime (tbatch_grid L b e tau D) = 12"
  by (simp add: tbatch_grid_def)

context band_ram
begin

lemma batch_reader_bounds:
  assumes C: "bconst B" and b: "6 \<le> b" and T: "0 < T" "T \<le> Tm"
  defines "n \<equiv> capped_count L B.bG (Suc (batch_exponent b))"
  shows "n < B.bN" "n \<le> B" "4*B.bG*Suc n \<le> B"
    "D * (4*B.bG*Suc n) + D div (4*n) \<le> B" "8*(T+1) \<le> B"
proof -
  let ?e = "Suc (batch_exponent b)"
  have e: "?e < 7*b" unfolding batch_choice_exact[OF b] using b by presburger
  have pow: "(2::nat)^?e < 2^(7*b)" by (rule power_strict_increasing[OF e]) simp
  have factor: "?e * (12*L div B.bG) \<le> 7*b * (12*L div B.bG)"
    by (rule mult_le_mono1) (use e in simp)
  show n: "n < B.bN" unfolding n_def capped_count_def B.bN_def band_blocks_def using pow factor by arith
  have den: "4*B.bG*Suc B.bN \<le> B" "D * (4*B.bG*Suc B.bN) + B.lw \<le> B"
    using C unfolding bconst_def by blast+
  have less: "4*B.bG*Suc n \<le> 4*B.bG*B.bN"
    by (rule mult_le_mono2) (use n in simp)
  have room: "4*B.bG*Suc n + 1 \<le> 4*B.bG*Suc B.bN"
    using less B.params_pos(1) by (simp only: mult_Suc_right; arith)
  show grid: "4*B.bG*Suc n \<le> B" using room den(1) by arith
  have "1*Suc n \<le> 4*B.bG*Suc n" by (rule mult_le_mono1) (use B.params_pos(1) in simp)
  then show "n \<le> B" using grid by simp
  show "D * (4*B.bG*Suc n) + D div (4*n) \<le> B"
  proof -
    have "D * (4*B.bG*Suc n) + D div (4*n) \<le> D * (4*B.bG*Suc n + 1)"
      by (simp only: distrib_left mult_1_right; intro add_left_mono div_le_dividend)
    also have "\<dots> \<le> D * (4*B.bG*Suc B.bN)" by (rule mult_le_mono2[OF room])
    also have "\<dots> \<le> B" using den(2) by arith
    finally show ?thesis .
  qed
  have "4*(T+1)*2 \<le> 4*(T+1)*(T+1)" by (rule mult_le_mono2) (use T(1) in simp)
  also have "\<dots> \<le> B" by (rule bconst_T[OF C T(2)])
  finally show "8*(T+1) \<le> B" by simp
qed

lemma batch_grid_eqs:
  "2^(b+b+4) = B.bG"
  "2^e + (e+1)*(12*L div B.bG) + 2^e = capped_count L B.bG (Suc e)"
  "4*n*B.bG = 4*B.bG*n"
  by (simp only: mult_2[symmetric] bG_pow, simp add: capped_count_def algebra_simps, simp add: mult_ac)

lemma tbatch_grid_value:
  fixes e :: nat
  defines "n \<equiv> capped_count L B.bG (Suc e)"
  shows "tval (tbatch_grid L b e (2^e) D) = (B.bG,n,4*B.bG*n,D div (4*n))"
  unfolding tbatch_grid_def tick_simps n_def by (simp only: batch_grid_eqs)

lemma tbatch_grid_mag:
  assumes C: "bconst B" and large: "6 \<le> b" "e = batch_exponent b"
    and T: "0 < T" "T \<le> Tm"
  shows "tmag (tbatch_grid L b e (2^e) D) \<le> B"
proof -
  let ?n = "capped_count L B.bG (Suc e)"
  let ?y = "12*L div B.bG"
  have g: "B.bG \<le> B" by (rule band_mags(1)[OF C])
  have p: "b+b+4 < B.bG" by (subst batch_grid_eqs(1)[symmetric], rule less_exp)
  have eb: "e \<le> b" unfolding large(2) batch_choice_exact[OF large(1)] by presburger
  have a: "b+b \<le> B" "b+b+4 \<le> B" "e+1 \<le> B" using g p eb by linarith+
  have l: "12*L \<le> B" using wide_levels_bound[OF C] by linarith
  have y: "?y \<le> B" by (rule order_trans[OF div_le_dividend l])
  note W = batch_reader_bounds[OF C large(1) T, folded large(2)]
  have rest: "(e+1)*?y \<le> B" "2^e + (e+1)*?y \<le> B"
    using W(2)[folded batch_grid_eqs(2)] by linarith+
  have den: "4*B.bG*?n \<le> B" by (rule order_trans[OF mult_le_mono2 W(3)]) simp
  have f: "4*?n \<le> B"
    by (rule order_trans[OF _ den[folded batch_grid_eqs(3)]]) (use B.params_pos(1) in simp)
  have peel: "D div (4*?n) \<le> B" using bconst_facts(1)[OF C] div_le_dividend[of D "4*?n"] by linarith
  show ?thesis unfolding tbatch_grid_def tick_simps tmag_simps mag_simps batch_grid_eqs max.bounded_iff
    by (intro conjI a g l y rest W(2) f den peel)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name tbatch_grid};
  val _ = if null (Thm_Deps.all_oracles @{thms band_ram.tbatch_grid_value tbatch_grid_time
      band_ram.tbatch_grid_mag band_ram.batch_reader_bounds})
    then () else error "Unexpected oracle in the batched grid";
\<close>

end
