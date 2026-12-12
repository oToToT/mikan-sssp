section \<open>Preparing the wide grid from the restart parameters\<close>
theory Deep_Wide_Grid
  imports Deep_Saved Deep_Setup
begin

text \<open>Setup supplies e and tau. The number of blocks n depends on
  neither the diameter nor the current set of vertices. Only the final
  division uses D. Multiplying n by four before multiplying by the
  shell parameter g lets both computations use the same product.\<close>

definition twide_grid :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> nat \<times> nat \<times> nat) tick" where
  "twide_grid L b e tau D = do {
     twice \<leftarrow> step 1 (b+b);
     shift \<leftarrow> step 1 (twice+4);
     g \<leftarrow> step 1 (2^shift);
     x \<leftarrow> step 1 (12*L);
     y \<leftarrow> step 1 (x div g);
     h \<leftarrow> step 1 (e+1);
     t \<leftarrow> step 1 (h*y);
     j \<leftarrow> step 1 (tau+t);
     n \<leftarrow> step 1 (j+1);
     f \<leftarrow> step 1 (4*n);
     den \<leftarrow> step 1 (f*g);
     peel \<leftarrow> step 1 (D div f);
     tret (g,n,den,peel) }"

lemma twide_grid_time: "ttime (twide_grid L b e tau D) = 12"
  by (simp add: twide_grid_def)

context band_ram
begin

lemma wide_levels_bound:
  assumes C: "bconst B"
  shows "24*L \<le> B"
  using B.heavy_blocks bconst_facts(2)[OF C] unfolding B.hS_def by linarith

lemma wide_grid_eqs:
  "2^(b+b+4) = B.bG"
  "2^e + (e+1)*(12*L div B.bG) + 1 = wide_blocks L B.bG e"
  "4*n*B.bG = 4*B.bG*n"
  by (simp only: mult_2[symmetric] bG_pow, simp add: wide_blocks_def, simp add: mult_ac)

lemma twide_grid_value:
  fixes e :: nat
  defines "n \<equiv> wide_blocks L B.bG e"
  shows "tval (twide_grid L b e (2^e) D) = (B.bG,n,4*B.bG*n,D div (4*n))"
  unfolding twide_grid_def tick_simps n_def by (simp only: wide_grid_eqs)

lemma twide_grid_mag:
  assumes C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and T: "0 < T" "T \<le> Tm"
  shows "tmag (twide_grid L b e (2^e) D) \<le> B"
proof -
  let ?n = "wide_blocks L B.bG e"
  let ?y = "12*L div B.bG"
  have g: "B.bG \<le> B" by (rule band_mags(1)[OF C])
  have p: "b+b+4 < B.bG" by (subst wide_grid_eqs(1)[symmetric], rule less_exp)
  have eb: "e \<le> b" by (simp only: large(2) deep_config_powers(1)[OF large(1)])
  have a: "b+b \<le> B" "b+b+4 \<le> B" "e+1 \<le> B" using g p eb by linarith+
  have l: "12*L \<le> B" using wide_levels_bound[OF C] by linarith
  have y: "?y \<le> B" by (rule order_trans[OF div_le_dividend l])
  note W = wide_reader_bounds[OF C large(1) T, folded large(2)]
  have rest: "(e+1)*?y \<le> B" "2^e + (e+1)*?y \<le> B"
    using W(2)[folded wide_grid_eqs(2)] by linarith+
  have den: "4*B.bG*?n \<le> B" by (rule order_trans[OF mult_le_mono2 W(3)]) simp
  have f: "4*?n \<le> B"
    by (rule order_trans[OF _ den[folded wide_grid_eqs(3)]]) (use B.params_pos(1) in simp)
  have peel: "D div (4*?n) \<le> B" using bconst_facts(1)[OF C] div_le_dividend[of D "4*?n"] by linarith
  show ?thesis unfolding twide_grid_def tick_simps tmag_simps mag_simps wide_grid_eqs max.bounded_iff
    by (intro conjI a g l y rest W(2) f den peel)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name twide_grid};
  val _ = if null (Thm_Deps.all_oracles @{thms band_ram.twide_grid_value twide_grid_time
      band_ram.twide_grid_mag band_ram.wide_levels_bound})
    then () else error "Unexpected oracle in the wide grid";
\<close>

end
