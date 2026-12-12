section \<open>Search radii at a deep split\<close>
theory Deep_Grid
  imports Deep_Probe "Mikan_RAM.Band_Mag" "Mikan_Deep.Deep_Parameters"
begin

context band_word_ram
begin

text \<open>The division uses the grid spacing \<open>d div 32\<close>. At a proposed
  center the same search routine uses four times this spacing. In either
  case its key cap is at most the number of vertices.\<close>

lemma deep_ram_at:
  assumes d: "2 \<le> d" "d \<le> 4*N"
    and g: "d div 32 \<le> g" "g \<le> 4*(d div 32)"
  shows "band_ram V ms bL N st to eid cl edges c g d (\<lambda>_ h. h) bb r k w lt btab Tm"
proof -
  have lower: "d div 64 \<le> g" by (rule order.trans[OF deep_division_grid(1) g(1)])
  have upper: "8*g \<le> d" using g(2) div_times_less_eq_dividend[of d 32] by linarith
  have cap: "2*g \<le> N" using upper d(2) by linarith
  have cr: "csr_regions V ms bL N st to eid cl edges c d (\<lambda>_ h. h)"
    by (rule band_search_context[where c=c, OF low d, unfolded pf])
  have Bc: "band_csr V ms bL N st to eid cl edges c g d (\<lambda>_ h. h) bb"
    by (rule band_csr.intro[OF cr], rule band_csr_axioms.intro)
      (simp_all add: bL[symmetric] bb[symmetric] lower upper band_levels_def band_bits_def)
  interpret R: band_csr V ms bL N st to eid cl edges c g d "\<lambda>_ h. h" bb by (rule Bc)
  show ?thesis
  proof (rule band_ram.intro[OF Bc RK.nat_keys_axioms], rule band_ram_axioms.intro)
    show "2*g < 2^w" by (rule le_less_trans[OF cap cap_w])
    show "\<And>x. x \<le> Tm \<Longrightarrow> btab ! x = bits x" by (rule btab)
    show "R.G.vol V \<le> Tm" using Tm unfolding ms by (simp add: R.G.vol_def)
  qed
qed

lemma deep_center_at:
  assumes d: "2 \<le> d" "d \<le> 4*N"
  shows "band_ram V ms bL N st to eid cl edges c (4*(d div 32)) d (\<lambda>_ h. h) bb r k w lt btab Tm"
  by (rule deep_ram_at[OF d _ order_refl]) simp

text \<open>Adding the key cap to an input edge cost can double the bound.
  One extra bit suffices for that sum.\<close>

lemma deep_center_const:
  assumes d: "2 \<le> d" "d \<le> 4*N" and C: "BC B"
  shows "band_ram.probe_const N to cl (4*(d div 32)) r k w Tm (2*B)"
proof -
  interpret Old: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF d])
  interpret Wide: band_ram V ms bL N st to eid cl edges c "4*(d div 32)" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule deep_center_at[OF d])
  have old: "Old.bconst B" using C d by (simp add: BC_def)
  have lo: "Suc RK.K \<le> B" "2^w \<le> B" "N \<le> B" "\<forall>out. length (to out) \<le> B"
    "2*(d div 64) + mag cl \<le> B" using old by (simp_all add: Old.bconst_def)
  have tm: "Tm \<le> B" by (rule Old.bconst_T1[OF old order_refl])
  have cap: "2*(4*(d div 32)) \<le> N" using d(2) div_times_less_eq_dividend[of d 32] by linarith
  have sum: "2*(4*(d div 32)) + mag cl \<le> 2*B" using cap lo(3,5) by linarith
  have dbl: "x \<le> B \<Longrightarrow> x \<le> 2*B" for x :: nat
    unfolding mult_2 by (rule order.trans[OF _ le_add1], assumption)
  have lengths: "\<forall>out. length (to out) \<le> 2*B" using lo(4) by (blast intro: dbl)
  show ?thesis unfolding Wide.probe_const_def
    by (intro conjI sum dbl[OF lo(1)] dbl[OF lo(2)] dbl[OF lo(3)] dbl[OF tm] lengths)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.deep_ram_at
      band_word_ram.deep_center_at band_word_ram.deep_center_const})
  then () else error "Unexpected oracle in the deep search bounds"
\<close>

end
