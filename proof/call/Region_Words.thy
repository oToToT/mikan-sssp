section \<open>A polynomial bound on every word in the regional solver\<close>
theory Region_Words
  imports Node_Budget "Mikan_Grid_Model.Region_Clock"
begin
hide_const (open) Correctness.cost

text \<open>All bounds count a constant number of words per integer. The larger
  envelope also covers intermediate products, array end addresses and the
  timestamps of cleared queues. It is independent of the recursion depth.

  The grid parameters are at most a constant times \<open>L\<close> or \<open>L\<^sup>2\<close>, where \<open>L\<close>
  is the number of band levels. \<open>L\<close> is at least 256 and grows like the
  logarithm of the volume: it equals 256 below \<open>2\<^sup>2\<^sup>5\<^sup>6\<close>. So the envelope is
  quadratic in the size \<open>u\<close>, with \<open>L\<^sup>2\<close> as a separate factor. The only
  quadratic term in \<open>u\<close> comes from \<open>bconst\<close>.\<close>

abbreviation "calc_limit (u::nat) (L::nat) \<equiv> 4*((u+1)*(u+1)) + 4096*((u+1)*(L*L))"

lemma fit_three:
  fixes u L :: nat
  assumes p: "1\<le>L" and a: "a\<le>L" and b: "b\<le>385*L" and D: "D\<le>u"
  shows "4*a*Suc b \<le> 1544*(L*L)"
        "D*(4*a*Suc b) \<le> 1544*(u*(L*L))" "4*a*b \<le> 1544*(L*L)"
proof -
  have sb: "Suc b \<le> 386*L" using b p by arith
  have "4*a*Suc b \<le> (4*L)*(386*L)"
    by (rule mult_le_mono[OF mult_le_mono2[OF a] sb])
  also have "\<dots> = 1544*(L*L)" by (simp add: mult_ac)
  finally show m: "4*a*Suc b \<le> 1544*(L*L)" .
  have "D*(4*a*Suc b) \<le> u*(1544*(L*L))" by (rule mult_le_mono[OF D m])
  then show "D*(4*a*Suc b) \<le> 1544*(u*(L*L))" by (simp only: mult.left_commute)
  show "4*a*b \<le> 1544*(L*L)" by (rule order_trans[OF _ m], simp)
qed

lemma calc_grows:
  fixes u L :: nat
  assumes u: "1 \<le> u"
  shows "u \<le> u*u" "u*u \<le> u*(u*u)" "u \<le> calc_limit u L"
proof -
  show a: "u \<le> u*u" using mult_le_mono1[OF u, of u] by simp
  show b: "u*u \<le> u*(u*u)" by (rule mult_le_mono2[OF a])
  have "u \<le> (u+1)*(u+1)" by (simp add: algebra_simps)
  then show "u \<le> calc_limit u L" by linarith
qed

text \<open>Facts about the envelope that the proofs below combine by linear arithmetic.\<close>

lemma calc_parts:
  fixes u L x :: nat
  assumes L: "256 \<le> L" and uL: "L \<le> u"
  shows "u+1 \<le> (u+1)*(u+1)" "4*((u+1)*(u+1)) \<le> calc_limit u L"
    "x \<le> 4095 \<Longrightarrow> x*(u*(L*L)) + u \<le> calc_limit u L"
    "x \<le> 1048576 \<Longrightarrow> x*(L*L) \<le> 4096*((u+1)*(L*L))"
    "x \<le> 4096 \<Longrightarrow> x*(L*L) \<le> calc_limit u L"
proof -
  show "u+1 \<le> (u+1)*(u+1)" by (rule le_square)
  show "4*((u+1)*(u+1)) \<le> calc_limit u L" by simp
  have LL: "1 \<le> L*L" using L by simp
  have uLL: "u \<le> u*(L*L)" using mult_le_mono2[OF LL, of u] by simp
  have big: "256*(L*L) \<le> (u+1)*(L*L)" using L uL by (intro mult_le_mono1) simp
  show "x*(L*L) \<le> 4096*((u+1)*(L*L))" if x: "x \<le> 1048576"
  proof -
    have "x*(L*L) \<le> 1048576*(L*L)" by (rule mult_le_mono1[OF x])
    also have "\<dots> = 4096*(256*(L*L))" by simp
    also have "\<dots> \<le> 4096*((u+1)*(L*L))" by (rule mult_le_mono2[OF big])
    finally show ?thesis .
  qed
  show "x*(L*L) \<le> calc_limit u L" if x: "x \<le> 4096"
  proof -
    have a: "x*(L*L) \<le> 4096*(L*L)" by (rule mult_le_mono1[OF x])
    have b: "L*L \<le> (u+1)*(L*L)" using mult_le_mono1[of 1 "u+1" "L*L"] by simp
    show ?thesis using a b by linarith
  qed
  show "x*(u*(L*L)) + u \<le> calc_limit u L" if x: "x \<le> 4095"
  proof -
    have a: "x*(u*(L*L)) \<le> 4095*(u*(L*L))" by (rule mult_le_mono1[OF x])
    have b: "u*(L*L) \<le> (u+1)*(L*L)" by (rule mult_le_mono1) simp
    show ?thesis using a b uLL by linarith
  qed
qed

lemma calc_limit_mono:
  fixes u v L M :: nat
  assumes "u \<le> v" "L \<le> M"
  shows "calc_limit u L \<le> calc_limit v M"
  using assms by (intro add_mono mult_le_mono2 mult_le_mono) simp_all

lemma calc_cubic:
  fixes u L :: nat
  assumes u: "1 \<le> u" and uL: "L \<le> u"
  shows "calc_limit u L + 8 \<le> 1000008 * (u*(u*u))"
proof -
  have a: "u+1 \<le> 2*u" using u by simp
  have s: "(u+1)*(u+1) \<le> (2*u)*(2*u)" by (rule mult_le_mono[OF a a])
  have t: "(u+1)*(L*L) \<le> (2*u)*(u*u)" by (intro mult_le_mono a uL)
  have c: "u*u \<le> u*(u*u)" "1 \<le> u*(u*u)" using u by (simp_all add: mult_le_mono2)
  have e: "(2*u)*(2*u) = 4*(u*u)" "(2*u)*(u*u) = 2*(u*(u*u))" by simp_all
  show ?thesis using s t c unfolding e by linarith
qed

context band_ram
begin

lemma levels_low: "256 \<le> L"
proof -
  have t: "2 \<le> (2::nat)^b" using b_pos by (cases b) simp_all
  have "(2::nat)^8 \<le> (2^b)^8" by (rule power_mono[OF t]) simp
  then show ?thesis unfolding L_band by simp
qed

lemma band_envelope:
  assumes big: "1\<le>u" "Suc Tm\<le>u" "N\<le>u" "\<And>out. length (to out)\<le>u"
      "mag cst \<le> u" "L \<le> u" "d \<le> u" "RK.K \<le> u" "2^w \<le> u"
  shows "bconst (calc_limit u L)"
proof -
  have D: "D \<le> u" using D_upper big(7) by arith
  have L1: "1 \<le> L" using levels_low by simp
  have n: "B.bN\<le>385*L" "B.bH\<le>385*L"
    using B.bill_params(1,7) mult_le_mono1[OF b_pos, of B.bN]
          mult_le_mono1[OF b_pos, of B.bH] by linarith+
  have g: "B.bG\<le>L" by (rule B.bill_params(4))
  note b = fit_three[OF L1 g n(1) D]
  note h = fit_three[OF L1 g n(2) D]
  note c = calc_parts[OF levels_low big(6)]
  have lw: "B.lw\<le>D" unfolding B.lw_def by simp
  have t: "4*(Tm+1)*(Tm+1) \<le> 4*((u+1)*(u+1))"
    unfolding mult.assoc using big(2) by (intro mult_le_mono) simp_all
  have LL: "L \<le> L*L" using L1 by simp
  have rest: "512*B.bH + 512*B.bN \<le> 394240*(L*L)" using n LL by linarith
  have mix: "394240*(L*L) + 128*(1544*(L*L)) + 128*(1544*(L*L)) \<le> 4096*((u+1)*(L*L))"
    using c(4)[of 789504] by simp
  show ?thesis unfolding bconst_def B.hS_def B.bS_def
    using big(1,3,5,7,8,9) D n b h lw t c(1) c(3)[of 1544] c(5)[of 1544] rest mix
    apply (intro conjI)
    subgoal by linarith
    subgoal by linarith
    subgoal by linarith
    subgoal by (rule allI, rule order_trans[OF big(4) calc_grows(3)[OF big(1)]])
    by linarith+
qed

lemma grid_envelope:
  assumes big: "1\<le>u" "L \<le> u" "d \<le> u"
  shows "4 * Gr.G0 * Suc Gr.N0 \<le> calc_limit u L" "D * (4 * Gr.G0 * Suc Gr.N0) + cap_peel \<le> calc_limit u L"
    "4*Gr.Go*Suc Gr.J2 \<le> calc_limit u L" "D*(4*Gr.Go*Suc Gr.J2) \<le> calc_limit u L"
    "48*Gr.L \<le> calc_limit u L" "1736*Gr.L*Gr.G0 \<le> calc_limit u L"
proof -
  have D: "D \<le> u" using D_upper big(3) by arith
  have l: "Gr.L = L" by (simp only: L_band)
  have L1: "1 \<le> L" using levels_low by simp
  have z: "Gr.G0\<le>L" "Gr.G1\<le>L" "Gr.Go\<le>L"
    by (rule order_trans[OF _ eq_imp_le[OF l]], rule power_increasing, simp_all)+
  have g: "Gr.N0\<le>385*L" "Gr.J2\<le>385*L"
    using Gr.local_count Gr.nested_count l z(2) by linarith+
  note c = calc_parts[OF levels_low big(2)]
  have sq: "L \<le> L*L" by (rule le_square)
  have peel: "cap_peel \<le> u*(L*L)"
    by (rule order_trans[OF div_le_dividend mult_le_mono[OF D order_trans[OF z(1) sq]]])
  have size: "1736*Gr.L*Gr.G0 \<le> 1736*(L*L)"
    unfolding mult.assoc l by (intro mult_le_mono[OF order_refl] mult_le_mono[OF order_refl z(1)])
  have LL: "48*Gr.L \<le> 48*(L*L)" unfolding l using sq by simp
  show "4 * Gr.G0 * Suc Gr.N0 \<le> calc_limit u L" "D * (4 * Gr.G0 * Suc Gr.N0) + cap_peel \<le> calc_limit u L"
    "4*Gr.Go*Suc Gr.J2 \<le> calc_limit u L" "D*(4*Gr.Go*Suc Gr.J2) \<le> calc_limit u L"
    "48*Gr.L \<le> calc_limit u L" "1736*Gr.L*Gr.G0 \<le> calc_limit u L"
    using c(3)[of 1545] c(5)[of 1544] c(5)[of 1736] c(5)[of 48] peel size LL
      fit_three[OF L1 z(1) g(1) D] fit_three[OF L1 z(3) g(2) D] by linarith+
qed

end

definition solver_base :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "solver_base N m v Z = Suc (max v (band_levels v)) + 8*N + m + Z"
definition solver_credit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "solver_credit N m v Z = 2*(Z+5*N+4) + m + scale_time v + 1"
definition solver_max :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "solver_max N m v Z = (calc_limit (solver_base N m v Z) (band_levels v) + 8)^3 +
     2 * solver_credit N m v Z + 1"

lemma solver_ceiling:
  assumes "solver_max N m v Z < max_snat LENGTH('l::len2)"
  defines "H \<equiv> calc_limit (solver_base N m v Z) (band_levels v)"
  shows "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l)" "H < max_snat LENGTH('l)"
    "2 * solver_credit N m v Z + 1 < max_snat LENGTH('l)"
proof -
  have fit: "(H+8)^3 + 2 * solver_credit N m v Z + 1 < max_snat LENGTH('l)"
    using assms by (simp only: solver_max_def)
  have "H+8 \<le> (H+8)^3" by (rule self_le_power) simp_all
  then show "H < max_snat LENGTH('l)" "2 * solver_credit N m v Z + 1 < max_snat LENGTH('l)"
    using fit by linarith+
  show "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l)"
    using fit unfolding power3_eq_cube by linarith
qed

context word_rows
begin

abbreviation "row_capacity \<equiv> max (length ef) (max (length (to True)) (length (to False)))"
abbreviation "level_cap \<equiv> max volume bandL"
abbreviation "level_cache \<equiv> btab_dp (Suc level_cap)"
abbreviation "rank_bits \<equiv> bits (4*N)"
abbreviation "rank_table \<equiv> level_table 1 (2^rank_bits)"
abbreviation "work_base c \<equiv> solver_base N row_capacity volume (mag (costs c))"
abbreviation "work_limit c \<equiv> calc_limit (work_base c) bandL"
abbreviation "work_credit c \<equiv> solver_credit N row_capacity volume (mag (costs c))"
abbreviation "work_max c \<equiv> solver_max N row_capacity volume (mag (costs c))"

lemma volume_vertices: "N\<le>volume" using G.card_le_vol[OF subset_refl] by (simp add: G.vol_def)
lemma room_rows: "length (to out)\<le>row_capacity" "length ef \<le> row_capacity" by (cases out; simp)+
lemma work_base_bound: "1\<le>work_base c" "Suc level_cap \<le> work_base c" "8*N\<le>work_base c"
    "row_capacity \<le> work_base c" "mag (costs c) \<le> work_base c" "bandL \<le> work_base c"
  unfolding solver_base_def using max.cobounded2[of volume bandL] by linarith+

lemma credit_bounds: "2 * (mag (costs c) + 5*N + 4) \<le> work_credit c"
    "row_capacity \<le> work_credit c" "scale_time volume + 1 \<le> work_credit c"
  unfolding solver_credit_def by arith+

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int" and TY :: "'l::len2 itself"
  assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> c u v" and fit: "work_max c < max_snat LENGTH('l)"
begin

lemma solver_signed: "signed_rows N (st True) (to True) (eid True) (costs c) edges c"
proof -
  interpret P: pot_ctx N "st True" "to True" "eid True" "st False" "to False" "eid False" "costs c"
    masses 1 384 edges c by (rule signed_context[OF low])
  show ?thesis by unfold_locales (rule P.csr0 | rule P.E0 | rule P.E0' | rule P.lowc | assumption)+
qed

lemma solver_grid:
  assumes X: "X \<subseteq> V" and d: "2 \<le> d" "d \<le> 4*card X"
  shows "nested_word_ram TYPE('l) V masses bandL N st to eid (costs c) edges c (d div 32) d (\<lambda>_ h. h)
       bandb 1 rank_bits rank_bits rank_table level_cache level_cap (work_limit c) row_capacity"
proof -
  interpret G0: grid_csr V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h" bandb
    by (rule grid_context[OF low X d])
  have dn: "d \<le> 4*N" using card_mono[OF _ X] d(2) by simp
  have cap: "2*(d div 32) < (2::nat)^rank_bits" using dn less_two_power_bits[of "4*N"] by arith
  interpret R: band_ram V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h" bandb
      1 rank_bits rank_bits rank_table level_cache level_cap
    apply (rule band_ram.intro[OF G0.band_csr_axioms])
     apply (rule nat_keys.intro, simp, simp, rule refl)
    apply (rule band_ram_axioms.intro[OF cap])
     apply (use btab_dp[of "Suc level_cap"] in \<open>metis less_Suc_eq_le\<close>)
    unfolding G0.G.vol_def by (rule max.cobounded1)
  let ?u = "work_base c"
  note u = work_base_bound[where c=c]
  note bound = solver_ceiling[OF fit]
  have w: "0<4*N" using npos by arith
  have r: "rank_bits * (2::nat)^1 = rank_bits*2" by simp
  have n: "N \<le> ?u" "d \<le> ?u" "rank_bits * (2::nat)^1 \<le> ?u" "2^rank_bits \<le> ?u"
    by (insert npos dn u(3) bits_le[of "4*N"] two_power_bits[OF w] r; linarith)+
  note b = R.band_envelope[OF u(1,2) n(1) order_trans[OF room_rows(1) u(4)] u(5,6) n(2,3,4)]
  note g = R.grid_envelope[OF u(1,6) n(2)]
  have size: "24*bandL < max_snat LENGTH('l)" using g(5) bound(2)
    by (simp only: band_levels_def; linarith)
  have bn: "bits N \<le> bandL" by (rule order_trans[OF bits_mono[OF volume_vertices] bits_le_levels])
  have m: "row_capacity \<le> work_limit c" by (rule order_trans[OF u(4) calc_grows(3)[OF u(1)]])
  have L: "length masses=N" by (simp add: masses_def)
  have T: "level_cap < length level_cache" using btab_dp[of "Suc level_cap"] by arith
  show ?thesis
    apply (rule nested_word_ram.intro, rule grid_word_ram.intro, rule local_grid_ram.intro[OF R.band_ram_axioms])
      apply (rule local_grid_ram_axioms.intro[OF L bn b m room_rows(1) bound(1) size g(1,2) T])
     apply (rule grid_word_ram_axioms.intro[OF G0.grid_scale])
    by (rule nested_word_ram_axioms.intro[OF g(3,4,5)])
qed

lemma grid_room:
  "1736*((2::nat)^bandb)^8*((2::nat)^bandb)^2 < max_snat LENGTH('l)"
proof -
  have l: "((2::nat)^bandb)^8 = bandL" by (simp only: band_levels_def)
  have g: "((2::nat)^bandb)^2 \<le> bandL" unfolding l[symmetric] by (rule power_increasing) simp_all
  have a: "1736*((2::nat)^bandb)^8*((2::nat)^bandb)^2 \<le> 1736*(bandL*bandL)"
    unfolding mult.assoc l by (rule mult_le_mono2[OF mult_le_mono2[OF g]])
  have L0: "256 \<le> bandL"
  proof -
    have "8 \<le> 8*bandb" using band_levels_bound(2)[of volume] by simp
    then have "(2::nat)^8 \<le> 2^(8*bandb)" by (rule power_increasing) simp
    then show ?thesis by (simp add: band_levels_pow)
  qed
  have k: "1736 * (bandL*bandL) \<le> work_limit c" by (rule calc_parts(5)[OF L0 work_base_bound(6)[of c]]) simp
  show ?thesis using a k solver_ceiling(2)[OF fit] by linarith
qed

end

abbreviation "solver_graph c \<equiv> (st True,to True,eid True,costs c)"
abbreviation "solver_cutoff \<equiv> fst (grid_config_of volume bandb)"
abbreviation "solver_data c \<equiv> nested_word_ram.region_data masses bandL N st to eid (costs c)
     bandb level_cache row_capacity solver_cutoff"
abbreviation "solver_state c p \<equiv> node_memory N (solver_graph c) (solver_data c p)"

end

lemma solver_polynomial:
  "solver_max N m v Z \<le> 2^88 * (solver_base N m v Z)^9"
proof -
  let ?u = "solver_base N m v Z"
  have p: "1 \<le> ?u" "Suc v \<le> ?u" "8*N+m+Z \<le> ?u" "band_levels v \<le> ?u" unfolding solver_base_def
    using max.cobounded1[of v "band_levels v"] max.cobounded2[of v "band_levels v"] by arith+
  have a: "1 \<le> ?u^3" by (rule one_le_power[OF p(1)])
  have b: "?u^3 \<le> ?u^9" "?u \<le> ?u^9"
    by (rule power_increasing, simp, rule p(1), rule self_le_power, rule p(1), simp)
  have upper: "calc_limit ?u (band_levels v)+8 \<le> 1000008 * ?u^3"
    using calc_cubic[OF p(1,4)] unfolding power3_eq_cube mult.assoc .
  have cube: "(calc_limit ?u (band_levels v)+8)^3 \<le> 1000008^3 * ?u^9"
    using power_mono[OF upper, of 3] by (simp add: power_mult_distrib power_mult[symmetric])
  have scale: "scale_time v \<le> 2^78 * ?u^9"
    by (rule order_trans[OF scale_time_polynomial], rule mult_le_mono2,
        rule order_trans[OF power_mono[OF p(2)] b(1)]) simp
  have rest: "2 * (2 * (Z + 5 * N + 4) + m + 1) + 1 \<le> 64 * ?u^9"
    using p(3) a b unfolding distrib_left by linarith
  have total: "u1 + 2 * (2 * (Z + 5 * N + 4) + m + u2 + 1) + 1 \<le>
       1000008^3 * ?u^9 + 2*(2^78 * ?u^9) + 64 * ?u^9"
    if "u1 \<le> 1000008^3 * ?u^9" "u2 \<le> 2^78 * ?u^9" for u1 u2 :: nat
    using rest that unfolding distrib_left by linarith
  show ?thesis unfolding solver_max_def solver_credit_def
    by (rule order_trans[OF total[OF cube scale]], unfold mult.assoc[symmetric] distrib_right[symmetric],
        rule mult_le_mono1, simp add: power_numeral_even power_numeral_odd)
qed

lemma solver_base_polynomial: "solver_base N m v Z \<le> 512*(N+m+v+Z+1)"
proof -
  have "band_levels v \<le> 256*Suc v" by (rule order_trans[OF band_levels_le], rule mult_le_mono2, simp add: bits_le)
  then show ?thesis unfolding solver_base_def max_def by (auto split: if_splits; linarith)
qed

end
