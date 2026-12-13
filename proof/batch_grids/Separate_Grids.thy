section \<open>Two grids for a batched split\<close>
theory Separate_Grids
  imports "Mikan_Batch.Batch_Merges" Input_Size
begin

definition grid_exponent :: "nat \<Rightarrow> nat" where
  "grid_exponent b = 4*b-2"

locale separate_grids =
  fixes b :: nat
  assumes bpos: "1 \<le> b"
begin

abbreviation "x \<equiv> (2::nat)^b"
abbreviation "L \<equiv> x^8"
abbreviation "G0 \<equiv> x^2"
abbreviation "G1 \<equiv> x^4"
abbreviation "e \<equiv> grid_exponent b"
abbreviation "tau \<equiv> (2::nat)^e"
abbreviation "H0 \<equiv> 384*x^6"
abbreviation "H1 \<equiv> 384*x^4"
abbreviation "N0 \<equiv> max H0 (384*L div b)"
abbreviation "J1 \<equiv> capped_count L G1 (Suc e)"

lemma depth: "4*tau = x^4" "4 \<le> tau" "tau \<le> L"
proof -
  have e4: "2+e=4*b" and et: "2 \<le> e" using bpos unfolding grid_exponent_def by arith+
  have "(2::nat)^(2+e) = x^4" by (simp only: e4 power_mult[symmetric] mult.commute)
  then show "4*tau = x^4" by (simp add: power_add)
  show "4 \<le> tau" using power_increasing[OF et, of "2::nat"] by simp
  show "tau \<le> L" unfolding power_mult[symmetric]
    by (rule power_increasing) (simp_all add: grid_exponent_def)
qed

lemma balances: "tau * G0^2 \<le> L" "G1^2 = L" "G0*H0 = 384*L" "G1*H1 = 384*L"
proof -
  have "tau \<le> x^4" using depth(1) by arith
  then have "tau * G0^2 \<le> x^4 * G0^2" by (rule mult_le_mono1)
  then show "tau * G0^2 \<le> L" by (simp add: power_mult[symmetric] power_add[symmetric])
  show "G1^2 = L" by (simp add: power_mult[symmetric])
  show "G0*H0 = 384*L" "G1*H1 = 384*L" by (simp_all add: mult.left_commute power_add[symmetric])
qed

lemma local_balance: "N0 = 384*L div b" "b*N0 \<le> 384*L"
proof -
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have "b \<le> G0" using grow[of "b*2"] by (simp add: power_mult[symmetric])
  then have "H0*b \<le> H0*G0" by (rule mult_le_mono2)
  then have "H0*b \<le> 384*L" using balances(3) by (simp add: mult.commute)
  then have "H0 \<le> 384*L div b" using bpos by (simp add: less_eq_div_iff_mult_less_eq)
  then show n: "N0 = 384*L div b" by simp
  show "b*N0 \<le> 384*L" by (simp only: n; simp)
qed

lemma local_count: "N0 \<le> 384*L"
  unfolding local_balance(1) by simp

text \<open>Raising the deficit threshold by four bits lets the existing
  high-deficit lemma apply even with the narrower local peel.\<close>

lemma local_uncapped:
  "2^b * (12*L) \<le> (2::nat)^(7*b+4) * G0"
  "band_blocks L G0 b (7*b+4) \<le> N0"
proof -
  have grow: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have bx: "b \<le> x" using grow[of b] by arith
  have be: "b \<le> L" using grow[of "b*8"] by (simp add: power_mult[symmetric])
  have ex: "(2::nat)^(7*b+4) = 16*x^7" by (simp add: power_add power_mult[symmetric] mult.commute)
  show "2^b * (12*L) \<le> (2::nat)^(7*b+4) * G0"
    by (simp only: ex mult.left_commute[of x 12] mult.assoc power_add[symmetric] power_Suc[symmetric]; simp)
  have "b*(7*b+4) \<le> b*(11*b)" by (intro mult_le_mono2) (use bpos in arith)
  also have "\<dots> \<le> x*(11*x)" by (intro mult_le_mono bx order_refl)
  finally have tail: "b*(7*b+4) \<le> 11*G0" by (simp add: power2_eq_square mult_ac)
  let ?u = "12*L div G0"
  have "b*(7*b+4)*?u \<le> 11*G0*?u" by (rule mult_le_mono1[OF tail])
  also have "\<dots> \<le> 11*(12*L)" by (simp only: mult.assoc; rule mult_le_mono2; simp)
  finally have t: "b*(7*b+4)*?u \<le> 132*L" by simp
  have "b*2^(7*b+4) \<le> x*2^(7*b+4)" by (rule mult_le_mono1[OF bx])
  also have "\<dots> = 16*L" by (simp add: ex mult.left_commute power_Suc[symmetric])
  finally have u: "b*2^(7*b+4) \<le> 16*L" .
  have "b*(L div b) \<le> L" by simp
  then have "b*band_blocks L G0 b (7*b+4) \<le> 384*L"
    unfolding band_blocks_def using be t u by (simp only: distrib_left mult_Suc_right mult.assoc[symmetric]; linarith)
  then show "band_blocks L G0 b (7*b+4) \<le> N0" unfolding local_balance(1)
    using bpos by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
qed

lemma wide_count: "J1 + H1 \<le> 434*b*G1"
proof -
  have q: "12*L div G1 = 12*G1"
  proof -
    have eq: "12*L = (12*G1)*G1" by (simp add: mult.assoc power_add[symmetric])
    show ?thesis by (subst eq) simp
  qed
  have "Suc e \<le> 4*b" using bpos by (simp add: grid_exponent_def)
  then have "Suc e*(12*G1) \<le> 4*b*(12*G1)" by (rule mult_le_mono1)
  moreover have "1*G1 \<le> b*G1" by (rule mult_le_mono1[OF bpos])
  ultimately show ?thesis using depth(1) unfolding capped_count_def q
    by (simp only: power_Suc mult.assoc mult.left_commute[of b 12]; linarith)
qed

end
subsection \<open>Charging the two grids independently\<close>

text \<open>The growth and excess bounds from a local division suffice
  for either grid. Only the residual term needs the factor t in the
  payment for the main merge. On the wide grid we can set t to one.\<close>

lemma grid_merge_payment:
  fixes L G N R Y Z C t :: real
  assumes p: "0 < L" "1 \<le> G" "0 \<le> N" "0 \<le> C" "0 < t"
    and main: "t*R \<le> 12*C"
    and copies: "Y \<le> G*C/(4*L)" "Z \<le> C/(9*L)"
    and grid: "t*G^2 \<le> L"
  shows "t * merge_units G N R Y Z \<le> 25*N*C"
proof -
  have g: "0 \<le> G" using p by linarith
  have "G*1 \<le> G*G" by (rule mult_left_mono[OF p(2) g])
  then have small: "G \<le> G^2" by (simp add: power2_eq_square)
  have "t * G \<le> L" by (rule order_trans[OF mult_left_mono[OF small less_imp_le[OF p(5)]] grid])
  then have "t*(13*G+18*G^2) \<le> 36*L" using grid p(1)
    by (simp only: distrib_left mult.left_commute[of t 13] mult.left_commute[of t 18]; linarith)
  then have "t*(13*G+18*G^2)*C \<le> 36*L*C" by (rule mult_right_mono[OF _ p(4)])
  then have aux: "t*(G*C/(4*L)+G*(2*(G*C/(4*L))+C/(9*L))) \<le> C"
    using p(1) by (simp add: field_simps power2_eq_square; linarith)
  have "t*(Y + G*(2*Y+Z)) \<le> t*(G*C/(4*L)+G*(2*(G*C/(4*L))+C/(9*L)))"
    by (intro mult_left_mono add_mono copies) (use p in linarith)+
  then have "t*(2*R+Y+G*(2*Y+Z)) \<le> 25*C"
    using main aux by (simp only: distrib_left mult.left_commute[of t 2]; linarith)
  from mult_left_mono[OF this p(3)] show ?thesis
    by (simp only: merge_units_def algebra_simps)
qed

context separate_grids
begin

lemma local_payment:
  fixes R Y Z C :: real
  assumes p: "0 \<le> C" and tol: "real tau*R \<le> 12*C"
    and copies: "Y \<le> real G0*C/(4*real L)" "Z \<le> C/(9*real L)"
  shows "merge_units (real G0) (real N0) R Y Z \<le> 38400*real G1*C"
proof -
  have grid: "real tau * real G0^2 \<le> real L" using of_nat_mono[OF balances(1), where 'a=real] by simp
  have "real tau * merge_units (real G0) (real N0) R Y Z \<le> 25*real N0*C"
    by (rule grid_merge_payment[OF _ _ _ p _ tol copies grid]) simp_all
  also have "\<dots> \<le> 25*(384*real L)*C"
    by (intro mult_right_mono mult_left_mono p) (use of_nat_mono[OF local_count, where 'a=real] in simp_all)
  also have "\<dots> = real tau*(38400*real G1*C)"
  proof -
    have eq: "4*real tau = real G1" using of_nat_eq_iff[where 'a=real, THEN iffD2, OF depth(1)] by simp
    have sq: "real L = real G1 * real G1" by (simp add: power_add[symmetric])
    show ?thesis by (simp only: sq eq[symmetric]; algebra)
  qed
  finally show ?thesis by simp
qed

lemma wide_payment:
  fixes M P Z C :: real
  assumes p: "0 \<le> C" and size: "M \<le> 8*C"
    and copies: "P \<le> real G1*C/(6*real L)" "Z \<le> C/(12*real L)"
  shows "merge_units (real G1) (real (J1+H1)) M P Z \<le> 10850*real b*real G1*C"
proof -
  have y: "P \<le> real G1*C/(4*real L)" and z: "Z \<le> C/(9*real L)"
    by (rule order_trans[OF copies(1) divide_left_mono], use p in simp_all,
        rule order_trans[OF copies(2) divide_left_mono], use p in simp_all)
  have grid: "1*real G1^2 \<le> real L" by (simp add: power_mult[symmetric])
  have "1 * merge_units (real G1) (real (J1+H1)) M P Z \<le> 25*real (J1+H1)*C"
    by (rule grid_merge_payment[OF _ _ _ p _ _ y z grid]; use size p in simp; linarith)
  also have "\<dots> \<le> 25*(434*real b*real G1)*C"
    by (intro mult_right_mono mult_left_mono p) (use of_nat_mono[OF wide_count, where 'a=real] in simp_all)
  finally show ?thesis by (simp add: mult.assoc[symmetric])
qed

text \<open>D is the sum over divisions of the two search budgets
  (including the terminal heavy searches). The factor 128 allows
  a constant number of reruns of both directions before a cut.\<close>
lemma division_payment:
  fixes D M C :: real
  assumes p: "0 \<le> M" and size: "M \<le> 8*C"
    and spent: "D \<le> 4 * 128 * (8*real tau) * (143/128) * M"
  shows "2*real b*(D+32*M) \<le> 18432 * real b * real G1 * C"
proof -
  have t: "1 \<le> real tau" by simp
  have "1*M \<le> real tau * M" by (rule mult_right_mono[OF t p])
  then have "D + 32*M \<le> 4608 * real tau * M" using spent
    by (simp only: mult.assoc; linarith)
  then have "2*real b*(D+32*M) \<le> 2*real b*(4608*real tau*M)"
    by (rule mult_left_mono) simp
  also have "\<dots> \<le> 2*real b*(4608*real tau*(8*C))"
    by (intro mult_left_mono size) simp_all
  also have "\<dots> = 18432 * real b * real G1 * C"
  proof -
    have eq: "4*real tau = real G1" using of_nat_eq_iff[where 'a=real, THEN iffD2, OF depth(1)] by simp
    show ?thesis by (simp only: eq[symmetric]; algebra)
  qed
  finally show ?thesis .
qed

theorem grid_call_price:
  fixes M R Y Z P Q D C :: real
  assumes nn: "0 \<le> M" and size: "M \<le> 8*C"
    and tol: "real tau * R \<le> 4*C + M"
    and local_copies: "Y \<le> real G0*C/(4*real L)" "Z \<le> C/(9*real L)"
    and wide_copies: "P \<le> real G1*C/(6*real L)" "Q \<le> C/(12*real L)"
    and spent: "D \<le> 4 * 128 * (8*real tau) * (143/128) * M"
  shows "513 * (merge_units (real G0) (real N0) R Y Z +
          merge_units (real G1) (real (J1+H1)) M P Q) + 2*real b*(D+32*M)
      \<le> 25283682 * real b * real G1 * C"
proof -
  have c: "0 \<le> C" and r: "real tau * R \<le> 12*C" using nn size tol by linarith+
  have "38400*real G1*C \<le> 38400*real b*real G1*C"
    by (intro mult_right_mono c) (use bpos in simp_all)
  from this local_payment[OF c r local_copies] wide_payment[OF c size wide_copies]
    division_payment[OF nn size spent] show ?thesis
    by (simp only: distrib_left mult.assoc; linarith)
qed

end
subsection \<open>A budget for a correction with two grids\<close>

context separate_grids
begin

text \<open>Here work is any assignment of charges to a correction
  tree with maximal band subtrees contracted to leaves. The bound is
  conditional on the local search and copy estimates. It does not
  count the instructions of an implementation.\<close>

theorem grid_scale_price:
  fixes mass diam work R Y Z P Q D :: "'v call \<Rightarrow> real" and F :: real
  assumes F: "0 \<le> F"
    and sizes: "\<And>s. s \<in> subtrees tree \<Longrightarrow> 1 \<le> mass s \<and> log 2 (mass s) \<le> real L \<and>
      1 \<le> diam s \<and> log 2 (diam s) \<le> 3 * real L"
    and smaller: "\<And>s i. s \<in> subtrees tree \<Longrightarrow> i \<in> set (children s) \<Longrightarrow>
      mass i \<le> mass s \<and> diam i \<le> diam s"
    and cover: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      mass s \<le> sum_list (map mass (children s))"
    and conserve: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      (\<Sum>i\<leftarrow>children s. Phi (real L) (mass i) (diam i)) \<le> Phi (real L) (mass s) (diam s)"
    and leaf: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow>
      work s \<le> F * real G1 * real L * mass s"
    and costs: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      let C = (\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i)) in
        mass s \<le> 8*C \<and> real tau * R s \<le> 4*C + mass s \<and>
        Y s \<le> real G0*C/(4*real L) \<and> Z s \<le> C/(9*real L) \<and>
        P s \<le> real G1*C/(6*real L) \<and> Q s \<le> C/(12*real L) \<and>
        D s \<le> 4*128*(8*real tau)*(143/128)* mass s \<and>
        work s \<le> 513 * (merge_units (real G0) (real N0) (R s) (Y s) (Z s) +
          merge_units (real G1) (real (J1+H1)) (mass s) (P s) (Q s)) + 2*real b*(D s+32* mass s)"
  shows "tsum work tree \<le> 3 * (25283682 * real b + F) * mass tree * real x^12"
proof -
  let ?A = "25283682 * real b * real G1"
  let ?B = "F * real G1"
  have L: "1 \<le> real L" "0 < real L" "1 * real L \<le> real L" by simp_all
  have nn: "0 \<le> ?A" "0 \<le> ?B" using F by simp_all
  have "tsum work tree \<le> 3 * (?A+?B) * mass tree * real L^2/(1 * real L)"
  proof (rule deep_scale_budget[OF L(1) zero_less_one L(2,3) nn sizes smaller cover conserve leaf])
    fix s assume at: "s \<in> subtrees tree" "children s \<noteq> []"
    let ?C = "(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
    have eq: "?A * real L/(1 * real L) = ?A" by simp
    have p: "0 \<le> mass s" using sizes[OF at(1)] by linarith
    note facts = costs[OF at, unfolded Let_def]
    have price: "work s \<le> 513 * (merge_units (real G0) (real N0) (R s) (Y s) (Z s) +
          merge_units (real G1) (real (J1+H1)) (mass s) (P s) (Q s)) + 2*real b*(D s+32* mass s)"
      using facts by blast
    show "work s \<le> ?A * real L/(1 * real L) * ?C"
      unfolding eq by (rule order_trans[OF price grid_call_price[OF p]]) (use facts in blast)+
  qed
  also have "\<dots> = 3 * (?A+?B) * mass tree * real L" by (simp add: field_simps power2_eq_square)
  also have "\<dots> = 3 * (25283682 * real b + F) * mass tree * real x^12"
  proof -
    have eq: "real x^12 = real G1 * real L" by (simp add: power_add[symmetric])
    show ?thesis unfolding eq by algebra
  qed
  finally show ?thesis .
qed

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms separate_grids.grid_call_price
      separate_grids.grid_scale_price}) then ()
  else error "Unexpected oracle in the two-grid price"
\<close>
end
