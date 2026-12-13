section \<open>Paying for three merges and the residual division\<close>
theory Nested_Price
  imports Nested_Grid
begin

lemma charge_band_ratio:
  fixes g G L D C :: real
  assumes p: "0 < L" "0 \<le> C" "1 \<le> D" and w: "g*G \<le> L"
  shows "g * (G*C/(D*L)) \<le> C"
proof -
  have "g*G \<le> D*L" by (rule order_trans[OF w]) (use p in simp)
  then have "g*G*C \<le> D*L*C" by (rule mult_right_mono[OF _ p(2)])
  then show ?thesis using p by (simp add: field_simps)
qed

lemma priced_layer:
  fixes a b C :: real and r n :: nat
  assumes n: "0 < n" "0 < r" and nn: "0 \<le> a" "0 \<le> b"
    and bound: "real r*(2*a+b) \<le> C"
  shows "real (Suc (512*(r*n)))*(2*a+b) \<le> 513*real n*C"
proof -
  have one: "1 \<le> r*n" using n by simp
  have "real (Suc (512*(r*n))) \<le> real (513*(r*n))" using one by (simp only: of_nat_le_iff; arith)
  then have le: "real (Suc (512*(r*n))) \<le> 513*real n*real r" by (simp add: mult_ac)
  show ?thesis by (rule order_trans[OF mult_right_mono[OF le] _])
    (use nn in linarith, simp only: mult.assoc, rule mult_left_mono, rule mult_left_mono[OF bound], simp_all)
qed

context separate_grids
begin

lemma nested_wide_price:
  fixes cost A C M :: real and n :: nat
  assumes n: "0 < n" and nn: "0 \<le> M" "0 \<le> A" "A \<le> C" "M \<le> 8*C"
    and bill: "cost \<le>
      real (Suc (128*(4*Go*n)))*(2*(real Gi*A/(6*real L))+A/(12*real L)) +
      real (Suc (512*(G0*n)))*(2*(real Go*A/(6*real L))+real Gi*A/(6*real L)) +
      real (Suc (512*n))*(2*M+real Go*A/(6*real L))"
  shows "cost \<le> 513*25*real n*C"
proof -
  let ?Y = "real Gi*A/(6*real L)"
  let ?P = "real Go*A/(6*real L)"
  let ?Z = "A/(12*real L)"
  have a: "0 < real L" by simp
  have g: "real Go*real Gi \<le> real L" "real Go*1 \<le> real L"
    "real G0*real Go \<le> real L" "real G0*real Gi \<le> real L" "1*real Go \<le> real L"
  proof -
    have big: "Go \<le> L" by (rule power_increasing) simp_all
    have small: "G0*Gi \<le> L" by (simp only: power_add[symmetric]; rule power_increasing; simp)
    show "real Go*real Gi \<le> real L" by (simp only: of_nat_mult[symmetric] power_add[symmetric]) simp
    show "real Go*1 \<le> real L" "1*real Go \<le> real L" by (simp_all only: mult_1_right mult_1_left of_nat_le_iff big)
    show "real G0*real Go \<le> real L" "real G0*real Gi \<le> real L"
      by (simp_all only: of_nat_mult[symmetric] of_nat_le_iff small nested_widths(5))
  qed
  have ch: "real Go*?Y \<le> A" "real Go*?Z \<le> A" "real G0*?P \<le> A" "real G0*?Y \<le> A" "?P \<le> A"
    using charge_band_ratio[OF a nn(2) _ g(1), of 6] charge_band_ratio[OF a nn(2) _ g(2), of 12]
      charge_band_ratio[OF a nn(2) _ g(3), of 6] charge_band_ratio[OF a nn(2) _ g(4), of 6]
      charge_band_ratio[OF a nn(2) _ g(5), of 6] by simp_all
  have prices: "real Go*(2*?Y+?Z) \<le> 3*C" "real G0*(2*?P+?Y) \<le> 3*C" "2*M+?P \<le> 17*C"
    using nn ch by (simp only: distrib_left mult.left_commute[of _ 2]; linarith)+
  have i: "real (Suc (128*(4*Go*n)))*(2*?Y+?Z) \<le> 513*real n*(3*C)"
    using priced_layer[OF n _ _ _ prices(1)] nn(2) by (simp add: mult.assoc)
  have m: "real (Suc (512*(G0*n)))*(2*?P+?Y) \<le> 513*real n*(3*C)"
    by (rule priced_layer[OF n _ _ _ prices(2)]) (use nn in simp_all)
  have o: "real (Suc (512*n))*(2*M+?P) \<le> 513*real n*(17*C)"
    using priced_layer[where r=1 and a=M and b="?P" and C="17*C", OF n] prices(3) nn by simp
  have pos: "0 \<le> real n*C" by (rule mult_nonneg_nonneg) (use nn in linarith)+
  show ?thesis using i m o bill pos by (simp only: mult.assoc mult.left_commute[of _ 3]
        mult.left_commute[of _ 17]; linarith)
qed

lemma nested_local_price:
  fixes R Y Z C :: real
  assumes p: "0 \<le> C" and tol: "real tn * R \<le> 12*C"
    and copies: "Y \<le> real G0*C/(4*real L)" "Z \<le> C/(9*real L)"
  shows "merge_units (real G0) (real N0) R Y Z \<le> 76800*real G1*C"
proof -
  have fit: "tn \<le> G1" using nested_depth(1) by arith
  have "tn*G0^2 \<le> G1*G0^2" by (rule mult_le_mono1[OF fit])
  also have "\<dots> = L" by (simp add: power_mult[symmetric] power_add[symmetric])
  finally have grid: "real tn * real G0^2 \<le> real L"
    by (simp only: of_nat_power[symmetric] of_nat_mult[symmetric] of_nat_le_iff)
  have "real tn * merge_units (real G0) (real N0) R Y Z \<le> 25*real N0*C"
    by (rule grid_merge_payment[OF _ _ _ p _ tol copies grid]) simp_all
  also have "\<dots> \<le> 25*(384*real L)*C"
    by (intro mult_right_mono mult_left_mono p) (use of_nat_mono[OF local_count, where 'a=real] in simp_all)
  also have "\<dots> = 9600*(real G1)*real G1*C"
    by (simp only: mult.assoc; simp add: power_add[symmetric])
  also have "\<dots> \<le> 9600*(8*real tn)*real G1*C"
  proof -
    have g: "G1 \<le> 8*tn" using nested_balance(2) by arith
    show ?thesis by (intro mult_right_mono mult_left_mono p) (use of_nat_mono[OF g, where 'a=real] in simp_all)
  qed
  also have "\<dots> = real tn*(76800*real G1*C)" by algebra
  finally show ?thesis by simp
qed

lemma nested_heavy_price:
  fixes M P Z C :: real
  assumes p: "0 \<le> C" and size: "M \<le> 8*C"
    and copies: "P \<le> real G1*C/(6*real L)" "Z \<le> C/(12*real L)"
  shows "merge_units (real G1) (real H1) M P Z \<le> 9600*real G1*C"
proof -
  have y: "P \<le> real G1*C/(4*real L)" and z: "Z \<le> C/(9*real L)"
    by (rule order_trans[OF copies(1) divide_left_mono], use p in simp_all,
        rule order_trans[OF copies(2) divide_left_mono], use p in simp_all)
  have grid: "1*real G1^2 \<le> real L" by (simp add: power_mult[symmetric])
  have "1 * merge_units (real G1) (real H1) M P Z \<le> 25*real H1*C"
    by (rule grid_merge_payment[OF _ _ _ p _ _ y z grid]; use size p in simp; linarith)
  then show ?thesis by (simp add: mult.assoc)
qed

lemma nested_division_price:
  fixes D M C :: real
  assumes p: "0 \<le> M" and size: "M \<le> 8*C"
    and spent: "D \<le> 4 * 128 * (8*real tn) * (143/128) * M"
  shows "2*(D+32*M+real tn*M) \<le> 18436*real G1*C"
proof -
  have t: "1 \<le> real tn" by simp
  have "1*M \<le> real tn * M" by (rule mult_right_mono[OF t p])
  then have base: "D + 32*M \<le> 4608 * real tn * M" using spent
    by (simp only: mult.assoc; linarith)
  have "2*(D+32*M+real tn*M) \<le> 2*(4608*real tn*M + real tn*M)"
    by (intro mult_left_mono add_right_mono base) simp
  also have "\<dots> = 2*(4609*real tn*M)" by algebra
  also have "\<dots> \<le> 2*(4609*real tn*(8*C))"
    by (intro mult_left_mono size) simp_all
  also have "\<dots> = 18436*real G1*C"
    by (simp only: nested_balance(2)[symmetric] of_nat_mult of_nat_numeral; algebra)
  finally show ?thesis .
qed

theorem nested_call_price:
  fixes M R Y Z P Q D C :: real
  assumes nn: "0 \<le> M" and size: "M \<le> 8*C" and tol: "real tn * R \<le> 4*C + M"
    and local_copies: "Y \<le> real G0*C/(4*real L)" "Z \<le> C/(9*real L)"
    and wide_copies: "P \<le> real G1*C/(6*real L)" "Q \<le> C/(12*real L)"
    and spent: "D \<le> 4 * 128 * (8*real tn) * (143/128) * M"
  shows "513 * (merge_units (real G0) (real N0) R Y Z +
          merge_units (real G1) (real H1) M P Q) + 513*25*real J2*C + 2*(D+32*M+real tn*M)
      \<le> 48000000 * real G1 * C"
proof -
  have c: "0 \<le> C" and r: "real tn * R \<le> 12*C" using nn size tol by linarith+
  have ge: "0 \<le> real G1*C" using c by simp
  have h: "real J2*C \<le> 97*real G1*C"
    by (rule mult_right_mono[OF _ c]) (use of_nat_mono[OF nested_count, where 'a=real] in simp)
  from ge h nested_local_price[OF c r local_copies] nested_heavy_price[OF c size wide_copies]
    nested_division_price[OF nn size spent] show ?thesis
    by (simp only: distrib_left mult.assoc; linarith)
qed

end
end
