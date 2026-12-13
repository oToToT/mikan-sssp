section \<open>Paying for the middle shells with surviving seeds\<close>
theory Nested_Seed
  imports "Mikan_Batch_Gridreader.Capped_Reader_W"
begin

context separate_grids
begin

lemma outer_exponent: "5*b \<le> tn+1"
proof (cases "b = 1")
  case True
  then show ?thesis using nested_balance(1) by arith
next
  case False
  have two: "2 \<le> b" using bpos False by arith
  have growth: "Suc i \<le> (2::nat)^i" for i by (induction i) simp_all
  have "b \<le> (2::nat)^(b-1)" using growth[of "b-1"] bpos by simp
  then have le: "b^3 \<le> ((2::nat)^(b-1))^3" by (rule power_mono) simp
  have "64*b*(5*b)^2 = 1600*b^3" by (simp add: power2_eq_square power3_eq_cube mult_ac)
  also have "\<dots> \<le> 2^11*((2::nat)^(b-1))^3" by (intro mult_le_mono le) simp
  also have "\<dots> \<le> L"
    unfolding power_mult[symmetric] power_add[symmetric]
    by (rule power_increasing) (use two in arith)+
  also have "\<dots> < 64*b*tn^2" by (rule nested_balance)
  finally have "(5*b)^2 \<le> tn^2" by simp
  then have "5*b \<le> tn" by (rule power2_le_imp_le) simp_all
  then show ?thesis by arith
qed

text \<open>A target starts with more than a \<open>2^(-tn-1)\<close> share of the
  region. At least half of it must still be present. Each wide search
  starts with enough work to test all the indices of a middle interval,
  even in an unsuccessful round of budget doubling.\<close>

lemma seed_shells:
  fixes M Z S :: nat
  assumes enabled: "2^(2*tn) \<le> M" and present: "M < 2^(tn+1)*Z" and survive: "Z < 2*S"
  shows "Go \<le> 8*S"
proof -
  have "2^tn * 2^tn = (2::nat)^(2*tn)" by (simp only: power_add[symmetric] mult_2)
  also have "\<dots> \<le> M" by (rule enabled)
  also have "\<dots> < 2^(tn+1)*Z" by (rule present)
  also have "\<dots> \<le> 2^(tn+1)*(2*S)" by (intro mult_le_mono2 less_imp_le survive)
  also have "\<dots> = 2^tn*(4*S)" by (simp add: power_add mult_ac)
  finally have small: "2^tn < 4*S" by simp
  have "Go = (2::nat)^(5*b)" by (simp only: power_mult[symmetric] mult.commute)
  also have "\<dots> \<le> 2^(tn+1)" by (rule power_increasing[OF outer_exponent]) simp
  also have "\<dots> \<le> 8*S" using small by (simp add: power_add)
  finally show ?thesis .
qed

end

end
