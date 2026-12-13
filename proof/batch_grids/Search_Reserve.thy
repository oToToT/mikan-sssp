section \<open>Paying for all searches in a division, including discarded divisions\<close>
theory Search_Reserve
  imports Capped_Charge Nested_Grid
begin

lemma reserve_drop:
  fixes M G L C D W :: real
  assumes L: "0 < L" and G: "0 \<le> G" and D: "0 \<le> D"
    and bill: "W \<le> 20*M + 12*(G*C/(6*L))"
    and credit: "C \<le> (143/128)*D"
  shows "W \<le> 20*M + (3*G/L)*D"
proof -
  have "2*C \<le> 3*D" using credit D by linarith
  then have "G*(2*C) \<le> G*(3*D)" by (rule mult_left_mono[OF _ G])
  then have "12*(G*C/(6*L)) \<le> (3*G/L)*D" using L by (simp add: field_simps; linarith)
  then show ?thesis using bill by linarith
qed

context band_csr
begin

text \<open>The extra reserve is a multiple of the reconstruction price.
  Its decrease pays for the part of a search beyond the core.
  No child of the caller has to survive for this argument.\<close>

abbreviation "search_reserve P e \<equiv> (3 * real Gr.G0 / real L) *
    reconstruction_price (real L) (real (G.vol P)) (real e)"
abbreviation "search_time P \<equiv> cap_allowance P (sorted_list_of_set P) P"

lemma reserve_nn:
  assumes e: "1\<le>e"
  shows "0 \<le> search_reserve P e"
proof -
  have "real (G.vol P) \<le> Phi (real L) (real (G.vol P)) (real e)"
    by (rule Phi_ge[OF _ G.nat_real_cases]) (use G.L_pos e in simp_all)
  then show ?thesis unfolding reconstruction_price_def by (intro mult_nonneg_nonneg) simp_all
qed

lemma reserve_bound:
  assumes P: "P \<subseteq> V" and e: "1\<le>e" "e\<le>d"
  shows "Phi (real L) (real (G.vol P)) (real e) \<le> (143/128)*real (G.vol P)"
    "search_reserve P e \<le> 5 * real Gr.G0 * real (G.vol P)"
proof -
  have lp: "0 < real L" using G.L_pos by simp
  show cap: "Phi (real L) (real (G.vol P)) (real e) \<le> (143/128)*real (G.vol P)"
  proof (cases "P={}")
    case True then show ?thesis by (simp add: G.vol_def Phi_def)
  next
    case False
    have m: "1 \<le> real (G.vol P)" using G.vol_pos[OF P False] by simp
    have le: "density L (G.vol P) e \<le> 143/128"
      by (rule density_bounds(2)[OF lp m G.log_vol_le[OF P False] _ G.log_d_le[OF e(1) order_trans[OF e(2) diam(2)]]])
         (use e in simp)
    show ?thesis using mult_right_mono[OF le, of "real (G.vol P)"]
      by (simp only: density_def Phi_def mult_ac; simp)
  qed
  have "search_reserve P e = real Gr.G0 *
    (36*(Phi (real L) (real (G.vol P)) (real e) - real (G.vol P)))"
    using lp unfolding reconstruction_price_def by (simp add: field_simps)
  also have "\<dots> \<le> real Gr.G0 * (5 * real (G.vol P))"
    by (rule mult_left_mono) (use cap in \<open>simp only: right_diff_distrib; linarith\<close>, simp)
  finally show "search_reserve P e \<le> 5 * real Gr.G0 * real (G.vol P)" by (simp only: mult_ac)
qed

lemma reserve_step:
  assumes P: "P \<subseteq> V" "P\<noteq>{}" and inv: "call_inv E c P d" and scale: "32*D \<le> d"
  defines "ks \<equiv> deep_children P (cap_plan P)"
  shows "real (search_time P) + (\<Sum>(K,e)\<leftarrow>ks. search_reserve K e) \<le>
    20 * real (G.vol P) + search_reserve P d"
proof -
  let ?F = "\<lambda>(K,e). reconstruction_price (real L) (real (G.vol K)) (real e)"
  let ?D = "?F (P,d) - sum_list (map ?F ks)"
  let ?r = "3 * real Gr.G0 / real L"
  have kids: "B.kids_ok P ks" using cap_plan_post[OF P(1) inv scale] by (simp only: ks_def; blast)
  note credit = plan_split_price[OF P kids]
  have a: "real (G.vol P) \<le> (\<Sum>x\<leftarrow>ks. real (G.vol (fst x)))"
    using kids by (simp add: case_prod_unfold flip: real_sum_list)
  have nn: "0 \<le> 12*real L*((\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P))"
    by (intro mult_nonneg_nonneg diff_ge_0_iff_ge[THEN iffD2] a) simp_all
  have drop: "0 \<le> ?D" by (rule order_trans[OF nn credit(2)])
  have pay: "real (search_time P) \<le> 20*real (G.vol P) + ?r*?D"
    by (rule reserve_drop[OF _ _ drop cap_search_charge[OF P(1) inv scale, folded ks_def] credit(1)])
       (use G.L_pos in simp_all)
  show ?thesis using pay by (simp only: case_prod_unfold sum_list_const_mult right_diff_distrib fst_conv snd_conv; linarith)
qed

end
context grid_csr
begin

abbreviation "searching X t k P q \<equiv>
   expanded_work (\<lambda>A. search_time A) (divide_to_cutoff X G.vol t cap_children k P q)"

theorem reserve_division:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "real (searching X t k P None) \<le>
     20*real k*Phi L (G.vol P) d + search_reserve P d"
  using P inv
proof (induction k arbitrary: P)
  case 0
  then show ?case using reserve_nn[of d P] diam by simp
next
  case (Suc k)
  note P = Suc.prems(1)
  have one: "1\<le>d" using diam by arith
  have v: "real (G.vol P) \<le> Phi L (G.vol P) d"
    by (rule Phi_ge[OF _ G.nat_real_cases]) (use one G.L_pos in simp_all)
  show ?case
  proof (cases "2^t * G.vol P \<le> G.vol X")
    case True
    have p: "0 \<le> Phi L (G.vol P) d" using v by linarith
    show ?thesis unfolding divide_to_cutoff.simps if_P[OF disjI2[OF True]] expanded_work.simps
      by (simp only: of_nat_0; intro add_nonneg_nonneg mult_nonneg_nonneg p reserve_nn[OF one]; simp)
  next
    case False
    have ne: "P\<noteq>{}" using False by (auto simp: G.vol_def)
    let ?ks = "cap_kids P"
    let ?work = "\<lambda>(K,e). real (searching X t k K (if e < d then cap_center P else None))"
    let ?phi = "\<lambda>(K,e). Phi L (G.vol K) (real e)"
    let ?fee = "\<lambda>(K,e). search_reserve K e"
    let ?b = "20*real k"
    note kids = cap_kids_ok[OF Suc.prems]
    have each: "?work x \<le> ?b * ?phi x + ?fee x" if hit: "x\<in>set ?ks" for x
    proof -
      obtain K e where x: "x=(K,e)" by (cases x)
      have ok: "K \<subseteq> V" "call_inv E c K e" "1 \<le> e" "e \<le> d" using kids hit[unfolded x] P by force+
      show ?thesis
      proof (cases "e < d")
        case True
        obtain s where q: "cap_center P = Some s" using cap_children_small[OF Suc.prems grid_scale hit[unfolded x] True] by blast
        have stop: "searching X t k K (Some s) = 0" by (cases k) simp_all
        have p: "0 \<le> Phi L (G.vol K) e"
          by (rule order_trans[OF _ Phi_ge[OF _ G.nat_real_cases]]) (use ok(3) G.L_pos in simp_all)
        show ?thesis by (simp only: x prod.case True if_True q stop of_nat_0;
          intro add_nonneg_nonneg mult_nonneg_nonneg p reserve_nn[OF ok(3)]; simp)
      next
        case False
        then have e: "e=d" using ok(4) by simp
        show ?thesis using Suc.IH[OF ok(1,2)[unfolded e]] by (simp only: x prod.case e less_irrefl if_False)
      qed
    qed
    have sum: "sum_list (map ?work ?ks) \<le> ?b * Phi L (G.vol P) d + sum_list (map ?fee ?ks)"
    proof -
      have "sum_list (map ?work ?ks) \<le> (\<Sum>x\<leftarrow>?ks. ?b * ?phi x + ?fee x)" by (rule sum_list_mono[OF each])
      also have "\<dots> = ?b * cap_phi ?ks + sum_list (map ?fee ?ks)" by (simp only: sum_list_addf sum_list_const_mult)
      also have "\<dots> \<le> ?b * Phi L (G.vol P) d + sum_list (map ?fee ?ks)"
        by (intro add_right_mono mult_left_mono kids[THEN conjunct2, THEN conjunct2]; simp)
      finally show ?thesis .
    qed
    have eq: "real (searching X t (Suc k) P None) = real (search_time P) + sum_list (map ?work ?ks)"
      by (simp add: cap_children_def comp_def case_prod_unfold real_sum_list False)
    show ?thesis using eq sum reserve_step[OF P ne Suc.prems(2) grid_scale] v
      by (simp only: of_nat_Suc distrib_left distrib_right mult_1_right; linarith)
  qed
qed

theorem reserve_upper:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "real (searching X t (8*t) P None) \<le>
    real 60 * real (8 * max t Gr.tn) * (143/128) * real (G.vol P)"
proof -
  let ?u = "max t Gr.tn"
  have one: "1\<le>d" using diam by arith
  note phi = reserve_bound[OF P one order_refl]
  have a: "20*real (8*t)*Phi L (G.vol P) d \<le> 20*real (8*?u)*((143/128)*real (G.vol P))"
    by (intro mult_mono phi(1)) (use G.L_pos one Phi_ge[OF _ G.nat_real_cases, of "real L" "real d" "G.vol P"] in simp_all)
  have g: "Gr.G0 \<le> ?u" using Gr.local_depth by simp
  have b: "search_reserve P d \<le> 5 * real ?u * real (G.vol P)"
    by (rule order_trans[OF phi(2)]) (intro mult_right_mono mult_left_mono; simp only: of_nat_le_iff g; simp)
  have c: "0 \<le> real ?u * real (G.vol P)" by simp
  show ?thesis using reserve_division[where X=X and t=t and k="8*t", OF P inv] a b c
    by (simp only: of_nat_mult of_nat_numeral mult.assoc mult.left_commute[of _ "143/128"]; linarith)
qed

end

end
