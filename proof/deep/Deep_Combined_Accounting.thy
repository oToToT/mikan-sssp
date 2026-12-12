section \<open>The recursive requests after a successful division\<close>
theory Deep_Combined_Accounting
  imports Deep_Constructed Deep_Wide_Accounting Deep_Residual_Accounting Deep_Heavy_Accounting Deep_Stored_Scans
begin

lemma merge_work_from_round_limits:
  fixes work inner outer N G P X M :: real
  assumes raw: "work \<le> inner*(2*P+X) + outer*(2*M+P)"
    and caps: "inner \<le> 513*N*G" "outer \<le> 513*N"
    and nonneg: "0 \<le> P" "0 \<le> X" "0 \<le> M"
  shows "work \<le> 513*(N*(2*M+P)+N*G*(2*P+X))"
proof -
  have "work \<le> (513*N*G)*(2*P+X) + (513*N)*(2*M+P)"
    by (rule order_trans[OF raw], intro add_mono mult_right_mono caps) (use nonneg in simp_all)
  also have "\<dots> = 513*(N*(2*M+P)+N*G*(2*P+X))" by algebra
  finally show ?thesis .
qed

lemma stored_scan_capacity:
  fixes M N G L :: nat
  assumes N: "N \<le> 3*L" and G: "G \<le> L" and L: "1 \<le> L"
  shows "70*M + 8*N + 58*G + 7 \<le> 89*(M+L)"
proof -
  have m: "70*M \<le> 89*M" by (rule mult_le_mono1) simp
  have n: "8*N \<le> 24*L" using mult_le_mono2[OF N, of 8] by (simp add: mult.assoc)
  have g: "58*G \<le> 58*L" by (rule mult_le_mono2[OF G])
  have l: "7 \<le> 7*L" using mult_le_mono2[OF L, of 7] by simp
  have "70*M + 8*N + 58*G + 7 \<le> 89*M + 24*L + 58*L + 7*L"
    by (intro add_mono m n g l)
  also have "\<dots> = 89*(M+L)" by (simp add: algebra_simps)
  finally show ?thesis .
qed

context band_divider
begin

lemma heavy_ending_rate:
  fixes e :: nat
  assumes deep: "6 \<le> b" "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b::nat)^2"
  shows "b*(2^e)*(bG+bH) \<le> 385*L"
proof -
  let ?x = "(2::nat)^b" and ?t = "(2::nat)^e"
  interpret K: deep_parameters b e ?x L bG ?t
    by (rule deep_parameters.intro[OF deep(1,2) refl L_band bG_def refl deep(3)])
  have t: "1 \<le> ?t" using K.tau_large by simp
  have "b*?t \<le> b*(?t*?t)" using mult_le_mono1[OF t, of "b*?t"] by (simp add: mult_ac)
  also have "\<dots> \<le> 2^?t*?t^2*b"
    using mult_le_mono1[of 1 "2^?t" "?t^2*b"] by (simp add: power2_eq_square mult_ac)
  also have "\<dots> \<le> ?x^2" by (rule deep(3))
  also have "\<dots> \<le> bG" unfolding bG_def by simp
  finally have bg: "b*?t \<le> bG" .
  have "bG^2 \<le> ?t*bG^2" using mult_le_mono1[OF t, of "bG^2"] by simp
  also have "\<dots> \<le> L" by (rule K.deep_grid_budget(1))
  finally have G2: "bG^2 \<le> L" .
  have gh: "bG*bH = 384*L"
    using K.deep_heavy_grid(1)[folded bH_def] by (simp add: bG_def L_band mult_ac)
  have "b*?t*(bG+bH) \<le> bG*(bG+bH)" by (rule mult_le_mono1[OF bg])
  also have "\<dots> = bG^2 + 384*L" by (simp only: distrib_left gh power2_eq_square)
  also have "\<dots> \<le> 385*L" using G2 by arith
  finally show ?thesis .
qed

theorem ending_merge_paid:
  fixes e :: nat
  assumes P: "P \<subseteq> V" and out: "settled_balls E c P s True (4*D) mass ps"
    and inward: "settled_balls E c P s False (4*D) mass qs"
    and ok: "band_lawful E c d (ending_node P ps qs)" "kids_ok P (node_kids (ending_node P ps qs))"
    and deep: "6 \<le> b" "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b::nat)^2"
  shows "real (merge_bill G.vol (ending_node P ps qs)) \<le>
    25231360*real L*node_credit (G.vol P) d G.vol (node_kids (ending_node P ps qs))/(real b*real ((2::nat)^e))"
proof -
  let ?K = "real b*real ((2::nat)^e)" and ?nd = "ending_node P ps qs"
  let ?C = "node_credit (G.vol P) d G.vol (node_kids ?nd)"
  have K: "0 < ?K" using b_pos by simp
  have lim: "?K*(real bG+real bH) \<le> 385*real L"
    using of_nat_mono[OF heavy_ending_rate[OF deep], where 'a=real] by simp
  have price: "real (G.vol P) \<le> 8*?C" by (rule kids_credit[OF P ok(2)])
  have "real (merge_bill G.vol ?nd) \<le> 8192*(real bG+real bH)*real (G.vol P)"
    using of_nat_mono[OF ending_merge_bill[OF P out inward ok(1)], where 'a=real] by simp
  then have "real (merge_bill G.vol ?nd)*?K \<le> (8192*(real bG+real bH)*real (G.vol P))*?K"
    by (rule mult_right_mono) (use K in simp)
  also have "\<dots> = 8192*(?K*(real bG+real bH))*real (G.vol P)" by (simp add: mult_ac)
  also have "\<dots> \<le> 8192*(385*real L)*(8*?C)"
    by (intro mult_mono mult_left_mono lim price) simp_all
  also have "\<dots> = 25231360*real L*?C" by (simp add: mult_ac)
  finally show ?thesis unfolding pos_le_divide_eq[OF K] .
qed

end

context deep_attempt_context
begin

interpretation WideTraces: csr_regions V mass L N st to eid cst E c "4*D" d arrange
  by (rule csr_regions_axioms)

interpretation W: deep_wide_stage E c P mass D L B.bG e "\<lambda>out u. ending_points out P u"
  by (rule deep_wide_stage.intro)
     (use G.finite_sub[OF P(1)] G.vol_pos[OF P(1,2)] B.params_pos
       WideTraces.region_points(1)[OF P(1)] in \<open>auto simp: G.vol_def\<close>)

lemma frontier_credits_and_potential:
  fixes Cw Cr :: real and ks :: "(nat set \<times> nat) list"
  assumes good: "attempt_centers_ok cs"
    and success: "computed_division P (2^e) (attempt_region cs) = Inr frontier_pieces"
  defines "Cw \<equiv> (\<Sum>K\<leftarrow>wide_pads W.stored_wide_cut cs P.
      size_diameter_credit (real (G.vol P)) (real d) (real (G.vol K)) (real d))"
    and "Cr \<equiv> node_credit (G.vol P) d G.vol (node_kids (residual_band_node P (2^e) (attempt_region cs)))"
    and "ks \<equiv> deep_requests (Deep_Frontier (residual_band_node P (2^e) (attempt_region cs)) (W.wide_node cs d))"
  shows "node_credit (G.vol P) d G.vol ks = Cr+Cw"
    "(\<Sum>(K,k)\<leftarrow>ks. Phi (real L) (real (G.vol K)) (real k)) \<le> Phi L (G.vol P) d"
    "real (G.vol P) \<le> 8*(Cr+Cw)"
    "0 \<le> Cr" "0 \<le> Cw"
proof -
  let ?A = "attempt_region cs" and ?wide = "W.wide_node cs d"
  let ?res = "residual_band_node P (2^e) ?A" and ?plan = "carve_deep W.stored_wide_cut cs P d"
  let ?pk = "wide_pads W.stored_wide_cut cs P" and ?r = "node_kids ?res"
  let ?w = "node_kids ?wide" and ?v = "\<lambda>K. real (G.vol K)"
  let ?phi = "\<lambda>K k. Phi (real L) (?v K) (real k)"
  let ?credit = "\<lambda>K k. size_diameter_credit (?v P) (real d) (?v K) (real k)"
  have A: "?A \<subseteq> P" by (rule attempt_region_sub[OF good])
  have AV: "?A \<subseteq> V" by (rule subset_trans[OF A P(1)])
  have inv: "call_inv E c ?A d" by (rule call_inv_mono[OF P(3) A G.finite_sub[OF P(1)] order_refl])
  have d: "1 \<le> d" using diam by simp
  have mass: "sum ((!) mass) P \<le> 2^L" using G.vol_le[OF P(1)] unfolding G.vol_def .
  have centers: "W.wide_centers_ok cs" using good by (simp add: attempt_centers_ok_def)
  have wide: "?w = deep_children P ?plan" by (simp add: W.wide_node_def Let_def deep_band_node_def)
  have asks: "ks = ?r @ filter (\<lambda>x. fst x \<noteq> ?A) ?w"
    unfolding ks_def using residual_band_node_lawful(1)[OF AV inv] by (simp add: deep_requests.simps)
  have sum: "(\<Sum>(K,k)\<leftarrow>ks. f K k) = (\<Sum>(K,k)\<leftarrow>?r. f K k) + (\<Sum>K\<leftarrow>?pk. f K d)"
    for f :: "nat set \<Rightarrow> nat \<Rightarrow> real"
    unfolding asks wide by (simp only: map_append sum_list_append W.wide_pad_requests_sum[OF centers mass d])
  show "node_credit (G.vol P) d G.vol ks = Cr+Cw" unfolding sum[of ?credit] Cr_def Cw_def by simp
  note wide_pay = W.stored_wide_payments[OF centers mass subset_refl d]
  have conservation: "(\<Sum>(K,k)\<leftarrow>deep_children P ?plan. ?phi K d) \<le> ?phi P d"
  proof -
    have price: "?v P*density (real L) (?v P) (real d) = ?phi P d" by (simp add: density_def Phi_def mult_ac)
    show ?thesis using conjunct1[OF conjunct2[OF conjunct2[OF wide_pay]], folded G.vol_def] unfolding price .
  qed
  have wide_sum: "(\<Sum>(K,k)\<leftarrow>deep_children P ?plan. ?phi K d) = ?phi ?A d + (\<Sum>K\<leftarrow>?pk. ?phi K d)"
    by (rule wide_pad_sum)
  have divide_phi: "(\<Sum>(K,k)\<leftarrow>?r. ?phi K k) \<le> ?phi ?A d"
    using residual_band_conservation[where X=P and depth_bits="2^e", OF AV inv]
    by (simp only: case_prod_unfold map_map comp_def fst_conv snd_conv)
  show "(\<Sum>(K,k)\<leftarrow>ks. ?phi K k) \<le> ?phi P d"
    unfolding sum[of ?phi] using conservation[unfolded wide_sum] divide_phi by linarith
  have div_mass: "real (2^e::nat)*?v ?A \<le> Cr" unfolding Cr_def
    by (rule residual_frontier_mass_credit[where depth_bits="2^e", OF P(1,3) A success])
  have one: "?v ?A \<le> Cr"
  proof -
    have t: "1 \<le> real (2^e::nat)" by simp
    have "?v ?A \<le> real (2^e::nat)*?v ?A" using mult_right_mono[OF t, of "?v ?A"] by simp
    then show ?thesis by (rule order_trans[OF _ div_mass])
  qed
  have pad_mass: "?v K/8 \<le> ?credit K d" if hit: "K \<in> set ?pk" for K
  proof -
    have vis: "K \<in> set (map fst (deep_children P ?plan))"
    proof -
      have eq: "(\<Sum>(S,k)\<leftarrow>deep_children P ?plan. {#S#}) = {#?A#} + (\<Sum>S\<leftarrow>?pk. {#S#})"
        by (rule wide_pad_sum)
      have mset_pair: "(\<Sum>(S,k)\<leftarrow>xs. {#S#}) = mset (map fst xs)" for xs
        by (induction xs) (auto split: prod.splits)
      have mset_single: "(\<Sum>S\<leftarrow>xs. {#S#}) = mset xs" for xs by (induction xs) simp_all
      have bags: "mset (map fst (deep_children P ?plan)) = {#?A#} + mset ?pk"
        using eq unfolding mset_pair mset_single .
      have "set (map fst (deep_children P ?plan)) = {?A} \<union> set ?pk"
        using arg_cong[OF bags, where f=set_mset] by simp
      then show ?thesis using hit by simp
    qed
    then obtain k where mem: "(K,k) \<in> set (deep_children P ?plan)" by force
    have "\<not> K \<subseteq> ?A" by (rule bspec[OF conjunct2[OF conjunct2[OF conjunct2[OF wide_pay]]] hit])
    then have ne: "K \<noteq> ?A" by auto
    have K: "K \<subseteq> P" "8*sum ((!) mass) K \<le> 7*sum ((!) mass) P"
      using W.wide_children_post[OF centers mass subset_refl, where d=d] mem ne by auto
    have le: "?v K \<le> ?v P" using G.vol_mono[OF K(1) P(1)] by (simp only: of_nat_le_iff)
    have sm: "8*?v K \<le> 7*?v P" using of_nat_mono[OF K(2), where 'a=real]
      unfolding G.vol_def by (simp only: of_nat_mult of_nat_numeral)
    show ?thesis by (rule child_pays_mass[OF _ le _ order_refl]) (use d sm in simp_all)
  qed
  have total: "(\<Sum>K\<leftarrow>?pk. ?v K) \<le> 8*Cw"
  proof -
    have eighth: "(\<Sum>K\<leftarrow>xs. ?v K/8) = (\<Sum>K\<leftarrow>xs. ?v K)/8" for xs
      by (induction xs) (simp_all add: add_divide_distrib)
    have "(\<Sum>K\<leftarrow>?pk. ?v K/8) \<le> Cw" unfolding Cw_def by (rule sum_list_mono, rule pad_mass)
    then show ?thesis unfolding eighth by linarith
  qed
  have plan: "deep_plan_ok E c W.wide_width P ?plan" by (rule W.wide_stage_post(2)[OF centers])
  have paid: "G.vol P \<le> sum_list (map G.vol (map fst (deep_children P ?plan)))"
    by (rule divider.padded_mass[OF deep_plan_padded[OF plan] P(1)])
  have cover: "?v P \<le> (\<Sum>(K,k)\<leftarrow>deep_children P ?plan. ?v K)"
    using of_nat_mono[OF paid, where 'a=real] by (simp only: map_map real_sum_list comp_def case_prod_unfold)
  have cover_sum: "(\<Sum>(K,k)\<leftarrow>deep_children P ?plan. ?v K) = ?v ?A + (\<Sum>K\<leftarrow>?pk. ?v K)"
    by (rule wide_pad_sum)
  show Cr: "0 \<le> Cr" by (rule order_trans[OF _ div_mass]) simp
  show "0 \<le> Cw" unfolding Cw_def by (rule sum_list_nonneg) (use pad_mass in fastforce)
  have "?v P \<le> Cr+8*Cw" by (rule order_trans[OF cover[unfolded cover_sum] add_mono[OF one total]])
  also have "\<dots> \<le> 8*Cr+8*Cw" using Cr by linarith
  also have "\<dots> = 8*(Cr+Cw)" by (rule distrib_left[symmetric])
  finally show "?v P \<le> 8*(Cr+Cw)" .
qed

theorem frontier_merge_bound:
  assumes good: "attempt_centers_ok cs"
    and success: "computed_division P (2^e) (attempt_region cs) = Inr frontier_pieces"
    and deep: "6 \<le> b" "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b::nat)^2"
  defines "residual \<equiv> residual_band_node P (2^e) (attempt_region cs)"
    and "wide \<equiv> W.wide_node cs d"
  shows "real (merge_bill G.vol residual + merge_bill G.vol wide) \<le>
    160056*real L*node_credit (G.vol P) d G.vol (deep_requests (Deep_Frontier residual wide)) /
      (real b*real ((2::nat)^e))"
proof -
  let ?N = "B.bN" and ?J = "wide_blocks L B.bG e" and ?G = "real B.bG"
  let ?M = "real (G.vol P)" and ?R = "real (G.vol (attempt_region cs))" and ?t = "real ((2::nat)^e)"
  let ?Cr = "node_credit (G.vol P) d G.vol (node_kids residual)"
  let ?Cw = "(\<Sum>K\<leftarrow>wide_pads W.stored_wide_cut cs P.
      size_diameter_credit ?M (real d) (real (G.vol K)) (real d))"
  let ?Pr = "?G*?Cr/(4*real L)" and ?Xr = "?Cr/(9*real L)"
  let ?Pw = "?G*?Cw/(6*real L)" and ?Xw = "?Cw/(12*real L)"
  let ?fr = "real ?N*(2*?R+?Pr) + real ?N*?G*(2*?Pr+?Xr)"
  let ?fw = "real ?J*(2*?M+?Pw) + real ?J*?G*(2*?Pw+?Xw)"
  interpret K: deep_parameters b e "2^b" L B.bG "2^e"
    by (rule deep_parameters.intro[OF deep(1,2) refl L_band B.bG_def refl deep(3)])
  have A: "attempt_region cs \<subseteq> P" by (rule attempt_region_sub[OF good])
  have inv: "call_inv E c (attempt_region cs) d" by (rule call_inv_mono[OF P(3) A G.finite_sub[OF P(1)] order_refl])
  have centers: "W.wide_centers_ok cs" using good by (simp add: attempt_centers_ok_def)
  have h: "B.bH \<le> B.bN" by (rule B.residual_grid_order[OF deep(1)])
  have hs: "B.hS \<le> B.bS" unfolding B.hS_def B.bS_def by (rule mult_le_mono2[OF h])
  have limits: "inner_limit residual = 128*(4*B.bG*?N)" "outer_limit residual = 512*?N"
    "inner_limit wide = 128*(4*B.bG*?J)" "outer_limit wide = 512*?J"
    by (simp_all only: residual_def residual_band_node_def deep_band_node_def band_node.sel max_absorb1[OF h]
        max_absorb1[OF hs, unfolded B.bS_def] B.bS_def wide_def W.wide_node_def Let_def)
  have rt: "real (Suc (128*(4*B.bG*n))) \<le> 513*real n*?G" "real (Suc (512*n)) \<le> 513*real n"
    if "0 < n" for n
  proof -
    have one: "1 \<le> B.bG*n" using that B.params_pos(1) by simp
    have "real (Suc (128*(4*B.bG*n))) \<le> real (513*B.bG*n)"
      using one by (simp only: of_nat_le_iff; simp add: algebra_simps; arith)
    then show "real (Suc (128*(4*B.bG*n))) \<le> 513*real n*?G" by (simp add: mult_ac)
    have "real (Suc (512*n)) \<le> real (513*n)" using that by (simp only: of_nat_le_iff; arith)
    then show "real (Suc (512*n)) \<le> 513*real n" by simp
  qed
  have J: "0 < ?J" by (simp add: wide_blocks_def)
  have rhs: "node_credit (G.vol P) d G.vol (deep_requests (Deep_Frontier residual wide)) = ?Cr+?Cw"
    using frontier_credits_and_potential(1)[OF good success] unfolding residual_def wide_def .
  have cover: "?M \<le> 8*(?Cr+?Cw)" and cr: "0 \<le> ?Cr" and cw: "0 \<le> ?Cw"
    using frontier_credits_and_potential(3-5)[OF good success] unfolding residual_def by auto
  have nn: "0 \<le> ?Pr" "0 \<le> ?Xr" "0 \<le> ?Pw" "0 \<le> ?Xw" using cr cw by simp_all
  have residual_bill: "real (merge_bill G.vol residual) \<le> 513*?fr"
    by (rule merge_work_from_round_limits[OF residual_band_bill[where depth_bits="2^e", OF P(1) A inv, folded residual_def], unfolded limits,
        OF rt(1)[OF B.params_pos(2)] rt(2)[OF B.params_pos(2)] nn(1,2)]) simp
  have wide_bill: "real (merge_bill G.vol wide) \<le> 513*?fw"
    by (rule merge_work_from_round_limits[OF B.wide_band_bill[where e=e, OF P(1) W.deep_wide_stage_axioms centers, folded wide_def],
        unfolded limits, OF rt(1)[OF J] rt(2)[OF J] nn(3,4)]) simp
  have residual_parent: "?t*?R \<le> ?Cr"
    unfolding residual_def by (rule residual_frontier_mass_credit[OF P(1,3) A success])
  have g: "1 \<le> ?G" using B.params_pos(1) by simp
  have knob: "real b*real ?N \<le> 87*real L" "real b*?t*real ?J \<le> 3*real L" "?t*?G^2 \<le> real L"
    using of_nat_mono[OF B.bill_params(1), where 'a=real] of_nat_mono[OF K.deep_wide_budget, where 'a=real]
      of_nat_mono[OF K.deep_grid_budget(1), where 'a=real]
    unfolding wide_blocks_def by (simp_all only: power2_eq_square of_nat_mult of_nat_power of_nat_numeral)
  have rates: "?fr+?fw \<le> 312*real L*(?Cr+?Cw)/(real b*?t)"
    using deep_merge_budget[where K=3 and N="real ?N" and J="real ?J",
       OF _ _ _ cr cw _ _ g residual_parent order_refl order_refl order_refl order_refl cover knob]
      B.params_pos(6) b_pos by simp
  have "real (merge_bill G.vol residual + merge_bill G.vol wide) \<le> 513*(?fr+?fw)"
    using add_mono[OF residual_bill wide_bill] by (simp only: of_nat_add distrib_left)
  also have "\<dots> \<le> 513*(312*real L*(?Cr+?Cw)/(real b*?t))" by (rule mult_left_mono[OF rates]) simp
  finally show ?thesis unfolding rhs by (simp add: mult_ac)
qed

lemma heavy_attempt_merge_bound:
  assumes good: "attempt_centers_ok cs" and run: "deep_attempt cs = Inr (Inl nd)"
    and deep: "6 \<le> b" "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b::nat)^2"
  shows "real (merge_bill G.vol nd) \<le> 25231360*real L*node_credit (G.vol P) d G.vol (node_kids nd) /
    (real b*real ((2::nat)^e))"
proof -
  let ?A = "attempt_region cs"
  have A: "?A \<subseteq> P" by (rule attempt_region_sub[OF good])
  obtain Z u where division: "computed_division P (2^e) ?A = Inl (Z,u)" and node: "nd = computed_ending b P u"
    using run by (auto simp: deep_attempt_def Let_def split: sum.splits prod.splits if_splits)
  have u: "u \<in> P" using computed_division_post[where depth_bits="2^e", OF P(1,3) A] division A by auto
  have out: "settled_balls E c P u out (4*D) mass (ending_points out P u)" for out
    by (rule WideTraces.region_points(1)[OF P(1) u])
  have lawful: "band_lawful E c d nd" and kids: "B.kids_ok P (node_kids nd)"
    using attempt_finished[OF good run] by (simp_all add: deep_result_ok_def)
  have same: "nd = B.ending_node P (ending_points True P u) (ending_points False P u)"
    using node by (simp add: computed_ending_def)
  show ?thesis unfolding same by (rule B.ending_merge_paid[OF P(1) out out lawful[unfolded same] kids[unfolded same] deep])
qed

definition shape_merge_work where
  "shape_merge_work shape = (case shape of Deep_Heavy nd \<Rightarrow> merge_bill G.vol nd
    | Deep_Frontier residual wide \<Rightarrow> merge_bill G.vol residual + merge_bill G.vol wide)"

lemma constructed_terminal:
  "\<exists>cs result. attempt_centers_ok cs \<and> deep_attempt cs = Inr result \<and>
     deep_result_ok result \<and> constructed_shape = assemble_shape result"
proof -
  obtain result where result: "deep_attempts (2^(2^e)) deep_attempt [] = Some result" "deep_result_ok result"
    using computed_attempts_correct by blast
  have completed: "\<exists>final. attempt_centers_ok final \<and> deep_attempt final = Inr result"
    if "attempt_centers_ok starts" "deep_attempts k deep_attempt starts = Some result" for k starts
    using that
  proof (induction k arbitrary: starts)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    show ?case
    proof (cases "deep_attempt starts")
      case (Inl z)
      have ok: "attempt_centers_ok (z#starts)" by (rule attempt_step[OF Suc.prems(1) Inl])
      show ?thesis by (rule Suc.IH[OF ok]) (use Suc.prems(2) Inl in simp)
    next
      case (Inr a)
      then have "a = result" using Suc.prems(2) by simp
      then show ?thesis using Suc.prems(1) Inr by blast
    qed
  qed
  obtain cs where cs: "attempt_centers_ok cs" "deep_attempt cs = Inr result" using completed[OF attempt_empty result(1)] by blast
  have shape: "constructed_shape = assemble_shape result" unfolding constructed_shape_def result(1) by simp
  show ?thesis using cs result(2) shape by blast
qed

lemma frontier_attempt_plan:
  assumes run: "deep_attempt cs = Inr (Inr (wide,A,fs))"
  shows "computed_division P (2^e) (attempt_region cs) = Inr fs" "A = attempt_region cs" "wide = W.wide_node cs d"
  using run by (auto simp: deep_attempt_def Let_def split: sum.splits prod.splits if_splits)

theorem constructed_merge_bound:
  assumes deep: "6 \<le> b" "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b::nat)^2"
  shows "real (shape_merge_work constructed_shape) \<le>
    25231360*real L*node_credit (G.vol P) d G.vol (deep_requests constructed_shape) / (real b*real ((2::nat)^e))"
proof -
  obtain cs result where cs: "attempt_centers_ok cs" "deep_attempt cs = Inr result"
    and shape: "constructed_shape = assemble_shape result" using constructed_terminal by blast
  show ?thesis
  proof (cases result)
    case (Inl node)
    show ?thesis using heavy_attempt_merge_bound[OF cs(1) cs(2)[unfolded Inl] deep]
      unfolding shape Inl by (simp add: shape_merge_work_def)
  next
    case (Inr success)
    obtain wide A fs where success: "success = (wide,A,fs)" by (cases success) auto
    note frontier = frontier_attempt_plan[OF cs(2)[unfolded Inr success]]
    have layout: "constructed_shape = Deep_Frontier (residual_band_node P (2^e) (attempt_region cs)) (W.wide_node cs d)"
      unfolding shape Inr success frontier(2,3) by simp
    let ?C = "node_credit (G.vol P) d G.vol (deep_requests constructed_shape)"
    let ?den = "real b*real ((2::nat)^e)"
    have "real (shape_merge_work constructed_shape) \<le> 160056*real L*?C/?den"
      unfolding layout shape_merge_work_def by (simp only: deep_shape.case; rule frontier_merge_bound[OF cs(1) frontier(1) deep])
    also have "\<dots> \<le> 25231360*real L*?C/?den"
    proof -
      have cc: "0 \<le> ?C" unfolding layout
        using frontier_credits_and_potential(1,4,5)[OF cs(1) frontier(1)] by linarith
      show ?thesis by (rule divide_right_mono, intro mult_right_mono) (use cc in simp_all)
    qed
    finally show ?thesis .
  qed
qed

theorem constructed_credit_and_conservation:
  shows "real (G.vol P) \<le> 8*node_credit (G.vol P) d G.vol (deep_requests constructed_shape)"
    "(\<Sum>(K,k)\<leftarrow>deep_requests constructed_shape. Phi (real L) (real (G.vol K)) (real k)) \<le> Phi L (G.vol P) d"
proof -
  obtain cs result where cs: "attempt_centers_ok cs" "deep_attempt cs = Inr result"
    and post: "deep_result_ok result" and shape: "constructed_shape = assemble_shape result"
    using constructed_terminal by blast
  let ?credit = "node_credit (G.vol P) d G.vol (deep_requests constructed_shape)"
  let ?price = "\<lambda>x. case x of (K,k) \<Rightarrow> Phi (real L) (real (G.vol K)) (real k)"
  have both: "real (G.vol P) \<le> 8*?credit \<and> sum_list (map ?price (deep_requests constructed_shape)) \<le> Phi L (G.vol P) d"
  proof (cases result)
    case (Inl nd)
    have ok: "B.kids_ok P (node_kids nd)" using post by (simp add: Inl deep_result_ok_def)
    then show ?thesis using B.kids_credit[OF P(1) ok] unfolding shape Inl by simp
  next
    case (Inr success)
    obtain wide A fs where success: "success = (wide,A,fs)" by (cases success) auto
    note frontier = frontier_attempt_plan[OF cs(2)[unfolded Inr success]]
    show ?thesis unfolding shape Inr success frontier(2,3) assemble_shape.simps
      using frontier_credits_and_potential(1,2,3)[OF cs(1) frontier(1)] by simp
  qed
  then show "real (G.vol P) \<le> 8*?credit"
    "sum_list (map ?price (deep_requests constructed_shape)) \<le> Phi L (G.vol P) d" by blast+
qed

lemma constructed_child_diameter:
  assumes hit: "(K,k) \<in> set (deep_requests constructed_shape)"
  shows "k \<le> d"
proof -
  obtain cs result where cs: "attempt_centers_ok cs" "deep_attempt cs = Inr result"
    and post: "deep_result_ok result" and shape: "constructed_shape = assemble_shape result"
    using constructed_terminal by blast
  show ?thesis
  proof (cases result)
    case (Inl nd)
    have ok: "B.kids_ok P (node_kids nd)" using post by (simp add: Inl deep_result_ok_def)
    have "(K,k) \<in> set (node_kids nd)" using hit unfolding shape Inl by simp
    then show ?thesis using ok by auto
  next
    case (Inr success)
    obtain wide A fs where success: "success = (wide,A,fs)" by (cases success) auto
    note plan = frontier_attempt_plan[OF cs(2)[unfolded Inr success]]
    have A: "attempt_region cs \<subseteq> P" by (rule attempt_region_sub[OF cs(1)])
    have sub: "attempt_region cs \<subseteq> V" using A P(1) by blast
    have inv: "call_inv E c (attempt_region cs) d"
      by (rule call_inv_mono[OF P(3) A G.finite_sub[OF P(1)] order_refl])
    let ?r = "residual_band_node P (2^e) (attempt_region cs)"
    have requests: "deep_requests constructed_shape =
        node_kids ?r @ filter (\<lambda>x. fst x \<noteq> attempt_region cs) (node_kids wide)"
      unfolding shape Inr success plan(2)
      using residual_band_node_lawful(1)[OF sub inv] by simp
    have result: "deep_result_ok (Inr (wide,attempt_region cs,fs))"
      using post unfolding Inr success plan(2) .
    have w: "\<forall>(B,k)\<in>set (node_kids wide). B \<noteq> attempt_region cs \<longrightarrow>
        B \<subseteq> P \<and> k = d \<and> 8*G.vol B \<le> 7*G.vol P"
      using result unfolding deep_result_ok_def sum.case prod.case by blast
    have wide: "k = d" if "(K,k) \<in> set (node_kids wide)" "K \<noteq> attempt_region cs"
      using bspec[OF w that(1)] that(2) by simp
    have small: "\<forall>(B,k)\<in>set (node_kids ?r). k \<le> d"
      using residual_band_node_requests[OF P(1,3) A plan(1)] by auto
    show ?thesis using hit[unfolded requests] small wide by auto
  qed
qed

lemma constructed_mass_cover:
  "G.vol P \<le> (\<Sum>(K,k)\<leftarrow>deep_requests constructed_shape. G.vol K)"
proof -
  have cover: "\<Union>(set (map fst (node_kids nd))) = node_domain nd" if "band_lawful E c d nd" for nd
  proof (cases nd)
    case (Band_Node S ks t bi outs w bo)
    have ref: "padded_refinement E c t S (map fst ks)"
      using that unfolding Band_Node band_lawful_def band_node.case by blast
    show ?thesis unfolding Band_Node band_node.sel by (rule adaptive_padded_union[OF ref])
  qed
  have valid: "deep_shape_ok E c P d constructed_shape" using constructed_shape_post by simp
  have all: "\<Union>(set (map fst (deep_requests constructed_shape))) = P"
  proof (cases constructed_shape)
    case (Deep_Heavy node)
    have "band_lawful E c d node" "node_domain node = P" using valid unfolding Deep_Heavy by simp_all
    then show ?thesis using cover[of node] unfolding Deep_Heavy by simp
  next
    case (Deep_Frontier residual wide)
    have r: "\<Union>(set (map fst (node_kids residual))) = node_domain residual"
      and w: "\<Union>(set (map fst (node_kids wide))) = P"
      and sub: "node_domain residual \<subseteq> P"
      using cover[of residual] cover[of wide] valid unfolding Deep_Frontier by simp_all
    show ?thesis unfolding Deep_Frontier deep_requests.simps
      using r w sub by auto
  qed
  have union_le: "sum ((!) mass) (\<Union>(set xs)) \<le> (\<Sum>K\<leftarrow>xs. sum ((!) mass) K)"
    if "\<forall>K\<in>set xs. finite K" for xs
    using that
  proof (induction xs)
    case Nil
    show ?case by simp
  next
    case (Cons K xs)
    have fin: "finite K" "finite (\<Union>(set xs))" using Cons.prems by auto
    have "sum ((!) mass) (K \<union> \<Union>(set xs)) \<le> sum ((!) mass) K + sum ((!) mass) (\<Union>(set xs))"
      using sum_Un_nat[OF fin, of "(!) mass"] by simp
    then show ?case using Cons.IH Cons.prems by simp
  qed
  have fin: "\<forall>K\<in>set (map fst (deep_requests constructed_shape)). finite K"
  proof (intro ballI)
    fix K assume "K \<in> set (map fst (deep_requests constructed_shape))"
    then have "K \<subseteq> \<Union>(set (map fst (deep_requests constructed_shape)))" by (rule Union_upper)
    then show "finite K" unfolding all by (rule finite_subset[OF _ G.finite_sub[OF P(1)]])
  qed
  show ?thesis unfolding G.vol_def case_prod_unfold
    using union_le[OF fin, unfolded all] by (simp only: map_map comp_def)
qed

abbreviation "residual_attempt_charge \<equiv> \<lambda>cs.
  real (expanded_work (\<lambda>A. band_allowance A (sorted_list_of_set A) A A) (residual_tree P (2^e) (attempt_region cs)))"

definition construction_allowance where
  "construction_allowance =
    (let a = (2::nat)^(2^e); q = ((2::nat)^b)^4 in
       real q*attempt_charge a deep_attempt residual_attempt_charge [] +
       attempt_charge a deep_attempt (real \<circ> stored_scan_charge) [] +
       real (2*a*q*G.vol P))"

theorem constructed_search_bound:
  assumes deep: "6 \<le> b" "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b::nat)^2"
    and cutoff: "((2::nat)^b)^4 \<le> G.vol P"
  shows "construction_allowance \<le> 10800*real (G.vol P)*real L/(real b*real ((2::nat)^e))"
proof -
  let ?x = "(2::nat)^b" and ?t = "(2::nat)^e" and ?a = "(2::nat)^(2^e)"
  let ?M = "real (G.vol P)" and ?q = "real (((2::nat)^b)^4)" and ?G = "real B.bG"
  let ?N = "wide_blocks L B.bG e" and ?r = "real ?a*real ?t*?M*?G*?q"
  let ?s = "(real ?a)^2*(?M+real L)"
  interpret K: deep_parameters b e ?x L B.bG ?t
    by (rule deep_parameters.intro[OF deep(1,2) refl L_band B.bG_def refl deep(3)])
  have g: "1 \<le> ?G" and t: "1 \<le> real ?t" using B.params_pos(1) K.tau_large by simp_all
  have N: "?N \<le> 3*L"
  proof -
    have "1 \<le> b*?t" using b_pos K.tau_large by simp
    then have "?N \<le> b*?t*?N" using mult_le_mono1[of 1 "b*?t" ?N] by simp
    then show ?thesis using K.deep_wide_budget unfolding wide_blocks_def by linarith
  qed
  have coef: "real (26*Suc B.bG+8)*real (8*?t)*(143/128) \<le> 540*real ?t*?G"
  proof -
    have f: "real (26*Suc B.bG+8) \<le> 60*?G" using g by simp
    have k: "real (8*?t)*(143/128) \<le> 9*real ?t" by simp
    have "real (26*Suc B.bG+8)*(real (8*?t)*(143/128)) \<le> (60*?G)*(9*real ?t)"
      by (intro mult_mono f k) simp_all
    then show ?thesis by (simp add: mult_ac)
  qed
  have search: "?q*attempt_charge ?a deep_attempt residual_attempt_charge [] \<le> 540*?r"
  proof -
    have charge: "attempt_charge ?a deep_attempt residual_attempt_charge [] \<le>
        real ?a*(real (26*Suc B.bG+8)*real (8*?t)*(143/128))*?M"
      using residual_searches_across_attempts by (simp only: mult.assoc)
    have "?q*attempt_charge ?a deep_attempt residual_attempt_charge [] \<le>
      ?q*(real ?a*(real (26*Suc B.bG+8)*real (8*?t)*(143/128))*?M)"
      by (rule mult_left_mono[OF charge]) simp
    also have "\<dots> \<le> ?q*(real ?a*(540*real ?t*?G)*?M)"
      by (intro mult_left_mono mult_right_mono coef) simp_all
    also have "\<dots> = 540*?r" by (simp add: mult_ac)
    finally show ?thesis .
  qed
  have scan: "attempt_charge ?a deep_attempt (real \<circ> stored_scan_charge) [] \<le> 89*?s"
  proof -
    have L1: "1 \<le> L" using B.params_pos(6) by simp
    have raw: "70*G.vol P + 8*?N + 58*B.bG + 7 \<le> 89*(G.vol P+L)"
      by (rule stored_scan_capacity[OF N B.bill_params(4) L1])
    have scaled: "(real ?a)^2*real (70*G.vol P + 8*?N + 58*B.bG + 7) \<le> (real ?a)^2*real (89*(G.vol P+L))"
      by (rule mult_left_mono[OF of_nat_mono[OF raw]]) simp
    have "attempt_charge ?a deep_attempt (real \<circ> stored_scan_charge) [] \<le>
        (real ?a)^2*real (89*(G.vol P+L))"
      by (rule order_trans[OF stored_scans_across_attempts scaled])
    also have "\<dots> = 89*?s" by (simp only: of_nat_mult of_nat_add of_nat_numeral mult_ac)
    finally show ?thesis .
  qed
  have ambient: "real (2*?a*(?x^4)*G.vol P) \<le> 2*?r"
  proof -
    have "1*(1::real) \<le> real ?t*?G" by (rule mult_mono[OF t g]) simp_all
    then have "1 \<le> real ?t*?G" by simp
    then have "(2*real ?a*?q*?M)*1 \<le> (2*real ?a*?q*?M)*(real ?t*?G)"
      by (rule mult_left_mono) simp
    then show ?thesis by (simp add: mult_ac)
  qed
  have "construction_allowance \<le> 540*?r + 89*?s + 2*?r"
    unfolding construction_allowance_def Let_def by (rule add_mono[OF add_mono[OF search scan] ambient])
  also have "\<dots> = 542*?r + 89*?s" by algebra
  also have "\<dots> \<le> 600*?r + 600*?s" by (intro add_mono mult_right_mono) simp_all
  also have "\<dots> = 600*(?r+?s)" by (rule distrib_left[symmetric])
  finally have work: "construction_allowance \<le> 600*(?r+?s)" .
  have budgets: "real b*real ?t*(real ?a*real ?t*?G*?q) \<le> 16*real L"
    "(real ?a)^2*real b*real ?t \<le> ?M" "(real ?a)^2*real b*real ?t \<le> real L"
    using of_nat_mono[OF K.restart_budgets(1)[OF cutoff], where 'a=real]
      of_nat_mono[OF K.restart_budgets(2)[OF cutoff], where 'a=real] of_nat_mono[OF K.restart_budgets(3)[OF cutoff], where 'a=real]
    by (simp_all only: power2_eq_square of_nat_mult of_nat_power of_nat_numeral)
  have rate: "?r+?s \<le> 18*?M*real L/(real b*real ?t)"
    using deep_search_budget[where b="real b" and tau="real ?t" and a="real ?a" and M="?M" and L="real L" and g="?G" and q="?q",
      OF _ _ _ _ _ budgets] b_pos by (simp add: mult_ac)
  have "construction_allowance \<le> 600*(18*?M*real L/(real b*real ?t))"
    by (rule order_trans[OF work mult_left_mono[OF rate]]) simp
  then show ?thesis by (simp add: mult_ac)
qed

theorem constructed_call_bound:
  assumes deep: "6 \<le> b" "2 \<le> e" "2^(2^e)*(2^e)^2*b \<le> (2^b::nat)^2"
    and cutoff: "((2::nat)^b)^4 \<le> G.vol P"
  shows "construction_allowance + real (shape_merge_work constructed_shape) \<le>
    25317760*real L*node_credit (G.vol P) d G.vol (deep_requests constructed_shape)/(real b*real ((2::nat)^e))"
proof -
  let ?C = "node_credit (G.vol P) d G.vol (deep_requests constructed_shape)"
  let ?t = "real ((2::nat)^e)"
  have construction: "construction_allowance \<le> 10800*(8*?C)*real L/(real b*?t)"
    by (rule order_trans[OF constructed_search_bound[OF deep cutoff]], intro divide_right_mono mult_right_mono mult_left_mono
        constructed_credit_and_conservation(1)) simp_all
  have "construction_allowance + real (shape_merge_work constructed_shape) \<le>
      10800*(8*?C)*real L/(real b*?t) + 25231360*real L*?C/(real b*?t)"
    by (rule add_mono[OF construction constructed_merge_bound[OF deep]])
  also have "\<dots> = 25317760*real L*?C/(real b*?t)"
    by (simp only: add_divide_distrib[symmetric]; rule arg_cong[where f="\<lambda>x. x/(real b*?t)"]; algebra)
  finally show ?thesis .
qed

end

end
