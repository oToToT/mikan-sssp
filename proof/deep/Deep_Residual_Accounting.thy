section \<open>Charging the ordinary cuts within a residual division\<close>
theory Deep_Residual_Accounting
  imports Deep_Merge_Accounting Deep_Flat_Division Deep_Budget
begin

context band_divider
begin

lemma residual_light_cut_payment:
  assumes P: "P \<subseteq> V" and cut: "cut_bill_ok P (A,B,Z)"
  defines "C \<equiv> size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d)"
  shows "real (G.vol Z) \<le> real bG*C/(6*real L)"
    "real (G.vol B)-real (G.vol A) \<le> C/(12*real L)"
proof -
  let ?a = "G.vol A" and ?p = "G.vol B" and ?T = "G.vol P"
  have data: "A \<subseteq> B" "B \<subseteq> P" "0 < ?a" "24*?p \<le> 25*?a" "8*?a < ?T"
    "G.vol Z \<le> ?a*(deficit ?T ?a*bG) div (12*L)"
    "?p-?a \<le> ?a*deficit ?T ?a div (24*L)"
    using cut by (auto simp: cut_bill_ok_def fraction_eq deficit_def)
  have ap: "?a \<le> ?p" by (rule G.vol_mono[OF data(1)]) (use data(2) P in blast)
  have quarter: "4*?a \<le> ?T" using data(5) by arith
  note pay = thin_nat_cut_charges[OF data(3) ap data(4) quarter params_pos(6) data(6,7)]
  have "C = real ?p*(log 2 (real ?T)-log 2 (real ?p))" unfolding C_def size_diameter_credit_def by simp
  then show "real (G.vol Z) \<le> real bG*C/(6*real L)" "real ?p-real ?a \<le> C/(12*real L)"
    using pay by simp_all
qed

lemma residual_light_payment:
  assumes P: "P \<subseteq> V"
    and run: "band_collect G.vol P tr (sorted_list_of_set P) P P = Some (Band_Side out xs R)"
    and trial: "trial_ok P tr" "trial_thin P tr"
  defines "C \<equiv> node_credit (G.vol P) d G.vol (map (\<lambda>K. (K,d)) (side_kids out xs R))"
  shows "(\<Sum>x\<leftarrow>side_outs out xs R. real (G.vol (snd x))) - real (G.vol P) \<le> real bG*C/(6*real L)"
    "(\<Sum>K\<leftarrow>side_kids out xs R. real (G.vol K)) - real (G.vol P) \<le> C/(12*real L)"
proof -
  let ?v = "\<lambda>K. real (G.vol K)"
  let ?c = "\<lambda>K. size_diameter_credit (real (G.vol P)) (real d) (?v K) (real d)"
  let ?B = "\<lambda>x. fst (snd x)" and ?Z = "snd \<circ> snd"
  let ?Cs = "sum_list (map (\<lambda>x. ?c (?B x)) xs)"
  have ledger: "R \<subseteq> P" "G.vol P = G.vol R + sum_list (map (G.vol \<circ> fst) xs)"
    "\<forall>x\<in>set xs. cut_bill_ok P x"
    using collect_ledger[OF run subset_refl subset_refl P trial] by simp_all
  have pay: "?v (?Z x) \<le> real bG*?c (?B x)/(6*real L)"
    "?v (?B x)-?v (fst x) \<le> ?c (?B x)/(12*real L)" if "x \<in> set xs" for x
  proof -
    have "cut_bill_ok P (fst x, ?B x, ?Z x)" using ledger(3) that by simp
    then show "?v (?Z x) \<le> real bG*?c (?B x)/(6*real L)"
      "?v (?B x)-?v (fst x) \<le> ?c (?B x)/(12*real L)" by (rule residual_light_cut_payment[OF P])+
  qed
  have C: "?Cs \<le> C" unfolding C_def using credit_nonneg[OF ledger(1) P]
    by (simp add: comp_def side_kids_sum)
  have mass: "?v P = ?v R + (\<Sum>x\<leftarrow>xs. ?v (fst x))"
    using arg_cong[OF ledger(2), of real] by (simp only: of_nat_add real_sum_list comp_def)
  have outs: "(\<Sum>x\<leftarrow>side_outs out xs R. ?v (snd x)) - ?v P = (\<Sum>x\<leftarrow>xs. ?v (?Z x))"
  proof -
    have f: "(\<Sum>x\<leftarrow>side_outs out xs R. ?v (snd x)) =
      (\<Sum>x\<leftarrow>xs. ?v (fst x)+?v (?Z x)) + ?v R"
      using arg_cong[OF side_outs_sum[of G.vol out xs R], of real]
      by (simp only: real_sum_list of_nat_add comp_def)
    show ?thesis unfolding f mass sum_list_addf by linarith
  qed
  have kids: "(\<Sum>K\<leftarrow>side_kids out xs R. ?v K) - ?v P = (\<Sum>x\<leftarrow>xs. ?v (?B x)-?v (fst x))"
    unfolding side_kids_sum mass sum_list_subtractf by linarith
  have peel: "(\<Sum>x\<leftarrow>xs. real bG*?c (?B x)/(6*real L)) = real bG*?Cs/(6*real L)"
    by (simp only: divide_inverse sum_list_mult_const sum_list_const_mult)
  have Z: "(\<Sum>x\<leftarrow>xs. ?v (?Z x)) \<le> real bG*?Cs/(6*real L)"
    by (subst peel[symmetric], rule sum_list_mono, rule pay(1))
  show "(\<Sum>x\<leftarrow>side_outs out xs R. ?v (snd x)) - ?v P \<le> real bG*C/(6*real L)"
    unfolding outs by (rule order_trans[OF Z]) (intro divide_right_mono mult_left_mono C; simp)
  have skin: "(\<Sum>x\<leftarrow>xs. ?c (?B x)/(12*real L)) = ?Cs/(12*real L)"
    by (simp only: divide_inverse sum_list_mult_const)
  have X: "(\<Sum>x\<leftarrow>xs. ?v (?B x)-?v (fst x)) \<le> ?Cs/(12*real L)"
    by (subst skin[symmetric], rule sum_list_mono, rule pay(2))
  show "(\<Sum>K\<leftarrow>side_kids out xs R. ?v K) - ?v P \<le> C/(12*real L)"
    unfolding kids by (rule order_trans[OF X], rule divide_right_mono[OF C]) simp
qed

lemma residual_heavy_payment:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and kids: "kids_ok P (node_kids (band_heavy_node P s))"
  defines "C \<equiv> node_credit (G.vol P) d G.vol (node_kids (band_heavy_node P s))"
  shows "(\<Sum>x\<leftarrow>node_outer (band_heavy_node P s). real (G.vol (snd x))) - real (G.vol P) \<le>
    real bG*C/(6*real L)"
proof -
  let ?T = "G.vol P" and ?O = "node_outer (band_heavy_node P s)"
  have nat: "sum_list (map (G.vol \<circ> snd) ?O) \<le> ?T + 2*(?T div bH)" by (rule heavy_plan_post(4)[OF P s])
  have "real (sum_list (map (G.vol \<circ> snd) ?O)) \<le> real (?T + 2*(?T div bH))"
    using nat by (simp only: of_nat_le_iff)
  then have "(\<Sum>x\<leftarrow>?O. real (G.vol (snd x))) - real ?T \<le> 2*real (?T div bH)"
    by (simp only: real_sum_list of_nat_add of_nat_mult of_nat_numeral comp_def; linarith)
  also have "\<dots> \<le> 2*(real ?T/real bH)"
    by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> real bG*real ?T/(192*real L)"
  proof -
    have "real (384*L) \<le> real (bG*bH)" using heavy_blocks by (simp only: of_nat_le_iff)
    then have b: "384*real L \<le> real bG*real bH" by simp
    have "(384*real L)*real ?T \<le> real bG*real bH*real ?T" by (rule mult_right_mono[OF b]) simp
    then show ?thesis using params_pos(4,6)
      by (simp add: field_simps mult_ac)
  qed
  also have "\<dots> \<le> real bG*(8*C)/(192*real L)"
    by (intro divide_right_mono mult_left_mono) (use kids_credit[OF P kids] in \<open>simp_all add: C_def\<close>)
  also have "\<dots> \<le> real bG*C/(6*real L)"
  proof -
    have "0 \<le> C" using kids_credit[OF P kids] unfolding C_def by linarith
    then have "0 \<le> real bG*C/(24*real L)" by simp
    then show ?thesis by (simp add: algebra_simps; linarith)
  qed
  finally show ?thesis .
qed

end

context band_csr
begin

lemma residual_split_price:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and inv: "call_inv E c P d"
  defines "ks \<equiv> node_kids (budget_shape P)"
    and "F \<equiv> \<lambda>(K,e). reconstruction_price (real L) (real (G.vol K)) (real e)"
  shows "node_credit (G.vol P) d G.vol ks \<le> (143/128)*(F (P,d) - sum_list (map F ks))"
    "12*real L*((\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P)) \<le> F (P,d) - sum_list (map F ks)"
proof -
  let ?v = "\<lambda>x. real (G.vol (fst x))" and ?d = "\<lambda>x. real (snd x)"
  have kids: "B.kids_ok P ks"
    using B.band_shape_geometry[where btr=budget_trial, OF P(1) inv budget_trial_ok[OF P(1)]] unfolding ks_def by blast
  have L: "0 < real L" using G.L_pos by simp
  have mass: "1 \<le> real (G.vol P)" "log 2 (real (G.vol P)) \<le> real L"
    using G.vol_pos[OF P] G.log_vol_le[OF P] by simp_all
  have d: "1 \<le> real d" using diam by simp
  have ld: "log 2 (real d) \<le> 3*real L" by (rule G.log_d_le[OF _ diam(2)]) (use diam in simp)
  have bounds: "(?v x = 0 \<or> 1 \<le> ?v x) \<and> ?v x \<le> real (G.vol P) \<and> 1 \<le> ?d x \<and> ?d x \<le> real d"
    if "x \<in> set ks" for x
  proof -
    obtain K e where x: "x = (K,e)" by (cases x)
    have K: "K \<subseteq> P" "1 \<le> e" "e \<le> d" using that kids unfolding x by blast+
    have "G.vol K \<le> G.vol P" by (rule G.vol_mono[OF K(1) P(1)])
    then show ?thesis using K G.nat_real_cases[of "G.vol K"] unfolding x by simp
  qed
  have cov: "G.vol P \<le> (\<Sum>x\<leftarrow>ks. G.vol (fst x))" using kids by (simp add: case_prod_unfold)
  have "real (G.vol P) \<le> real (\<Sum>x\<leftarrow>ks. G.vol (fst x))" using cov by (simp only: of_nat_le_iff)
  then have cover: "real (G.vol P) \<le> sum_list (map ?v ks)" by (simp only: real_sum_list)
  have conserve: "(\<Sum>x\<leftarrow>ks. Phi (real L) (?v x) (?d x)) \<le> Phi (real L) (real (G.vol P)) (real d)"
    using kids by (simp add: case_prod_unfold)
  note charge = product_pays_reconstruction[OF L mass d ld bounds cover conserve]
  show "node_credit (G.vol P) d G.vol ks \<le> (143/128)*(F (P,d) - sum_list (map F ks))"
    using charge(1) unfolding F_def case_prod_unfold by simp
  show "12*real L*((\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P)) \<le> F (P,d) - sum_list (map F ks)"
    using charge(2) unfolding F_def case_prod_unfold by simp
qed

theorem residual_local_peel_payment:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "real (B.peel_mass (min B.lw B.hw) P (local_split_plan P)) \<le>
    real B.bG * node_credit (G.vol P) d G.vol (node_kids (budget_shape P))/(6*real L)"
proof -
  let ?node = "budget_shape P" and ?plan = "local_split_plan P"
  let ?C = "node_credit (G.vol P) d G.vol (node_kids ?node)"
  let ?w = "band_width ?node"
  let ?run = "band_collect G.vol P (budget_trial P) (sorted_list_of_set P) P P"
  have kids: "B.kids_ok P (node_kids ?node)"
    using B.band_shape_geometry[where btr=budget_trial, OF P inv budget_trial_ok[OF P]] by blast
  have plan: "deep_plan_ok E c (min B.lt B.ht) P ?plan"
    "pieces ?w (deep_exact P ?plan) = map snd (node_outer ?node)"
    using local_split_plan_post[OF P] by blast+
  have exact: "cut_ok E c (deep_exact P ?plan)" by (rule deep_plan_exact[OF plan(1) subset_refl])
  have mass: "sum_list (map (G.vol \<circ> snd) (node_outer ?node)) = G.vol P + B.peel_mass ?w P ?plan"
    using B.exact_pieces_mass[OF exact, of ?w] P
    by (simp only: plan(2) map_map deep_exact_verts)
  have cast: "(\<Sum>x\<leftarrow>node_outer ?node. real (G.vol (snd x))) - real (G.vol P)
      = real (B.peel_mass ?w P ?plan)"
    using arg_cong[OF mass, of real] by (simp only: real_sum_list of_nat_add comp_def; linarith)
  interpret C: local_division V "(!) mass" L P E c d B.lt
    "\<lambda>U W s. local_of (budget_trial P U W s)" "divider.large_balls P"
    by (rule B.band_collector[OF P budget_trial_ok[OF P]])
  have incl: "P \<inter> P \<subseteq> set (sorted_list_of_set P)" using G.finite_sub[OF P] by simp
  obtain cv where cv: "C.collect (sorted_list_of_set P) P P = Some cv" "C.cover_post P P cv"
    using C.collect_correct[OF subset_refl subset_refl incl] by blast
  have "map_option project_cover ?run = Some cv"
    using band_collect_project[of G.vol P "budget_trial P" "sorted_list_of_set P" P P] cv(1)
    by (simp add: C.collect_def)
  then obtain cover where hit: "?run = Some cover" "project_cover cover = cv" by auto
  have charge: "(\<Sum>x\<leftarrow>node_outer ?node. real (G.vol (snd x))) - real (G.vol P) \<le> real B.bG*?C/(6*real L)
    \<and> min B.lw B.hw \<le> ?w"
  proof (cases cover)
    case (Band_Center u)
    have "cv = Heavy_Center u" using hit(2) unfolding Band_Center by simp
    then have u: "u \<in> P" using cv(2) by simp
    have node: "?node = B.band_heavy_node P u" by (simp add: B.band_shape_def hit(1) Band_Center)
    show ?thesis using B.residual_heavy_payment[OF P u kids[unfolded node]]
      unfolding node by (simp add: B.band_heavy_node_def Let_def)
  next
    case (Band_Side out xs R)
    have run: "?run = Some (Band_Side out xs R)" using hit(1) unfolding Band_Side .
    show ?thesis using B.residual_light_payment(1)[OF P run budget_trial_ok[OF P] budget_trial_thin[OF P]]
      by (simp add: B.band_shape_def run)
  qed
  have narrow: "min B.lw B.hw \<le> ?w" using charge by blast
  have smaller: "real (B.peel_mass (min B.lw B.hw) P ?plan) \<le> real (B.peel_mass ?w P ?plan)"
    using B.peel_mass_mono[OF subset_refl P narrow, of ?plan] by (simp only: of_nat_le_iff)
  show ?thesis by (rule order_trans[OF smaller]) (use charge in \<open>simp only: cast; blast\<close>)
qed

theorem residual_plan_payment:
  fixes F :: "nat set \<times> nat \<Rightarrow> real" and v :: "nat set \<times> nat \<Rightarrow> real"
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  defines "F \<equiv> \<lambda>(K,e). reconstruction_price (real L) (real (G.vol K)) (real e)"
    and "v \<equiv> \<lambda>x. real (G.vol (fst x))"
    and "w \<equiv> min B.lw B.hw"
    and "cG \<equiv> (143/128)*(real B.bG/(6*real L))"
  shows "real (B.peel_mass w P (residual_plan X depth_bits k P)) \<le>
      cG*(F (P,d) - sum_list (map F (deep_children P (residual_plan X depth_bits k P)))) \<and>
    12*real L*(sum_list (map v (deep_children P (residual_plan X depth_bits k P))) - v (P,d)) \<le>
      F (P,d) - sum_list (map F (deep_children P (residual_plan X depth_bits k P)))"
  using P inv
proof (induction k arbitrary: P)
  case 0
  show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "2^depth_bits*G.vol P \<le> G.vol X")
    case True
    then show ?thesis by simp
  next
    case False
    let ?local = "local_split_plan P" and ?ks = "node_kids (budget_shape P)"
    let ?refine = "\<lambda>K e. if e < d then Deep_Leaf e else residual_plan X depth_bits k K"
    let ?piece = "\<lambda>x. deep_children (fst x) (?refine (fst x) (snd x))"
    let ?z = "\<lambda>x. real (B.peel_mass w (fst x) (?refine (fst x) (snd x)))"
    let ?tree = "graft_deep ?refine P ?local"
    let ?child = "\<lambda>f x. sum_list (map f (?piece x))"
    let ?sum = "\<lambda>f. sum_list (map f ?ks)"
    let ?drop = "\<lambda>x. F x - ?child F x"
    let ?p = "F (P,d) - ?sum F"
    have nonempty: "P \<noteq> {}" using False by (auto simp: G.vol_def)
    have plan: "deep_children P ?local = ?ks" using local_split_plan_post[OF Suc.prems(1)] by blast
    have kids: "B.kids_ok P ?ks"
      using B.band_shape_geometry[where btr=budget_trial, OF Suc.prems budget_trial_ok[OF Suc.prems(1)]] by blast
    have each: "?z x \<le> cG*?drop x \<and> 12*real L*(?child v x-v x) \<le> ?drop x"
      if "x \<in> set ?ks" for x
    proof -
      obtain K e where x: "x=(K,e)" by (cases x)
      have data: "K \<subseteq> V" "e \<le> d" "call_inv E c K e"
        using that kids Suc.prems(1) unfolding x by force+
      show ?thesis
      proof (cases "e < d")
        case True
        then show ?thesis by (simp add: x)
      next
        case False
        then have "e = d" using data(2) by simp
        then show ?thesis using Suc.IH[OF data(1)] data(3) by (simp add: x)
      qed
    qed
    have drop: "node_credit (G.vol P) d G.vol ?ks \<le> (143/128)*?p"
      "12*real L*(?sum v-v (P,d)) \<le> ?p"
      using residual_split_price[OF Suc.prems(1) nonempty Suc.prems(2)]
      unfolding F_def v_def by auto
    have local_Z: "real (B.peel_mass w P ?local) \<le> cG*?p"
    proof -
      have "real (B.peel_mass w P ?local) \<le> real B.bG*node_credit (G.vol P) d G.vol ?ks/(6*real L)"
        unfolding w_def by (rule residual_local_peel_payment[OF Suc.prems])
      also have "\<dots> \<le> real B.bG*((143/128)*?p)/(6*real L)"
        by (intro divide_right_mono mult_left_mono drop) simp_all
      also have "\<dots> = cG*?p" by (simp add: cG_def mult_ac)
      finally show ?thesis .
    qed
    have concatenated: "sum_list (map f (concat (map g xs))) = (\<Sum>x\<leftarrow>xs. sum_list (map f (g x)))" for f g xs
      by (induction xs) simp_all
    have total: "sum_list (map f (deep_children P ?tree)) = ?sum (?child f)" for f
      by (simp only: graft_deep_children plan case_prod_unfold concatenated)
    have z_max: "real (B.peel_mass w P ?tree) \<le> real (B.peel_mass w P ?local)+?sum ?z"
    proof -
      have "B.peel_mass w P ?tree \<le> B.peel_mass w P ?local +
          (\<Sum>(K,e)\<leftarrow>?ks. B.peel_mass w K (?refine K e))"
        using B.graft_peel_mass[OF subset_refl Suc.prems(1), of w ?refine ?local] unfolding plan .
      then show ?thesis by (simp only: case_prod_unfold of_nat_add[symmetric] real_sum_list[symmetric] of_nat_le_iff)
    qed
    have Z: "?sum ?z \<le> cG*(?sum F - ?sum (?child F))"
    proof -
      have "?sum ?z \<le> (\<Sum>x\<leftarrow>?ks. cG*?drop x)" by (rule sum_list_mono) (use each in blast)
      then show ?thesis by (simp only: sum_list_const_mult sum_list_subtractf)
    qed
    have excess: "12*real L*(?sum (?child v)-?sum v) \<le> ?sum F - ?sum (?child F)"
    proof -
      have "(\<Sum>x\<leftarrow>?ks. 12*real L*(?child v x-v x)) \<le> ?sum ?drop"
        by (rule sum_list_mono) (use each in blast)
      then show ?thesis by (simp only: sum_list_const_mult sum_list_subtractf)
    qed
    show ?thesis using False unfolding flat_division.simps if_not_P[OF False] total
      by (intro conjI; use z_max local_Z Z drop(2) excess in \<open>simp only: right_diff_distrib; linarith\<close>)
  qed
qed

theorem residual_frontier_payment:
  fixes depth_bits k :: nat and ks :: "(nat set \<times> nat) list"
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and inv: "call_inv E c P d"
  defines "ks \<equiv> deep_children P (residual_plan X depth_bits k P)"
    and "C \<equiv> node_credit (G.vol X) d G.vol ks"
  shows "real (B.peel_mass (min B.lw B.hw) P (residual_plan X depth_bits k P)) \<le> real B.bG*C/(4*real L)"
    "(\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P) \<le> C/(9*real L)"
proof -
  let ?v = "\<lambda>x. real (G.vol (fst x))" and ?d = "\<lambda>x. real (snd x)"
  let ?f = "\<lambda>x. reconstruction_price (real L) (?v x) (?d x)"
  let ?cr = "\<lambda>x. size_diameter_credit (real (G.vol X)) (real d) (?v x) (?d x)"
  let ?ys = "filter (\<lambda>x. G.vol (fst x) \<noteq> 0) ks"
  let ?drop = "?f (P,d)-sum_list (map ?f ks)"
  have L: "0 < real L" using G.L_pos by simp
  have PV: "P \<subseteq> V" by (rule subset_trans[OF P X])
  have sub: "A \<subseteq> P" "1 \<le> e" "e \<le> d" if "(A,e) \<in> set ks" for A e
    using residual_plan_post[OF PV inv, where X=X and depth_bits=depth_bits and k=k] that unfolding ks_def by blast+
  have ref: "padded_refinement E c (min B.lt B.ht) P (map fst ks)"
    using residual_plan_post[OF PV inv, where X=X and depth_bits=depth_bits and k=k] unfolding ks_def
    by (blast intro: deep_plan_padded)
  have cover: "real (G.vol P) \<le> sum_list (map ?v ks)"
  proof -
    have "G.vol P \<le> sum_list (map G.vol (map fst ks))" by (rule divider.padded_mass[OF ref PV])
    then have "real (G.vol P) \<le> real (sum_list (map G.vol (map fst ks)))" by (simp only: of_nat_le_iff)
    then show ?thesis by (simp only: map_map real_sum_list comp_def)
  qed
  have eq: "sum_list (map ?v ?ys) = sum_list (map ?v ks)"
    "sum_list (map ?f ?ys) = sum_list (map ?f ks)" "sum_list (map ?cr ?ys) = C"
    unfolding C_def case_prod_unfold
    by (intro sum_list_map_filter; simp add: reconstruction_price_def Phi_def size_diameter_credit_def)+
  have nonneg: "0 \<le> C"
  proof -
    have each: "0 \<le> ?cr x" if "x \<in> set ks" for x
    proof -
      obtain A e where x: "x = (A,e)" by (cases x)
      note bounds = sub[OF that[unfolded x]]
      have le: "G.vol A \<le> G.vol X" by (rule G.vol_mono[OF subset_trans[OF bounds(1) P] X])
      show ?thesis
      proof (cases "G.vol A = 0")
        case True
        then show ?thesis by (simp add: x size_diameter_credit_def)
      next
        case False
        have "log 2 (?v x) \<le> log 2 (real (G.vol X))" using False le unfolding x by simp
        moreover have "log 2 (?d x) \<le> log 2 (real d)" using bounds by (simp add: x)
        ultimately show ?thesis by (auto simp: size_diameter_credit_def intro!: mult_nonneg_nonneg)
      qed
    qed
    show ?thesis unfolding C_def case_prod_unfold by (rule sum_list_nonneg) (use each in auto)
  qed
  have detail: "?drop \<le> (13/12)*C"
  proof (cases "P = {}")
    case True
    have "residual_plan X depth_bits k P = Deep_Leaf d" using True by (cases k) (simp_all add: G.vol_def)
    then show ?thesis using nonneg unfolding ks_def by simp
  next
    case False
    have root: "1 \<le> ?v (P,d)" "?v (P,d) \<le> real (G.vol X)" "1 \<le> real d" "log 2 (real d) \<le> 3*real L"
      using G.vol_pos[OF PV False] G.vol_mono[OF P X] diam G.log_d_le[OF _ diam(2)] by simp_all
    have leaf: "1 \<le> ?v x \<and> ?v x \<le> ?v (P,d) \<and> log 2 (?v x) \<le> real L \<and> 1 \<le> ?d x \<and> ?d x \<le> real d"
      if "x \<in> set ?ys" for x
    proof -
      obtain A e where x: "x = (A,e)" by (cases x)
      have child: "(A,e) \<in> set ks" "A \<noteq> {}" using that by (auto simp: x G.vol_def)
      note bounds = sub[OF child(1)]
      have AV: "A \<subseteq> V" by (rule subset_trans[OF bounds(1) PV])
      show ?thesis using G.vol_pos[OF AV child(2)] G.vol_mono[OF bounds(1) PV]
        G.log_vol_le[OF AV child(2)] bounds by (simp add: x)
    qed
    have cover': "?v (P,d) \<le> sum_list (map ?v ?ys)" using cover unfolding eq(1) by simp
    have "reconstruction_price (real L) (?v (P,d)) (real d)-sum_list (map ?f ?ys)
        \<le> (13/12)*sum_list (map ?cr ?ys)"
    proof (rule deep_price_drop[where mass="?v" and diam="?d" and ls="?ys", OF L root _ cover'])
      fix i assume "i \<in> set ?ys"
      then show "1 \<le> ?v i \<and> ?v i \<le> ?v (P,d) \<and> log 2 (?v i) \<le> real L \<and> 1 \<le> ?d i \<and> ?d i \<le> real d"
        by (rule leaf)
    qed
    then show ?thesis unfolding eq(2,3) by (simp only: snd_conv)
  qed
  note pay = residual_plan_payment[where X=X and depth_bits=depth_bits and k=k, OF PV inv]
  have Z: "real (B.peel_mass (min B.lw B.hw) P (residual_plan X depth_bits k P)) \<le>
      ((143/128)*(real B.bG/(6*real L)))*?drop"
    and Y: "12*real L*(sum_list (map ?v ks)-?v (P,d)) \<le> ?drop"
    using pay unfolding ks_def by (simp_all only: case_prod_unfold)
  have z: "0 \<le> (143/128)*(real B.bG/(6*real L))" by simp
  have "real (B.peel_mass (min B.lw B.hw) P (residual_plan X depth_bits k P)) \<le>
    ((143/128)*(real B.bG/(6*real L)))*((13/12)*C)"
    by (rule order_trans[OF Z mult_left_mono[OF detail z]])
  also have "\<dots> \<le> real B.bG*C/(4*real L)"
  proof -
    let ?z = "real B.bG*C/real L"
    have eq: "((143/128)*(real B.bG/(6*real L)))*((13/12)*C) = (1859/9216)*?z"
      using L by (simp add: field_simps; algebra)
    have rhs: "real B.bG*C/(4*real L) = (1/4)*?z" using L by (simp add: field_simps; algebra)
    show ?thesis unfolding eq rhs by (rule mult_right_mono) (use nonneg in simp_all)
  qed
  finally show "real (B.peel_mass (min B.lw B.hw) P (residual_plan X depth_bits k P)) \<le> real B.bG*C/(4*real L)" .
  have L12: "0 < 12*real L" using L by simp
  have "(\<Sum>x\<leftarrow>ks. ?v x) - real (G.vol P) \<le> ((13/12)*C)/(12*real L)"
    unfolding pos_le_divide_eq[OF L12] using order_trans[OF Y detail] by (simp only: fst_conv mult.commute)
  also have "\<dots> \<le> C/(9*real L)"
  proof -
    have eq: "((13/12)*C)/(12*real L) = (13/144)*(C/real L)"
      using L by (simp add: field_simps; algebra)
    have rhs: "C/(9*real L) = (1/9)*(C/real L)" using L by (simp add: field_simps; algebra)
    show ?thesis unfolding eq rhs by (rule mult_right_mono) (use nonneg in simp_all)
  qed
  finally show "(\<Sum>x\<leftarrow>ks. ?v x) - real (G.vol P) \<le> C/(9*real L)" .
qed

lemma residual_frontier_mass_credit:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and P: "P \<subseteq> X"
    and success: "computed_division X depth_bits P = Inr frontier_pieces"
  shows "real depth_bits*real (G.vol P) \<le>
    node_credit (G.vol X) d G.vol (node_kids (residual_band_node X depth_bits P))"
proof -
  let ?ks = "node_kids (residual_band_node X depth_bits P)"
  let ?v = "\<lambda>x. real (G.vol (fst x))" and ?d = "\<lambda>x. real (snd x)"
  have PV: "P \<subseteq> V" by (rule subset_trans[OF P X])
  have call: "call_inv E c P d" by (rule call_inv_mono[OF inv P G.finite_sub[OF X] order_refl])
  have data: "B \<subseteq> P" "1 \<le> e" "e \<le> d" "2^depth_bits*G.vol B \<le> G.vol X"
    if "(B,e) \<in> set ?ks" for B e
    using residual_band_node_requests[OF X inv P success] that by auto
  have small: "2^depth_bits*?v x \<le> real (G.vol X)" if "x \<in> set ?ks" for x
  proof -
    obtain B e where x: "x = (B,e)" by (cases x)
    have "real ((2::nat)^depth_bits*G.vol B) \<le> real (G.vol X)"
      using data(4)[OF that[unfolded x]] by (simp only: of_nat_le_iff)
    then show ?thesis unfolding x by simp
  qed
  have bounds: "(?v x=0 \<or> 1 \<le> ?v x) \<and> 1 \<le> ?d x \<and> ?d x \<le> real d"
    if "x \<in> set ?ks" for x
  proof -
    obtain B e where x: "x = (B,e)" by (cases x)
    show ?thesis using data(2,3)[OF that[unfolded x]] G.nat_real_cases[of "G.vol B"] unfolding x by simp
  qed
  note law = residual_band_node_lawful[OF PV call, where X=X and depth_bits=depth_bits]
  have ref: "padded_refinement E c (pad_width (residual_band_node X depth_bits P)) P (map fst ?ks)"
    using law by (cases "residual_band_node X depth_bits P") (simp add: band_lawful_def)
  have "real (G.vol P) \<le> real (sum_list (map G.vol (map fst ?ks)))"
    using divider.padded_mass[OF ref PV] by (simp only: of_nat_le_iff)
  then have cover: "real (G.vol P) \<le> sum_list (map ?v ?ks)" by (simp only: map_map real_sum_list comp_def)
  show ?thesis unfolding case_prod_unfold
    by (rule deep_frontier_credit[where ls="?ks" and mass="?v" and diam="?d"], rule small, assumption,
        rule bounds, assumption, rule cover)
qed

theorem residual_band_bill:
  fixes depth_bits :: nat and nd :: band_node
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and inv: "call_inv E c P d"
  defines "nd \<equiv> residual_band_node X depth_bits P"
    and "C \<equiv> node_credit (G.vol X) d G.vol (node_kids nd)"
  shows "real (merge_bill G.vol nd) \<le>
    real (Suc (inner_limit nd))*(2*(real B.bG*C/(4*real L))+C/(9*real L)) +
    real (Suc (outer_limit nd))*(2*real (G.vol P)+real B.bG*C/(4*real L))"
proof -
  let ?plan = "residual_plan X depth_bits (8*depth_bits) P"
  let ?w = "min B.lw B.hw"
  have PV: "P \<subseteq> V" by (rule subset_trans[OF P X])
  have plan: "deep_plan_ok E c (min B.lt B.ht) P ?plan"
    using residual_plan_post[OF PV inv, where X=X and depth_bits=depth_bits and k="8*depth_bits"] by blast
  have kids: "node_kids nd = deep_children P ?plan" by (simp add: nd_def residual_band_node_def deep_band_node_def)
  note pays = residual_frontier_payment[where X=X and depth_bits=depth_bits and k="8*depth_bits", OF X P inv]
  have peel: "real (B.peel_mass ?w P ?plan) \<le> real B.bG*C/(4*real L)"
    and pad: "(\<Sum>x\<leftarrow>deep_children P ?plan. real (G.vol (fst x)))-real (G.vol P) \<le> C/(9*real L)"
    using pays unfolding C_def kids by simp_all
  have inner: "inner_limit nd = 128 * (max B.bS B.hS)" and outer: "outer_limit nd = 512 * (max B.bN B.bH)"
    by (simp_all add: nd_def residual_band_node_def deep_band_node_def)
  show ?thesis
    apply (subst inner, subst outer)
    unfolding nd_def residual_band_node_def by (rule B.deep_merge_bill_real_bound[OF PV plan peel pad])
qed

theorem residual_band_conservation:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "(\<Sum>(K,e)\<leftarrow>node_kids (residual_band_node X depth_bits P). Phi L (G.vol K) e) \<le> Phi L (G.vol P) d"
proof -
  let ?ks = "deep_children P (residual_plan X depth_bits (8*depth_bits) P)"
  let ?v = "\<lambda>x. real (G.vol (fst x))"
  let ?phi = "\<lambda>x. Phi (real L) (?v x) (real (snd x))"
  let ?price = "\<lambda>x. reconstruction_price (real L) (?v x) (real (snd x))"
  have kids: "node_kids (residual_band_node X depth_bits P) = ?ks"
    by (simp add: residual_band_node_def deep_band_node_def)
  have credit: "12*real L*(sum_list (map ?v ?ks)-?v (P,d)) \<le>
      ?price (P,d) - sum_list (map ?price ?ks)"
    using residual_plan_payment[where X=X and depth_bits=depth_bits and k="8*depth_bits", OF P inv]
    unfolding case_prod_unfold by blast
  have price: "sum_list (map ?price ?ks) = 12*real L*(sum_list (map ?phi ?ks)-sum_list (map ?v ?ks))"
    unfolding reconstruction_price_def by (simp only: sum_list_subtractf sum_list_const_mult)
  have L: "0 < 12*real L" using G.L_pos by simp
  have "12*real L * (sum_list (map ?phi ?ks)) \<le> 12*real L * Phi L (G.vol P) d"
    using credit[unfolded price] unfolding reconstruction_price_def fst_conv snd_conv right_diff_distrib by linarith
  then show ?thesis unfolding kids case_prod_unfold using L by (simp add: comp_def)
qed

end

end
