section \<open>The two-grid correction on the complete call tree\<close>
theory Grid_Correction
  imports Grid_Rows_Bill
begin

context word_rows
begin

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

text \<open>Reuse the conservation proof for different local charges.
  The leaf bound pays for a completed trial or a band subtree.
  Internal nodes may use any bound proportional to the credit of
  their actual requests, including empty requests before filtering.\<close>

theorem grid_tree_budget:
  fixes work :: "nat call \<Rightarrow> real" and U T :: real
  assumes pos: "0 \<le> U" "0 \<le> T"
    and leaves: "\<And>s. children s = [] \<Longrightarrow>
      work s \<le> T * real grid_tau * real bandL * real (region_mass (piece s))"
    and nodes: "\<And>s. children s \<noteq> [] \<Longrightarrow> piece s \<subseteq> V \<Longrightarrow> piece s \<noteq> {} \<Longrightarrow>
      call_inv edges c (piece s) (dpar s) \<Longrightarrow> 2 \<le> dpar s \<Longrightarrow>
      dpar s \<le> 4*card (piece s) \<Longrightarrow> grid_enabled (piece s) \<Longrightarrow>
      work s \<le> U * real grid_factor *
        node_credit (region_mass (piece s)) (dpar s) region_mass
          (deep_requests (grid_shape_at c (piece s) (dpar s)))"
  shows "Recursion_Cost.tsum work (grid_calls c (Suc (volume+4*N)) V (4*N)) \<le>
    3*(U+T)*real volume*real ((2::nat)^bandb)^12"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  let ?tree = "grid_calls c (Suc (volume+4*N)) V (4*N)"
  let ?L = "real bandL" and ?g = "real grid_factor" and ?t = "real grid_tau"
  let ?mass = "\<lambda>s. real (region_mass (piece s))" and ?diam = "\<lambda>s. real (dpar s)"
  let ?phi = "\<lambda>K k. Phi ?L (real (region_mass K)) (real k)"
  let ?parts = "\<lambda>s. deep_requests (grid_shape_at c (piece s) (dpar s))"
  let ?cs = "\<lambda>s. filter (\<lambda>(K,k). K \<noteq> {}) (?parts s)"
  interpret K: separate_grids bandb by (unfold_locales) (simp add: band_bits_def)
  have L1: "1 \<le> ?L" "0 < ?L" "1*?L \<le> ?L" by (simp_all add: band_levels_def)
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have four: "1 \<le> 4*N" and Vn: "V \<noteq> {}" using npos by auto
  have ok: "piece s \<subseteq> V \<and> piece s \<noteq> {} \<and> 1 \<le> dpar s \<and>
    dpar s \<le> 4*card (piece s) \<and> call_inv edges c (piece s) (dpar s) \<and>
    (children s \<noteq> [] \<longrightarrow> 2 \<le> dpar s \<and> grid_enabled (piece s) \<and>
      map (\<lambda>i. (piece i,dpar i)) (children s) = map (\<lambda>(K,k). (K,min k (4*card K))) (?cs s))"
    if "s \<in> Recursion_Cost.subtrees ?tree" for s
    by (rule grid_calls_ok[where c=c, OF _ subset_refl four inv Vn that]) (rule low)
  have vol: "R.vol = region_mass" by (simp add: R.vol_def[abs_def])
  have shape: "piece s \<subseteq> V" "piece s \<noteq> {}" "call_inv edges c (piece s) (dpar s)"
      "2 \<le> dpar s" "dpar s \<le> 4*card (piece s)" "grid_enabled (piece s)"
    if "s \<in> Recursion_Cost.subtrees ?tree" "children s \<noteq> []" for s
    using ok[OF that(1)] that(2) by blast+
  have request: "map (\<lambda>i. (piece i,dpar i)) (children s) =
        map (\<lambda>(K,k). (K,min k (4*card K))) (?cs s)"
    if here: "s \<in> Recursion_Cost.subtrees ?tree" "children s \<noteq> []" for s
    using ok[OF here(1)] here(2) by blast
  have child: "K \<subseteq> piece s" "1 \<le> k" "k \<le> dpar s"
    if here: "s \<in> Recursion_Cost.subtrees ?tree" "children s \<noteq> []" and hit: "(K,k) \<in> set (?parts s)" for s K k
    using grid_node_facts(2)[OF low shape[OF here]] hit by auto
  have positive_clip: "1 \<le> real (min k (4*card K))"
    if here: "s \<in> Recursion_Cost.subtrees ?tree" "children s \<noteq> []" and hit: "(K,k) \<in> set (?cs s)" for s K k
  proof -
    have in_: "(K,k) \<in> set (?parts s)" and nonempty: "K \<noteq> {}" using hit by auto
    have "K \<subseteq> V" using child(1)[OF here in_] shape(1)[OF here] by blast
    from R.finite_sub[OF this] nonempty have "1 \<le> card K" by (simp add: Suc_le_eq card_gt_0_iff)
    then show ?thesis using child(2)[OF here in_] by simp
  qed
  have bound: "Recursion_Cost.tsum work ?tree \<le> 3*(U*?g+T*?t)*?mass ?tree*?L^2/(1*?L)"
  proof (rule deep_scale_budget[where L="?L" and b=1 and tau="?L" and A="U*?g" and B="T*?t"
      and mass="?mass" and diam="?diam", OF L1(1) zero_less_one L1(2,3)])
    show "0 \<le> U*?g" "0 \<le> T*?t" using pos by simp_all
  next
    fix s assume at: "s \<in> Recursion_Cost.subtrees ?tree"
    have X: "piece s \<subseteq> V" "piece s \<noteq> {}" using ok[OF at] by auto
    have m: "1 \<le> ?mass s" "log 2 (?mass s) \<le> ?L"
      using of_nat_mono[OF R.vol_pos[OF X], where 'a=real] R.log_vol_le[OF X]
      unfolding vol by (simp_all only: of_nat_1)
    have d: "1 \<le> ?diam s" using ok[OF at] by simp
    have card: "card (piece s) \<le> R.vol (piece s)" using R.card_le_vol[OF X(1)] .
    have cap: "dpar s \<le> 4*R.vol (piece s)" using ok[OF at] card by auto
    have cap': "?diam s \<le> 4*?mass s" using of_nat_mono[OF cap, where 'a=real] unfolding vol by simp
    have l4: "log 2 (4::real) = 2" using log_pow_cancel[of "2::real" 2] by simp
    have p: "0 < ?diam s" "0 < 4*?mass s" using m(1) d by linarith+
    have two: "(1::real) < 2" by simp
    have "log 2 (?diam s) \<le> log 2 (4*?mass s)"
      by (rule iffD2[OF log_le_cancel_iff[OF two p] cap'])
    also have "\<dots> = 2 + log 2 (?mass s)" using m by (simp add: log_mult l4)
    also have "\<dots> \<le> 3*?L" using m(2) L1(1) by linarith
    finally show "1 \<le> ?mass s \<and> log 2 (?mass s) \<le> ?L \<and> 1 \<le> ?diam s \<and> log 2 (?diam s) \<le> 3*?L"
      using m d by blast
  next
    fix s i assume at: "s \<in> Recursion_Cost.subtrees ?tree" and mem: "i \<in> set (children s)"
    have ne: "children s \<noteq> []" using mem by auto
    have "(piece i,dpar i) \<in> set (map (\<lambda>i. (piece i,dpar i)) (children s))" using mem by simp
    then obtain K k where i: "(K,k) \<in> set (?parts s)" "piece i = K" "dpar i = min k (4*card K)"
      using ok[OF at] ne by auto
    have "R.vol K \<le> R.vol (piece s)" by (rule R.vol_mono[OF child(1)[OF at ne i(1)] shape(1)[OF at ne]])
    then show "?mass i \<le> ?mass s \<and> ?diam i \<le> ?diam s"
      using child(3)[OF at ne i(1)] unfolding vol i(2,3) by (simp del: of_nat_sum)
  next
    fix s assume at: "s \<in> Recursion_Cost.subtrees ?tree" and ne: "children s \<noteq> []"
    have "?mass s \<le> (\<Sum>(K,k)\<leftarrow>?parts s. real (region_mass K))"
      using of_nat_mono[OF grid_node_facts(3)[OF low shape[OF at ne]], where 'a=real]
      by (simp only: case_prod_unfold real_sum_list map_map comp_def)
    also have "\<dots> = (\<Sum>(K,k)\<leftarrow>?cs s. real (region_mass K))"
      by (rule Band_Bill.sum_list_filter_zero[symmetric]) auto
    also have "\<dots> = sum_list (map ?mass (children s))"
      using arg_cong[OF request[OF at ne, symmetric], where f="\<lambda>xs. sum_list (map (\<lambda>(K,k). real (region_mass K)) xs)"]
      by (simp only: map_map comp_def case_prod_unfold prod.sel)
    finally show "?mass s \<le> sum_list (map ?mass (children s))" .
  next
    fix s assume at: "s \<in> Recursion_Cost.subtrees ?tree" and ne: "children s \<noteq> []"
    have "(\<Sum>i\<leftarrow>children s. Phi ?L (?mass i) (?diam i)) = (\<Sum>(K,k)\<leftarrow>?cs s. ?phi K (min k (4*card K)))"
      using arg_cong[OF request[OF at ne], where f="\<lambda>xs. sum_list (map (\<lambda>(K,k). ?phi K k) xs)"]
      by (simp only: map_map comp_def case_prod_unfold prod.sel)
    also have "\<dots> \<le> (\<Sum>(K,k)\<leftarrow>?cs s. ?phi K k)"
    proof (rule sum_list_mono, clarify)
      fix K k assume hit: "(K,k) \<in> set (?cs s)"
      have inc: "(K,k) \<in> set (?parts s)" and nonempty: "K \<noteq> {}" using hit by auto
      have sub: "K \<subseteq> V" using child(1)[OF at ne inc] shape(1)[OF at ne] by blast
      have pp: "1 \<le> real (region_mass K)" using of_nat_mono[OF R.vol_pos[OF sub nonempty], where 'a=real]
        unfolding vol by (simp only: of_nat_1)
      have clip: "real (min k (4*card K)) \<le> real k" by simp
      have lp: "0 < ?L" using L1(1) by simp
      have mclass: "real (region_mass K) = 0 \<or> 1 \<le> real (region_mass K)" using pp by simp
      show "?phi K (min k (4*card K)) \<le> ?phi K k"
        using Phi_le[OF lp mclass order_refl positive_clip[OF at ne hit] clip] by (simp only: Phi_def)
    qed
    also have "\<dots> = (\<Sum>(K,k)\<leftarrow>?parts s. ?phi K k)"
      by (rule Band_Bill.sum_list_filter_zero) (auto simp: Phi_def)
    also have "\<dots> \<le> Phi ?L (?mass s) (?diam s)" by (rule grid_node_facts(4)[OF low shape[OF at ne]])
    finally show "(\<Sum>i\<leftarrow>children s. Phi ?L (?mass i) (?diam i)) \<le> Phi ?L (?mass s) (?diam s)" .
  next
    fix s :: "nat call" assume leaf: "children s = []"
    show "work s \<le> T*?t*?L*?mass s" by (rule leaves[OF leaf])
  next
    fix s assume at: "s \<in> Recursion_Cost.subtrees ?tree" and ne: "children s \<noteq> []"
    let ?credit = "\<lambda>K k. size_diameter_credit (?mass s) (?diam s) (real (region_mass K)) (real k)"
    have "node_credit (region_mass (piece s)) (dpar s) region_mass (?parts s) = (\<Sum>(K,k)\<leftarrow>?cs s. ?credit K k)"
      by (rule Band_Bill.sum_list_filter_zero[symmetric]) (auto simp: size_diameter_credit_def)
    also have "\<dots> \<le> (\<Sum>(K,k)\<leftarrow>?cs s. ?credit K (min k (4*card K)))"
    proof (rule sum_list_mono, clarify)
      fix K k assume hit: "(K,k) \<in> set (?cs s)"
      show "?credit K k \<le> ?credit K (min k (4*card K))"
        by (rule credit_anti[OF _ positive_clip[OF at ne hit]]) (simp_all del: of_nat_sum)
    qed
    also have "\<dots> = (\<Sum>i\<leftarrow>children s. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i))"
      using arg_cong[OF request[OF at ne, symmetric], where f="\<lambda>xs. sum_list (map (\<lambda>(K,k). ?credit K k) xs)"]
      by (simp only: map_map comp_def case_prod_unfold prod.sel)
    finally have cr: "node_credit (region_mass (piece s)) (dpar s) region_mass (?parts s) \<le>
        (\<Sum>i\<leftarrow>children s. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i))" .
    have coeff: "U*?g*?L/(1*?L) = U*?g" using L1(2) by simp
    show "work s \<le> U*?g*?L/(1*?L)*(\<Sum>i\<leftarrow>children s. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i))"
      unfolding coeff by (rule order_trans[OF nodes[OF ne shape[OF at ne]] mult_left_mono[OF cr]])
        (intro mult_nonneg_nonneg pos; simp)
  qed
  have price: "3*(U*?g+T*?t)*?mass ?tree*?L^2/(1*?L) = 3*(U*?g+T*?t)*real volume*?L"
    using L1(2) by (simp add: grid_calls_top power2_eq_square mult.assoc)
  have small: "?t \<le> ?g" using K.depth(1) by (simp only: of_nat_le_iff; arith)
  have "3*(U*?g+T*?t)*real volume*?L \<le> 3*(U*?g+T*?g)*real volume*?L"
    by (intro mult_left_mono mult_right_mono add_mono pos small order_refl; simp del: of_nat_sum)
  also have "\<dots> = 3*(U+T)*real volume*real ((2::nat)^bandb)^12"
  proof -
    have eq: "real ((2::nat)^bandb)^12 = ?g * ?L" by (simp add: band_levels_def power_add[symmetric])
    show ?thesis unfolding eq by algebra
  qed
  finally show ?thesis using bound[unfolded price] by (rule order_trans[rotated])
qed

theorem grid_correction_bill:
  shows "Recursion_Cost.tsum (grid_call_work c) (grid_calls c (Suc (volume+4*N)) V (4*N)) \<le>
    3*(25283682*real bandb+7*2^25)*real volume*real ((2::nat)^bandb)^12"
proof (rule grid_tree_budget[where U="25283682*real bandb" and T="7*2^25"])
  show "0 \<le> 25283682*real bandb" "0 \<le> (7*2^25::real)" by simp_all
next
  fix s :: "nat call" assume leaf: "children s = []"
  let ?L = "real bandL" and ?m = "real (region_mass (piece s))"
  have L1: "1 \<le> ?L" by (simp add: band_levels_def)
  have tp: "1 \<le> real grid_tau" by simp
  have "(17::real) \<le> 7*2^25*real grid_tau" by (rule order_trans[OF _ mult_left_mono[OF tp]]) simp_all
  also have "\<dots> \<le> (7*2^25)*real grid_tau*?L"
    using mult_left_mono[OF L1, of "7*2^25*real grid_tau"] by simp
  finally have "17*?m \<le> (7*2^25)*real grid_tau*?L*?m" by (rule mult_right_mono) (simp del: of_nat_sum)
  then show "grid_call_work c s \<le> 7*2^25*real grid_tau*?L*?m"
    unfolding grid_call_work_def using leaf by (cases "grid_enabled (piece s)") (simp_all del: of_nat_sum)
next
  fix s :: "nat call" assume ne: "children s \<noteq> []"
  show "piece s \<subseteq> V \<Longrightarrow> piece s \<noteq> {} \<Longrightarrow> call_inv edges c (piece s) (dpar s) \<Longrightarrow>
      2 \<le> dpar s \<Longrightarrow> dpar s \<le> 4*card (piece s) \<Longrightarrow> grid_enabled (piece s) \<Longrightarrow>
      grid_call_work c s \<le> 25283682*real bandb*real grid_factor *
        node_credit (region_mass (piece s)) (dpar s) region_mass
          (deep_requests (grid_shape_at c (piece s) (dpar s)))"
    unfolding grid_call_work_def if_P[OF ne] by (rule grid_node_facts(1)[OF low], assumption+)
qed

end

end

end
