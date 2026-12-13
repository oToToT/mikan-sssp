section \<open>Integer budgets shared by the recursion and the machine\<close>
theory Region_Clock
  imports "Mikan_Batch_Total.Grid_Input"
begin

text \<open>Budgets are proof parameters. The generated solver does not
  evaluate the tree sum or a logarithm. The constant allowance pays
  for entering even an empty request. A parent pays for all of its
  slots, including requests filtered out of the mathematical tree.\<close>

definition region_funds :: "real \<Rightarrow> nat" where
  "region_funds x = nat \<lfloor>x\<rfloor>"

abbreviation "clock_unit \<equiv> (1000000000::nat)"
abbreviation "clock_entry \<equiv> (64::nat)"
abbreviation "region_allow x \<equiv> clock_unit * region_funds x + clock_entry"

lemma region_funds_ge: "real n \<le> x \<Longrightarrow> n \<le> region_funds x"
proof -
  assume p: "real n \<le> x"
  have "int n \<le> \<lfloor>x\<rfloor>" using floor_mono[OF p] by simp
  then show ?thesis using nat_mono unfolding region_funds_def by fastforce
qed

lemma region_funds_le: "0 \<le> x \<Longrightarrow> real (region_funds x) \<le> x"
  unfolding region_funds_def by simp

lemma region_funds_sum:
  assumes nn: "\<And>z. z\<in>set xs \<Longrightarrow> 0 \<le> f z"
  shows "real (sum_list (map (\<lambda>z. region_funds (f z)) xs)) \<le> sum_list (map f xs)"
  using nn by (induction xs) (auto intro: add_mono region_funds_le)

lemma region_allow_sum:
  "sum_list (map (\<lambda>z. region_allow (f z)) xs) =
    clock_unit * sum_list (map (\<lambda>z. region_funds (f z)) xs) + clock_entry * length xs"
  by (induction xs) (simp_all only: list.map sum_list.Cons sum_list.Nil list.size
      mult_Suc_right distrib_left mult_zero_right add_0_left add_ac)

lemma region_pay:
  fixes local cost :: nat
  assumes nn: "\<And>z. z\<in>set xs \<Longrightarrow> 0 \<le> f z"
    and add: "real local + sum_list (map f xs) \<le> available"
    and work: "cost + clock_entry * length xs \<le> clock_unit * local"
  shows "cost + sum_list (map (\<lambda>z. region_allow (f z)) xs) + clock_entry \<le> region_allow available"
proof -
  have pay: "local + sum_list (map (\<lambda>z. region_funds (f z)) xs) \<le> region_funds available"
    by (rule region_funds_ge, unfold of_nat_add, rule order_trans[OF _ add],
        rule add_left_mono[OF region_funds_sum], rule nn, assumption)
  note credit = mult_le_mono2[OF pay, of clock_unit, unfolded distrib_left]
  show ?thesis unfolding region_allow_sum using work credit by linarith
qed

lemma region_sum_visible:
  assumes empty: "\<And>x. \<not>P x \<Longrightarrow> f x = (0::real)"
  shows "sum_list (map f (filter P xs)) = sum_list (map f xs)"
  using empty by (induction xs) (auto split: if_splits)

lemma region_sum_nonneg:
  assumes nn: "\<And>s. 0 \<le> f s"
  shows "0 \<le> Recursion_Cost.tsum f s"
  by (induction s) (auto simp: Recursion_Cost.tsum.simps intro!: add_nonneg_nonneg sum_list_nonneg nn)

context word_rows
begin

abbreviation "grid_sum c k X inc \<equiv> Recursion_Cost.tsum (grid_call_work c) (grid_calls c k X inc)"
abbreviation "small_sum c k X inc \<equiv> Recursion_Cost.tsum (small_work c) (small_calls c k X inc)"

definition region_amount where
  "region_amount c k X inc = (if grid_enabled X then grid_sum c k X inc else small_sum c k X inc)"

abbreviation "region_price c k X inc \<equiv> region_allow (region_amount c k X inc)"
abbreviation "price_at c k z \<equiv> region_price c k (fst z) (snd z)"
abbreviation "amount_at c k z \<equiv> region_amount c k (fst z) (snd z)"

lemma small_sum_nn: "0 \<le> small_sum c k X inc"
  by (rule region_sum_nonneg) (simp add: region_work_def del: of_nat_sum)

lemma subtrees_nn:
  assumes nn: "\<And>u. u \<in> Recursion_Cost.subtrees t \<Longrightarrow> 0 \<le> f u"
  shows "0 \<le> Recursion_Cost.tsum f t"
  using nn by (induction t) (auto simp: Recursion_Cost.tsum.simps Recursion_Cost.subtrees.simps
     intro!: add_nonneg_nonneg sum_list_nonneg; blast)

lemma grid_empty_amount:
  "grid_sum c k {} e = 0" "region_amount c k {} e = 0"
  by (cases k; simp add: Recursion_Cost.tsum.simps grid_call_work_def grid_enabled_def
        region_amount_def region_work_def Let_def)+

lemma sub_small:
  assumes X: "X \<subseteq> V" and Y: "Y \<subseteq> X" and tiny: "\<not>grid_enabled X"
  shows "\<not>grid_enabled Y"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  have "region_mass Y \<le> region_mass X" using R.vol_mono[OF Y X] by (simp add: R.vol_def)
  then show ?thesis using tiny unfolding grid_enabled_def by arith
qed

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma grid_node_funds:
  assumes X: "X \<subseteq> V" and d: "2 \<le> d" "d \<le> 4*card X"
  shows "real (grid_tau * region_mass X) \<le> grid_node_bill c X d"
proof -
  interpret C: grid_csr V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h" bandb
    by (rule grid_context[OF low X d])
  have vol: "C.G.vol = region_mass" by (simp add: C.G.vol_def[abs_def])
  show ?thesis unfolding grid_node_bill_def C.grid_work_def vol
    by (simp only: of_nat_mult; simp del: of_nat_sum; linarith)
qed

lemma grid_sum_nn:
  assumes X: "X \<subseteq> V" "1 \<le> inc" "call_inv edges c X inc"
  shows "0 \<le> grid_sum c k X inc"
proof (cases "X={}")
  case True then show ?thesis by (simp only: grid_empty_amount order_refl)
next
  case False
  show ?thesis
  proof (rule subtrees_nn)
    fix s assume at: "s \<in> Recursion_Cost.subtrees (grid_calls c k X inc)"
    note ok = grid_calls_ok[OF low X False at]
    show "0 \<le> grid_call_work c s"
    proof (cases "children s=[]")
      case True then show ?thesis by (simp add: grid_call_work_def del: of_nat_sum)
    next
      case False
      have shape: "piece s \<subseteq> V" "2 \<le> dpar s" "dpar s \<le> 4*card (piece s)" using ok False by blast+
      show ?thesis unfolding grid_call_work_def if_P[OF False] by (rule order_trans[OF _ grid_node_funds[OF shape]]) (simp del: of_nat_sum)
    qed
  qed
qed

lemma amount_nn:
  assumes "X \<subseteq> V" "1 \<le> inc" "call_inv edges c X inc"
  shows "0 \<le> region_amount c k X inc"
  unfolding region_amount_def by (simp add: grid_sum_nn[OF assms] small_sum_nn)

lemma amount_grid:
  assumes X: "X \<subseteq> V" "1 \<le> inc" "call_inv edges c X inc"
  shows "region_amount c k X inc \<le> grid_sum c k X inc"
proof (cases "grid_enabled X \<or> X = {}")
  case True then show ?thesis by (auto simp: region_amount_def grid_empty_amount empty_region_call)
next
  case False
  then have off: "\<not>grid_enabled X" "X \<noteq> {}" by auto
  have leaf: "grid_sum c k X inc = (7*2^25)*real grid_tau*real bandL*real (region_mass X)"
    by (cases k) (simp_all add: Recursion_Cost.tsum.simps grid_call_work_def off Let_def del: of_nat_sum)
  show ?thesis unfolding region_amount_def if_not_P[OF off(1)] leaf
    by (rule grid_fallback_bill[OF low off(1) X(1) off(2) X(3,2)])
qed

end
end

context word_rows
begin

definition region_requests where
  "region_requests c X d = (if grid_enabled X then deep_requests (grid_shape_at c X d)
    else node_kids (small_shape_at c X d))"

definition region_charge where
  "region_charge c X d = (if grid_enabled X then grid_node_bill c X d
    else real (small_bill_at c X d) + 17 * real (region_mass X))"

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma clock_requests:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d \<le> 4*card X"
  defines "ks \<equiv> region_requests c X d"
  shows "\<forall>(B,e)\<in>set ks. call_inv edges c B e \<and> B \<subseteq> X \<and> 1 \<le> e \<and>
             region_mass B+e < region_mass X+d"
    "region_mass X \<le> (\<Sum>(B,e)\<leftarrow>ks. region_mass B)"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  show "\<forall>(B,e)\<in>set ks. call_inv edges c B e \<and> B \<subseteq> X \<and> 1 \<le> e \<and>
             region_mass B+e < region_mass X+d"
    unfolding ks_def region_requests_def
    using grid_shape_at_post[OF low X inv d] small_layout[OF low X inv d]
    by (cases "grid_enabled X") (simp_all add: R.vol_def)
  show "region_mass X \<le> (\<Sum>(B,e)\<leftarrow>ks. region_mass B)"
    unfolding ks_def region_requests_def
    using grid_node_facts(3)[OF low X inv d] small_node_facts(2)[OF low X inv d]
    by (cases "grid_enabled X") simp_all
qed

lemma clock_visible:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d \<le> 4*card X"
  shows "filter (\<lambda>(K,e). K \<noteq> {}) (region_requests c X d) \<noteq> []"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  let ?f = "\<lambda>(K,e::nat). real (region_mass K)"
  let ?ks = "region_requests c X d"
  have pos: "1 \<le> (\<Sum>(B,e)\<leftarrow>?ks. region_mass B)"
    by (rule order_trans[OF R.vol_pos[OF X, unfolded R.vol_def] clock_requests(2)[OF X inv d]])
  have vis: "sum_list (map ?f ?ks) = sum_list (map ?f (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
    by (rule sym, rule region_sum_visible) (auto split: prod.splits)
  have eq: "real (\<Sum>(B,e)\<leftarrow>?ks. region_mass B) = sum_list (map ?f ?ks)"
    by (simp only: real_sum_list map_map comp_def, rule arg_cong[where f=sum_list], rule map_cong[OF refl], auto split: prod.splits)
  show ?thesis using pos eq vis by fastforce
qed

lemma clock_split:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d = min inc (4 * card X)" and large: "16 < card X"
    and go: "trial_region N (st True) (to True) (eid True) (costs c)
              (sorted_list_of_set X) = potential_ops.GMore"
  shows "region_charge c X d + sum_list (map (amount_at c k) (region_requests c X d))
    \<le> region_amount c (Suc k) X inc"
proof -
  let ?ks = "region_requests c X d"
  let ?P = "\<lambda>(K,e::nat). K \<noteq> {}"
  let ?fs = "filter ?P ?ks"
  have d4: "d \<le> 4 * card X" by (simp add: d(2))
  have vis: "?fs \<noteq> []" by (rule clock_visible[OF X inv d(1) d4])
  note fact = clock_requests(1)[OF X inv d(1) d4]
  have rem: "sum_list (map (amount_at c k) ?fs) = sum_list (map (amount_at c k) ?ks)"
    by (rule region_sum_visible) (auto simp: grid_empty_amount split: prod.splits)
  have test: "\<not>card X \<le> 16" "\<not>d < 2" using d(1) large by auto
  show ?thesis
  proof (cases "grid_enabled X")
    case True
    let ?g = "\<lambda>z. grid_sum c k (fst z) (snd z)"
    have grid: "deep_requests (grid_shape_at c X d) = ?ks"
      by (simp add: region_requests_def True)
    have decomp: "region_amount c (Suc k) X inc = region_charge c X d + sum_list (map ?g ?fs)"
      unfolding region_amount_def region_charge_def grid_calls.simps(2) Let_def
        d(2)[symmetric] grid
      using True test go X(2) vis by (simp add: Recursion_Cost.tsum.simps grid_call_work_def
          case_prod_beta comp_def del: of_nat_sum)
    have each: "amount_at c k z \<le> ?g z" if m: "z \<in> set ?fs" for z
      proof -
      have zm: "z \<in> set ?ks" using m by simp
      have "call_inv edges c (fst z) (snd z) \<and> fst z \<subseteq> X \<and> 1 \<le> snd z \<and>
            region_mass (fst z) + snd z < region_mass X + d"
        using bspec[OF fact zm] by (cases z) auto
      then show ?thesis using X(1) by (intro amount_grid[OF low]) auto
    qed
    show ?thesis unfolding rem[symmetric] decomp by (rule add_left_mono, rule sum_list_mono[OF each])
  next
    case False
    let ?g = "\<lambda>z. small_sum c k (fst z) (snd z)"
    have small: "node_kids (small_shape_at c X d) = ?ks"
      by (simp add: region_requests_def False)
    have decomp: "region_amount c (Suc k) X inc = region_charge c X d + sum_list (map ?g ?fs)"
      unfolding region_amount_def region_charge_def region_calls.simps(2) Let_def
        d(2)[symmetric] small
      using False test go X(2) vis by (simp add: Recursion_Cost.tsum.simps region_work_def
          case_prod_beta comp_def add_ac del: of_nat_sum)
    have each: "amount_at c k z = ?g z" if m: "z \<in> set ?fs" for z
    proof -
      have "fst z \<subseteq> X" using fact m by (cases z) auto
      then show ?thesis unfolding region_amount_def using sub_small[OF X(1) _ False] by simp
    qed
    show ?thesis unfolding rem[symmetric] decomp by (rule add_left_mono, rule sum_list_mono) (simp only: each order_refl)
  qed
qed

end
end

definition scale_units where
  "scale_units v = (3*(48000000+7*2^25) * v * (grid_rate (band_bits v) * band_levels v))"

abbreviation "scale_time v \<equiv> clock_unit * scale_units v + clock_entry"

lemma scale_units_real: "real (scale_units v) = grid_bill v"
  by (simp only: scale_units_def grid_bill_def of_nat_mult of_nat_add of_nat_power of_nat_numeral)

lemma scale_time_polynomial:
  "scale_time v \<le> (2::nat)^78 * (Suc v)^3"
proof -
  let ?L = "band_levels v"
  have rate: "grid_rate (band_bits v) \<le> ?L"
    unfolding band_levels_def grid_rate_def
    by (rule order_trans[OF min.cobounded1], rule power_increasing) simp_all
  have a: "grid_rate (band_bits v) * ?L \<le> ?L^2"
    unfolding power2_eq_square by (rule mult_le_mono1[OF rate])
  have b: "?L \<le> 256 * Suc v" by (rule order_trans[OF band_levels_le], rule mult_le_mono2, simp add: bits_le)
  have t: "v * (grid_rate (band_bits v) * band_levels v) \<le> Suc v * (256 * Suc v)^2"
    by (intro mult_le_mono order_trans[OF a] power_mono[OF b]) auto
  have u: "Suc v * (256 * Suc v)^2 = 65536 * Suc v ^ 3"
    by (simp only: power_mult_distrib power3_eq_cube power2_eq_square mult_ac; simp add: mult_ac)
  have h: "1 \<le> Suc v ^ 3" by simp
  have calc: "clock_unit * (3 * ((48000000 + 7 * 2 ^ 25) * x)) + clock_entry \<le> 2 ^ 78 * y"
    if "x \<le> 65536 * y" "1 \<le> y" for x y :: nat
    proof -
    have ub: "clock_unit * (3 * ((48000000 + 7 * 2 ^ 25) * x)) + clock_entry \<le>
         clock_unit * (3 * ((48000000 + 7 * 2 ^ 25) * (65536*y))) + clock_entry*y"
      by (rule add_mono, rule mult_le_mono2, rule mult_le_mono2, rule mult_le_mono2, rule that(1))
         (use mult_le_mono2[OF that(2), of clock_entry] in simp)
    show ?thesis by (rule order_trans[OF ub], unfold mult.assoc[symmetric] distrib_right[symmetric],
       rule mult_le_mono1, simp add: power_numeral_even power_numeral_odd)
  qed
  show ?thesis unfolding scale_units_def mult.assoc by (rule calc[OF t[unfolded u mult.assoc] h])
qed

context word_rows
begin

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma clock_root:
  "region_price c (Suc (volume+4*N)) V (4*N) \<le> scale_time volume"
proof -
  have four: "1 \<le> 4*N" using npos by arith
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  let ?k = "Suc (volume+4*N)"
  have le: "real (region_funds (region_amount c ?k V (4*N))) \<le> real (scale_units volume)"
    unfolding scale_units_real
    apply (rule order_trans[OF region_funds_le])
      apply (rule amount_nn[OF low subset_refl four inv], assumption)
      apply (rule order_trans[OF amount_grid[OF low subset_refl four inv]], assumption)
      apply (rule grid_scale_charge_bound[OF low, unfolded grid_scale_charge_def], assumption)
      done
  show ?thesis by (rule add_right_mono, rule mult_le_mono2) (use le in simp)
qed

lemma clock_leaf:
  assumes test: "trial_region N (st True) (to True) (eid True) (costs c)
         (sorted_list_of_set X) \<noteq> potential_ops.GMore \<or> card X \<le> 16 \<or> min inc (4*card X) < 2"
  shows "region_price c (Suc k) X inc = clock_unit * (17 * region_mass X) + clock_entry"
proof -
  have a: "region_amount c (Suc k) X inc = real (17 * region_mass X)"
    unfolding region_amount_def grid_calls.simps(2) region_calls.simps(2) Let_def
    using test by (cases "grid_enabled X") (auto simp: Recursion_Cost.tsum.simps
        region_work_def grid_call_work_def del: of_nat_sum)
  show ?thesis by (simp only: a region_funds_def floor_of_nat nat_int)
qed

lemma clock_pay:
  fixes cost local :: nat
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d = min inc (4 * card X)" and large: "16 < card X"
    and go: "trial_region N (st True) (to True) (eid True) (costs c)
              (sorted_list_of_set X) = potential_ops.GMore"
    and work: "cost + clock_entry * length (region_requests c X d) \<le> clock_unit * local"
    and funds: "real local \<le> region_charge c X d"
  shows "cost + sum_list (map (price_at c k) (region_requests c X d)) + clock_entry
    \<le> region_price c (Suc k) X inc"
proof (rule region_pay[OF _ _ work])
  show "real local + sum_list (map (amount_at c k) (region_requests c X d))
    \<le> region_amount c (Suc k) X inc" by (rule order_trans[OF add_right_mono[OF funds]
                              clock_split[OF low X inv d large go]])
next
  fix z assume z: "z \<in> set (region_requests c X d)"
  have d4: "d \<le> 4 * card X" by (simp add: d(2))
  note fact = clock_requests(1)[OF low X inv d(1) d4]
  have "call_inv edges c (fst z) (snd z) \<and> fst z \<subseteq> X \<and> 1 \<le> snd z \<and>
         region_mass (fst z) + snd z < region_mass X + d"
    using bspec[OF fact z] by (cases z) auto
  then show "0 \<le> amount_at c k z" using X(1) by (intro amount_nn[OF low]) auto
qed

end
end

end
