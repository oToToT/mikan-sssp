section \<open>The work of a deep correction\<close>
theory Deep_Correction_Bill
  imports Deep_Call_Tree Deep_Combined_Accounting
begin

context word_rows
begin

abbreviation "deep_tau \<equiv> ((2::nat)^deep_exponent bandb)"
abbreviation "region_mass \<equiv> sum ((!) masses)"

definition deep_node_bill where
  "deep_node_bill c X d =
     deep_attempt_context.construction_allowance masses bandL N st to eid (costs c) edges c
       (d div 32) d (\<lambda>_ h. h) bandb X (deep_exponent bandb) +
     real (deep_attempt_context.shape_merge_work masses (deep_shape_at c X d)) +
     17*real (region_mass X)"

definition deep_call_work where
  "deep_call_work c s = (if children s \<noteq> [] then deep_node_bill c (piece s) (dpar s)
    else if deep_enabled (piece s) then 17*real (region_mass (piece s))
    else (7*2^25)*real bandL*real (region_mass (piece s)))"

text \<open>For a cost bounded by a constant times the parent mass
  times the ratio of L to the product of b and tau, charge only
  the internal nodes.\<close>

definition deep_loop_work where
  "deep_loop_work F s = (if children s = [] then 0 else
    real F * real (region_mass (piece s)) * real bandL / (real bandb * real deep_tau))"

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma deep_fallback_trace_paid:
  assumes b: "6 \<le> bandb" and small: "\<not> deep_enabled X"
    and X: "X \<subseteq> V" "X \<noteq> {}" and inc: "call_inv edges c X inc" "1 \<le> inc"
  shows "tsum (call_work c) (snd (band_trace c k X inc)) \<le>
    deep_call_work c (Call X (min inc (4*card X)) [])"
proof -
  have actual: "tsum (call_work c) (band_calls c k X inc) \<le> (7*2^25)*real bandL*real (region_mass X)"
    by (rule deep_fallback_bill[where c=c, OF _ b small X inc]) (rule low)
  have eq: "tsum (call_work c) (snd (band_trace c k X inc)) = tsum (call_work c) (band_calls c k X inc)"
    by (rule band_trace_bill[where c=c, OF _ X(1) inc(2,1)]) (rule low)
  show ?thesis unfolding eq deep_call_work_def using actual small by (simp del: of_nat_sum)
qed

lemma deep_node_facts:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inv: "call_inv edges c X d"
    and d: "2 \<le> d" "d \<le> 4*card X" and active: "deep_enabled X"
  defines "ks \<equiv> deep_requests (deep_shape_at c X d)"
  shows "deep_node_bill c X d \<le>
      25317896*real bandL/(real bandb*real deep_tau)*node_credit (region_mass X) d region_mass ks"
    "\<forall>(K,k)\<in>set ks. K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d"
    "region_mass X \<le> (\<Sum>(K,k)\<leftarrow>ks. region_mass K)"
    "(\<Sum>(K,k)\<leftarrow>ks. Phi (real bandL) (real (region_mass K)) (real k)) \<le> Phi (real bandL) (real (region_mass X)) (real d)"
    "real (region_mass X) \<le> 8 * node_credit (region_mass X) d region_mass ks"
proof -
  have "card X \<le> N" using card_mono[OF _ X(1)] by simp
  then have dn: "d \<le> 4*N" using d(2) by linarith
  have csr: "csr_regions V masses bandL N st to eid (costs c) edges c d (\<lambda>_ h. h)"
    by (rule band_search_context[OF low d(1) dn])
  interpret B: band_csr V masses bandL N st to eid "costs c" edges c "d div 32" d "\<lambda>_ h. h" bandb
    by (rule band_csr.intro[OF csr], rule band_csr_axioms.intro)
      (simp_all add: band_levels_def band_bits_def deep_division_grid)
  interpret C: deep_attempt_context V masses bandL N st to eid "costs c" edges c "d div 32" d
       "\<lambda>_ h. h" bandb X "deep_exponent bandb"
    by (rule deep_attempt_context.intro[OF B.band_csr_axioms],
        rule deep_attempt_context_axioms.intro[OF X inv refl])
  note shape = deep_shape_at_def[of c X d]
  have vol: "recursion.vol ((!) masses) = region_mass"
    by (simp add: recursion.vol_def[OF band_recursion, abs_def])
  have b: "6 \<le> bandb" and cut: "((2::nat)^bandb)^4 \<le> recursion.vol ((!) masses) X"
    using active unfolding deep_enabled_def vol by auto
  note exp = deep_exponent_choice[OF b]
  interpret K: deep_parameters bandb "deep_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" deep_tau
    by (rule deep_parameters.intro[OF b exp(1) refl _ refl refl exp(2)]) (rule band_levels_def)
  let ?C = "node_credit (region_mass X) d region_mass ks"
  let ?L = "real bandL" and ?m = "real (region_mass X)" and ?den = "real bandb*real deep_tau"
  have pos: "0 < ?den" using b by simp
  have pay: "?m \<le> 8*?C" by (rule C.constructed_credit_and_conservation(1)[unfolded vol, folded shape ks_def])
  show "?m \<le> 8*?C" by (rule pay)
  have raw: "deep_node_bill c X d \<le> 25317760*?L*?C/?den + 17*?m"
    unfolding deep_node_bill_def
    by (rule add_right_mono[OF C.constructed_call_bound[OF b exp(1,2) cut, unfolded vol, folded shape ks_def]])
  have den: "?den \<le> ?L"
    using of_nat_mono[OF K.deep_grid_budget(2), where 'a=real] by (simp only: of_nat_mult)
  have C: "0 \<le> ?C" using pay by linarith
  have "17*?m \<le> 17*(8*?C)" by (rule mult_left_mono[OF pay]) simp
  also have "\<dots> \<le> (136*?L*?C)/?den"
  proof -
    have "136*?C*?den \<le> 136*?C*?L" by (rule mult_left_mono[OF den]) (use C in simp)
    then show ?thesis by (simp only: pos_le_divide_eq[OF pos] mult_ac)
  qed
  finally have trial: "17*?m \<le> (136*?L*?C)/?den" .
  have "deep_node_bill c X d \<le> 25317760*?L*?C/?den + 136*?L*?C/?den"
    by (rule order_trans[OF raw add_left_mono[OF trial]])
  also have "\<dots> = 25317896*?L/?den*?C"
    by (simp only: add_divide_distrib[symmetric] divide_inverse; algebra)
  finally show "deep_node_bill c X d \<le> 25317896*?L/?den*?C" .
  show "\<forall>(K,k)\<in>set ks. K \<subseteq> X \<and> 1 \<le> k \<and> k \<le> d"
    unfolding ks_def shape using C.constructed_shape_post C.constructed_child_diameter by fastforce
  show "region_mass X \<le> (\<Sum>(K,k)\<leftarrow>ks. region_mass K)"
    by (rule C.constructed_mass_cover[unfolded vol, folded shape ks_def])
  show "(\<Sum>(K,k)\<leftarrow>ks. Phi (real bandL) (real (region_mass K)) (real k)) \<le> Phi (real bandL) (real (region_mass X)) (real d)"
    by (rule C.constructed_credit_and_conservation(2)[unfolded vol, folded shape ks_def])
qed

text \<open>Reuse the conservation proof for different local charges.
  The leaf bound pays for a completed trial or a band subtree.
  Internal nodes may use any bound proportional to the credit of
  their actual requests, including empty requests before filtering.\<close>

theorem deep_tree_budget:
  fixes work :: "nat call \<Rightarrow> real" and U T :: real
  assumes b: "6 \<le> bandb" and pos: "0 \<le> U" "0 \<le> T"
    and leaves: "\<And>s. children s = [] \<Longrightarrow>
      work s \<le> T * real bandL * real (region_mass (piece s))"
    and nodes: "\<And>s. children s \<noteq> [] \<Longrightarrow> piece s \<subseteq> V \<Longrightarrow> piece s \<noteq> {} \<Longrightarrow>
      call_inv edges c (piece s) (dpar s) \<Longrightarrow> 2 \<le> dpar s \<Longrightarrow>
      dpar s \<le> 4*card (piece s) \<Longrightarrow> deep_enabled (piece s) \<Longrightarrow>
      work s \<le> U * real bandL / (real bandb * real deep_tau) *
        node_credit (region_mass (piece s)) (dpar s) region_mass
          (deep_requests (deep_shape_at c (piece s) (dpar s)))"
  shows "tsum work (deep_calls c (Suc (volume+4*N)) V (4*N)) \<le>
    3*(U+T)*real volume*(real bandL)^2/(real bandb*real deep_tau)"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  let ?tree = "deep_calls c (Suc (volume+4*N)) V (4*N)"
  let ?L = "real bandL" and ?b = "real bandb" and ?t = "real deep_tau"
  let ?mass = "\<lambda>s. real (region_mass (piece s))" and ?diam = "\<lambda>s. real (dpar s)"
  let ?phi = "\<lambda>K k. Phi ?L (real (region_mass K)) (real k)"
  let ?parts = "\<lambda>s. deep_requests (deep_shape_at c (piece s) (dpar s))"
  let ?cs = "\<lambda>s. filter (\<lambda>(K,k). K \<noteq> {}) (?parts s)"
  note exp = deep_exponent_choice[OF b]
  interpret K: deep_parameters bandb "deep_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" deep_tau
    by (rule deep_parameters.intro[OF b exp(1) refl _ refl refl exp(2)]) (rule band_levels_def)
  have L1: "1 \<le> ?L" by (simp add: band_levels_def)
  have bp: "0 < ?b" using b by simp
  have bt: "?b*?t \<le> ?L" using of_nat_mono[OF K.deep_grid_budget(2), where 'a=real] by (simp only: of_nat_mult)
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have four: "1 \<le> 4*N" and Vn: "V \<noteq> {}" using npos by auto
  have ok: "piece s \<subseteq> V \<and> piece s \<noteq> {} \<and> 1 \<le> dpar s \<and>
    dpar s \<le> 4*card (piece s) \<and> call_inv edges c (piece s) (dpar s) \<and>
    (children s \<noteq> [] \<longrightarrow> 2 \<le> dpar s \<and> deep_enabled (piece s) \<and>
      map (\<lambda>i. (piece i,dpar i)) (children s) = map (\<lambda>(K,k). (K,min k (4*card K))) (?cs s))"
    if "s \<in> subtrees ?tree" for s
    by (rule deep_calls_ok[where c=c, OF _ subset_refl four inv Vn that]) (rule low)
  have vol: "R.vol = region_mass" by (simp add: R.vol_def[abs_def])
  have shape: "piece s \<subseteq> V" "piece s \<noteq> {}" "call_inv edges c (piece s) (dpar s)"
      "2 \<le> dpar s" "dpar s \<le> 4*card (piece s)" "deep_enabled (piece s)"
    if "s \<in> subtrees ?tree" "children s \<noteq> []" for s
    using ok[OF that(1)] that(2) by blast+
  have request: "map (\<lambda>i. (piece i,dpar i)) (children s) =
        map (\<lambda>(K,k). (K,min k (4*card K))) (?cs s)"
    if here: "s \<in> subtrees ?tree" "children s \<noteq> []" for s
    using ok[OF here(1)] here(2) by blast
  have child: "K \<subseteq> piece s" "1 \<le> k" "k \<le> dpar s"
    if here: "s \<in> subtrees ?tree" "children s \<noteq> []" and hit: "(K,k) \<in> set (?parts s)" for s K k
    using deep_node_facts(2)[OF shape[OF here]] hit by auto
  have positive_clip: "1 \<le> real (min k (4*card K))"
    if here: "s \<in> subtrees ?tree" "children s \<noteq> []" and hit: "(K,k) \<in> set (?cs s)" for s K k
  proof -
    have in_: "(K,k) \<in> set (?parts s)" and nonempty: "K \<noteq> {}" using hit by auto
    have "K \<subseteq> V" using child(1)[OF here in_] shape(1)[OF here] by blast
    from R.finite_sub[OF this] nonempty have "1 \<le> card K" by (simp add: Suc_le_eq card_gt_0_iff)
    then show ?thesis using child(2)[OF here in_] by simp
  qed
  have bound: "tsum work ?tree \<le>
      3*(U+T)*?mass ?tree*?L^2/(?b*?t)"
  proof (rule deep_scale_budget[where L="?L" and b="?b" and tau="?t" and A=U and B=T
      and mass="?mass" and diam="?diam", OF L1 bp _ bt])
    show "0 < ?t" "0 \<le> U" "0 \<le> T" using pos by simp_all
  next
    fix s assume at: "s \<in> subtrees ?tree"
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
    also have "\<dots> \<le> 3*?L" using m(2) L1 by linarith
    finally show "1 \<le> ?mass s \<and> log 2 (?mass s) \<le> ?L \<and> 1 \<le> ?diam s \<and> log 2 (?diam s) \<le> 3*?L"
      using m d by blast
  next
    fix s i assume at: "s \<in> subtrees ?tree" and mem: "i \<in> set (children s)"
    have ne: "children s \<noteq> []" using mem by auto
    have "(piece i,dpar i) \<in> set (map (\<lambda>i. (piece i,dpar i)) (children s))" using mem by simp
    then obtain K k where i: "(K,k) \<in> set (?parts s)" "piece i = K" "dpar i = min k (4*card K)"
      using ok[OF at] ne by auto
    have "R.vol K \<le> R.vol (piece s)" by (rule R.vol_mono[OF child(1)[OF at ne i(1)] shape(1)[OF at ne]])
    then show "?mass i \<le> ?mass s \<and> ?diam i \<le> ?diam s"
      using child(3)[OF at ne i(1)] unfolding vol i(2,3) by (simp del: of_nat_sum)
  next
    fix s assume at: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    have "?mass s \<le> (\<Sum>(K,k)\<leftarrow>?parts s. real (region_mass K))"
      using of_nat_mono[OF deep_node_facts(3)[OF shape[OF at ne]], where 'a=real]
      by (simp only: case_prod_unfold real_sum_list map_map comp_def)
    also have "\<dots> = (\<Sum>(K,k)\<leftarrow>?cs s. real (region_mass K))"
      by (rule sum_list_filter_zero[symmetric]) auto
    also have "\<dots> = sum_list (map ?mass (children s))"
      using arg_cong[OF request[OF at ne, symmetric], where f="\<lambda>xs. sum_list (map (\<lambda>(K,k). real (region_mass K)) xs)"]
      by (simp only: map_map comp_def case_prod_unfold prod.sel)
    finally show "?mass s \<le> sum_list (map ?mass (children s))" .
  next
    fix s assume at: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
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
      have lp: "0 < ?L" using L1 by simp
      have mclass: "real (region_mass K) = 0 \<or> 1 \<le> real (region_mass K)" using pp by simp
      show "?phi K (min k (4*card K)) \<le> ?phi K k"
        using Phi_le[OF lp mclass order_refl positive_clip[OF at ne hit] clip] by (simp only: Phi_def)
    qed
    also have "\<dots> = (\<Sum>(K,k)\<leftarrow>?parts s. ?phi K k)"
      by (rule sum_list_filter_zero) (auto simp: Phi_def)
    also have "\<dots> \<le> Phi ?L (?mass s) (?diam s)" by (rule deep_node_facts(4)[OF shape[OF at ne]])
    finally show "(\<Sum>i\<leftarrow>children s. Phi ?L (?mass i) (?diam i)) \<le> Phi ?L (?mass s) (?diam s)" .
  next
    fix s :: "nat call" assume leaf: "children s = []"
    show "work s \<le> T*?L*?mass s" by (rule leaves[OF leaf])
  next
    fix s assume at: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    let ?credit = "\<lambda>K k. size_diameter_credit (?mass s) (?diam s) (real (region_mass K)) (real k)"
    let ?R = "U*?L/(?b*?t)"
    have "node_credit (region_mass (piece s)) (dpar s) region_mass (?parts s) = (\<Sum>(K,k)\<leftarrow>?cs s. ?credit K k)"
      by (rule sum_list_filter_zero[symmetric]) (auto simp: size_diameter_credit_def)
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
    show "work s \<le> ?R*(\<Sum>i\<leftarrow>children s. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i))"
      by (rule order_trans[OF nodes[OF ne shape[OF at ne]] mult_left_mono[OF cr]])
         (intro divide_nonneg_nonneg mult_nonneg_nonneg pos; simp)
  qed
  show ?thesis using bound by (simp only: deep_calls_top(1))
qed

theorem deep_correction_bill:
  assumes b: "6 \<le> bandb"
  shows "tsum (deep_call_work c) (deep_calls c (Suc (volume+4*N)) V (4*N)) \<le>
    3*(25317896+7*2^25)*real volume*(real bandL)^2/(real bandb*real deep_tau)"
proof (rule deep_tree_budget[where U=25317896 and T="7*2^25", OF b])
  show "0 \<le> (25317896::real)" "0 \<le> (7*2^25::real)" by simp_all
next
  fix s :: "nat call" assume leaf: "children s = []"
  let ?L = "real bandL" and ?m = "real (region_mass (piece s))"
  have L1: "1 \<le> ?L" by (simp add: band_levels_def)
  have "(17::real) \<le> 7*2^25" by simp
  also have "\<dots> \<le> (7*2^25)*?L" using mult_left_mono[OF L1, of "7*2^25"] by simp
  finally have "17*?m \<le> (7*2^25)*?L*?m" by (rule mult_right_mono) (simp del: of_nat_sum)
  then show "deep_call_work c s \<le> 7*2^25*?L*?m"
    unfolding deep_call_work_def using leaf by (cases "deep_enabled (piece s)") (simp_all del: of_nat_sum)
next
  fix s :: "nat call" assume ne: "children s \<noteq> []"
  show "piece s \<subseteq> V \<Longrightarrow> piece s \<noteq> {} \<Longrightarrow> call_inv edges c (piece s) (dpar s) \<Longrightarrow>
      2 \<le> dpar s \<Longrightarrow> dpar s \<le> 4*card (piece s) \<Longrightarrow> deep_enabled (piece s) \<Longrightarrow>
      deep_call_work c s \<le> 25317896 * real bandL / (real bandb * real deep_tau) *
        node_credit (region_mass (piece s)) (dpar s) region_mass
          (deep_requests (deep_shape_at c (piece s) (dpar s)))"
    unfolding deep_call_work_def if_P[OF ne] by (rule deep_node_facts(1), assumption+)
qed

theorem deep_loop_tree:
  assumes b: "6 \<le> bandb"
  shows "tsum (deep_loop_work F) (deep_calls c (Suc (volume+4*N)) V (4*N)) \<le>
    3*(8*real F)*real volume*(real bandL)^2/(real bandb*real deep_tau)"
proof -
  have bound: "tsum (deep_loop_work F) (deep_calls c (Suc (volume+4*N)) V (4*N)) \<le>
    3*(8*real F+0)*real volume*(real bandL)^2/(real bandb*real deep_tau)"
  proof (rule deep_tree_budget[where U="8*real F" and T=0, OF b])
    show "0 \<le> (8*real F)" "0 \<le> (0::real)" by simp_all
  next
    fix s :: "nat call" assume leaf: "children s = []"
    show "deep_loop_work F s \<le> 0 * real bandL * real (region_mass (piece s))"
      by (simp add: deep_loop_work_def leaf)
  next
    fix s :: "nat call" assume ne: "children s \<noteq> []"
      and facts: "piece s \<subseteq> V" "piece s \<noteq> {}" "call_inv edges c (piece s) (dpar s)"
        "2 \<le> dpar s" "dpar s \<le> 4*card (piece s)" "deep_enabled (piece s)"
    let ?cr = "node_credit (region_mass (piece s)) (dpar s) region_mass
          (deep_requests (deep_shape_at c (piece s) (dpar s)))"
    have "deep_loop_work F s \<le> real F * (8*?cr) * real bandL / (real bandb * real deep_tau)"
      unfolding deep_loop_work_def if_not_P[OF ne]
      by (intro divide_right_mono mult_right_mono mult_left_mono deep_node_facts(5)[OF facts]; simp)
    then show "deep_loop_work F s \<le> 8*real F * real bandL / (real bandb * real deep_tau) * ?cr"
      by (simp only: divide_inverse mult_ac)
  qed
  show ?thesis by (rule bound[unfolded add_0_right])
qed

end

end

end
