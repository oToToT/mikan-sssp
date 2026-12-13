section \<open>Pricing the residual and the three wide merges\<close>
theory Grid_Work
  imports Grid_Shape Nested_Price
begin

context grid_csr
begin

theorem cap_node_bill:
  fixes depth_bits :: nat and nd :: band_node
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and inv: "call_inv E c P d"
  defines "nd \<equiv> cap_node X depth_bits P"
    and "C \<equiv> node_credit (G.vol X) d G.vol (node_kids nd)"
  shows "real (merge_bill G.vol nd) \<le>
    real (Suc (inner_limit nd))*(2*(real Gr.G0*C/(4*real L))+C/(9*real L)) +
    real (Suc (outer_limit nd))*(2*real (G.vol P)+real Gr.G0*C/(4*real L))"
proof -
  let ?plan = "cap_flat X depth_bits (8*depth_bits) P"
  let ?w = "cap_peel"
  have PV: "P \<subseteq> V" by (rule subset_trans[OF P X])
  have plan: "deep_plan_ok E c (cap_skin) P ?plan"
    using cap_flat_post[OF PV inv, where X=X and depth_bits=depth_bits and k="8*depth_bits"] by blast
  have kids: "node_kids nd = deep_children P ?plan" by (simp add: nd_def cap_node_def deep_band_node_def)
  note pays = cap_frontier_payment[where X=X and depth_bits=depth_bits and k="8*depth_bits", OF X P inv]
  have peel: "real (B.peel_mass ?w P ?plan) \<le> real Gr.G0*C/(4*real L)"
    and pad: "(\<Sum>x\<leftarrow>deep_children P ?plan. real (G.vol (fst x)))-real (G.vol P) \<le> C/(9*real L)"
    using pays unfolding C_def kids by simp_all
  have inner: "inner_limit nd = 128 * cap_shells" and outer: "outer_limit nd = 512 * Gr.N0"
    by (simp_all add: nd_def cap_node_def deep_band_node_def)
  show ?thesis
    apply (subst inner, subst outer)
    unfolding nd_def cap_node_def by (rule B.deep_merge_bill_real_bound[OF PV plan peel pad])
qed

abbreviation "grid_credit X e \<equiv> node_credit (G.vol X) d G.vol (grid_requests X e)"
abbreviation "grid_inner_credit X e \<equiv> node_credit (G.vol X) d G.vol (grid_inner_requests X e)"
abbreviation "grid_inner_bill X e \<equiv> frontier_bill G.vol (grid_inner X e) (grid_residual_layers X e)"
abbreviation "grid_merges X e \<equiv> grid_inner_bill X e +
    frontier_bill G.vol (grid_wide X e) [grid_middle X e]"

lemma grid_credit_parts:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  shows "grid_credit X e = grid_inner_credit X e + grid_wide_credit X e"
    "0 \<le> grid_inner_credit X e" "0 \<le> grid_wide_credit X e"
proof -
  show "grid_credit X e = grid_inner_credit X e + grid_wide_credit X e" by (rule grid_request_sum[OF assms])
  note inner = grid_inner_post(3)[OF assms]
  have nn: "0 \<le> size_diameter_credit (batch_v X) (real d) (batch_v K) (real k)"
    if mem: "(K,k) \<in> set (grid_inner_requests X e)" for K k
  proof -
    have data: "K \<subseteq> X" "1 \<le> k" "k \<le> d" using bspec[OF inner mem] by simp_all
    have "real 0 * batch_v K \<le> size_diameter_credit (batch_v X) (real d) (batch_v K) (real k)"
      by (rule stage_credit[where j=0]) (use G.vol_mono[OF data(1) X] data in auto)
    then show ?thesis by simp
  qed
  show "0 \<le> grid_inner_credit X e"
    by (rule sum_list_nonneg) (auto split: prod.splits intro: nn)
  note path = grid_output(1)[OF X inv M e]
  have sub: "K \<subseteq> X" if "K \<in> set (grid_pads X e)" for K
    using bspec[OF conjunct1[OF grid_path_payments[OF X M subset_refl path]] that] by blast
  show "0 \<le> grid_wide_credit X e"
    by (rule sum_list_nonneg) (auto intro: B.credit_nonneg[OF sub X])
qed

abbreviation "grid_accepted_mass X e \<equiv> (if grid_end X e = None then batch_v (grid_rest X e) else 0)"

lemma grid_accepted_price:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e" and cap: "2^e \<le> L"
  shows "real ((2::nat)^e) * grid_accepted_mass X e \<le> 4*grid_credit X e + batch_v X"
proof -
  let ?R = "grid_rest X e"
  note cr = grid_credit_parts[OF X inv M e]
  show ?thesis
  proof (cases "grid_end X e")
    case None
    have a: "grid_accepts X e ?R" using grid_output(2)[OF X inv M e] unfolding None option.case .
    have eq: "grid_inner_requests X e = grid_kids X (2^e) ?R"
      by (simp only: grid_inner_def None option.case cap_node_def deep_band_node_def band_node.sel)
    have le: "grid_inner_credit X e \<le> grid_credit X e" unfolding cr(1) using cr(3) by simp
    show ?thesis unfolding if_P[OF None]
      by (rule order_trans[OF grid_tolerate_frontier[OF X inv grid_wide_plan(2)[OF X inv M e] cap a]
          add_right_mono[OF mult_left_mono[OF le[unfolded eq]]]]) simp
  next
    case (Some T)
    show ?thesis using cr(2,3) by (simp add: Some cr(1))
  qed
qed

lemma narrow_price:
  assumes M: "batch_v P \<le> 8*C"
  shows "2*real (G.vol P div Gr.He div Wide.Run.runs) \<le> real Gr.Gi*C/(6*real L)"
proof -
  let ?H = "Gr.He*Wide.Run.runs"
  have p: "0 < real L" "0 < real ?H" using B.params_pos by (simp_all add: less_max_iff_disj)
  have g: "0 \<le> C" using M by linarith
  have "384*L = Gr.Go*Gr.He" by (rule Wide.grid_size[symmetric])
  also have "\<dots> \<le> (Wide.Run.runs*(2*Gr.Gi))*Gr.He"
    unfolding Gr.thin_seed by (rule mult_le_mono1[OF Wide.Run.bounds(2)[unfolded Gr.thin_seed]])
  also have "\<dots> = 2*(Gr.Gi*?H)" by (simp only: Gr.thin_seed mult_ac)
  finally have "192*L \<le> Gr.Gi*?H" by arith
  then have bound: "192*real L \<le> real Gr.Gi*real ?H"
    using of_nat_mono[where 'a=real, OF \<open>192*L \<le> Gr.Gi*?H\<close>] by simp
  have "2 * real (G.vol P div Gr.He div Wide.Run.runs) \<le> 2 * (batch_v P / real ?H)"
    unfolding div_mult2_eq[symmetric] by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> real Gr.Gi*batch_v P/(96*real L)"
    using mult_right_mono[OF bound, of "batch_v P"] p by (simp add: field_simps mult_ac)
  also have "\<dots> \<le> real Gr.Gi*(16*C)/(96*real L)"
    by (intro divide_right_mono mult_left_mono) (use M g in linarith)+
  also have "\<dots> = real Gr.Gi*C/(6*real L)" by (simp add: field_simps)
  finally show ?thesis .
qed

lemma grid_seed_bill:
  assumes PV: "P \<subseteq> V" and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P T ori D)"
    and M: "batch_v P \<le> 8*C"
  defines "nd \<equiv> Wide.thin_node P T" and "plan \<equiv> Wide.thin_plan P T"
  shows "real (frontier_bill G.vol nd [middle_layer nd plan Wide.narrow_peel grid_narrow_rounds])
      \<le> 513*25*real Gr.He*C"
proof -
  note os = Wide.direction_post[where out=True, OF PV big]
  note ins = Wide.direction_post[where out=False, OF PV big]
  note plan = Wide.thin_plan_children[OF PV big]
  let ?A = "{v\<in>P. set_height P T True v \<le> Wide.threshold_at P T True}"
  let ?Z = "\<lambda>w Q out. band w (set_height P T out) (Wide.threshold_at P T out) Q"
  have un: "{v\<in>R. h v \<le> r} \<union> {v\<in>R. r < h v} = R" for R and h :: "nat \<Rightarrow> int" and r by auto
  have both: "real (B.peel_mass w P (Wide.thin_plan P T)) \<le> y"
    if hi: "G.vol (?Z w P False) \<le> u" "G.vol (?Z w P True) \<le> u" and price: "2*real u \<le> y"
    for w u y
  proof -
    have z: "G.vol (?Z w ?A False) \<le> G.vol (?Z w P False)"
      by (rule G.vol_mono) (use PV in \<open>auto simp: band_def\<close>)
    have bound: "B.peel_mass w P (Wide.thin_plan P T) \<le> 2*u"
      using z hi by (simp only: Wide.thin_plan_def deep_exact.simps exact_peels_simps verts.simps un
        list.map sum_list.Cons sum_list.Nil append_Nil append_Cons; arith)
    show ?thesis using of_nat_mono[OF bound, where 'a=real] price by simp
  qed
  note wide = both[OF ins(7) os(7) Wide.thin_copy_price(1)[OF M]]
  note narrow = both[OF ins(8) os(8) narrow_price[OF M]]
  have total: "(\<Sum>x\<leftarrow>deep_children P (Wide.thin_plan P T). G.vol (fst x)) \<le> G.vol P + 2*(G.vol P div (384*L))"
    using seed_overlap[OF PV os(3,4) ins(3,4)] os(6) ins(6)
    by (simp only: plan(2) list.map sum_list.Cons sum_list.Nil fst_conv; arith)
  have excess: "(\<Sum>x\<leftarrow>deep_children P (Wide.thin_plan P T). batch_v (fst x))-batch_v P \<le> C/(12*real L)"
    using of_nat_mono[OF total, where 'a=real] Wide.thin_copy_price(2)[OF M]
    by (simp only: of_nat_add of_nat_mult of_nat_numeral real_sum_list; linarith)
  have nn: "0 \<le> C" using M by linarith
  show ?thesis unfolding nd_def plan_def Wide.thin_node_def Wide.length
    by (rule Gr.nested_wide_price[folded L_band, OF _ _ nn order_refl M], simp, simp,
        rule B.nested_bill[OF PV plan(1) narrow wide excess, unfolded Wide.length])
qed

theorem grid_merges_bill:
  fixes C :: real and e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and e: "2 \<le> (2::nat)^e"
  defines "C \<equiv> grid_credit X e"
  shows "real (grid_merges X e) \<le>
    513 * merge_units (real Gr.G0) (real Gr.N0) (grid_accepted_mass X e)
       (real Gr.G0*C/(4*real L)) (C/(9*real L)) +
       513*25*real Gr.He*C + 513*25*real (grid_count e)*C"
proof -
  let ?R = "grid_rest X e"
  let ?J = "grid_count e" and ?N = "Gr.N0"
  let ?Y = "real Gr.G0*C/(4*real L)" and ?Z = "C/(9*real L)"
  let ?r = "merge_units (real Gr.G0) (real ?N) (grid_accepted_mass X e) ?Y ?Z"
  let ?h = "513*25*real Gr.He*C"
  note cp = grid_credit_parts[OF X inv M e]
  have ci: "grid_inner_credit X e \<le> C" and cw: "grid_wide_credit X e \<le> C" and pos: "0 \<le> C"
    unfolding C_def cp(1) using cp(2,3) by linarith+
  have nn: "0 \<le> ?Y" "0 \<le> ?Z" using pos by simp_all
  have j: "0 < ?J" by (simp add: capped_count_def)
  have mass: "batch_v X \<le> 8*C" unfolding C_def
    by (rule B.kids_credit[OF X grid_kids_ok[OF X inv M e]])
  have wide: "real (frontier_bill G.vol (grid_wide X e) [grid_middle X e]) \<le> 513*25*real ?J*C"
    by (rule Gr.nested_wide_price[folded L_band, OF j _ cp(3) cw mass]) (simp, rule grid_wide_bill[OF X inv M e])
  have RX: "?R \<subseteq> X" by (rule grid_wide_plan(2)[OF X inv M e])
  have bill: "real (grid_inner_bill X e) \<le> 513*?r + ?h"
  proof (cases "grid_end X e")
    case None
    let ?node = "cap_node X (2^e) ?R"
    have ri: "call_inv E c ?R d" by (rule call_inv_mono[OF inv RX G.finite_sub[OF X] order_refl])
    have lim: "inner_limit ?node = 128*(4*Gr.G0*?N)" "outer_limit ?node = 512*?N"
      by (simp_all add: cap_node_def deep_band_node_def)
    have nd: "grid_inner X e = ?node" by (simp add: grid_inner_def None)
    have price: "real (merge_bill G.vol ?node) \<le> 513*?r"
      unfolding if_P[OF None]
      by (rule priced_merge[OF grid_counts_pos(1,2) cap_node_bill[where depth_bits="2^e", OF X RX ri,
          unfolded lim] nn(1,2)]) (simp, rule divide_right_mono[OF mult_left_mono[OF ci[unfolded nd]]], simp_all,
          rule divide_right_mono[OF ci[unfolded nd]], simp)
    have "0 \<le> ?h" using pos by simp
    then show ?thesis using price by (simp only: grid_residual_layers_def None option.case frontier_bill_empty nd; linarith)
  next
    case (Some T)
    have heavy: "heavy_seed X ?R T" using grid_output(2)[OF X inv M e] unfolding Some option.case .
    have le: "batch_v ?R \<le> batch_v X" using G.vol_mono[OF RX X] by simp
    have price: "real (grid_inner_bill X e) \<le> ?h"
      unfolding grid_residual_layers_def grid_inner_def Some option.case
      by (rule grid_seed_bill[OF subset_trans[OF RX X] grid_heavy[OF X RX heavy] order_trans[OF le mass]])
    have "0 \<le> 513*?r" unfolding merge_units_def by (intro mult_nonneg_nonneg add_nonneg_nonneg nn; simp add: Some)
    then show ?thesis using price by linarith
  qed
  show ?thesis unfolding of_nat_add[of "grid_inner_bill X e"]
    by (rule add_mono[OF bill wide])
qed

end

subsection \<open>Search and merge charges of the computed split\<close>

context grid_csr
begin

abbreviation "grid_division_work X e \<equiv>
    sum_list (map (grid_division_searches X (2^e)) (grid_pass_list X e))"

text \<open>The merge terms use the actual plans. The search term prices
the allowed volume of all divisions and reserves a linear allowance
for the wide searches and preliminary passes. Turning these charges
into an instruction count requires a timed refinement of the searches.\<close>

definition grid_work where
  "grid_work X e = real (grid_merges X e) +
     2 * (real (grid_division_work X e) + 32*batch_v X + real ((2::nat)^e)*batch_v X)"

theorem grid_work_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "grid_work X Gr.en \<le> 48000000 * real Gr.unit_cost * grid_credit X Gr.en"
proof -
  let ?C = "grid_credit X Gr.en"
  let ?R = "grid_accepted_mass X Gr.en"
  let ?D = "real (grid_division_work X Gr.en)"
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  have cap: "Gr.tn \<le> L" unfolding L_band by (rule Gr.nested_depth(2))
  have nn: "0 \<le> batch_v X" by simp
  have size: "batch_v X \<le> 8*?C" by (rule B.kids_credit[OF X grid_kids_ok[OF X inv M e]])
  have tol: "real Gr.tn * ?R \<le> 4*?C + batch_v X" by (rule grid_accepted_price[OF X inv M e cap])
  have spent: "?D \<le> 4*128*(8*real Gr.tn)*(143/128)*batch_v X"
  proof -
    have "?D \<le> 4 * real 60 * real (8*Gr.tn) * (143/128) * batch_v X"
      by (rule grid_divisions(4)[where e=Gr.en, OF X inv, unfolded max.idem])
    also have "\<dots> \<le> 4*128*(8*real Gr.tn)*(143/128)*batch_v X"
      by (simp only: of_nat_mult of_nat_numeral; intro mult_right_mono; simp)
    finally show ?thesis .
  qed
  have count: "grid_count Gr.en = Gr.J2" by (simp only: L_band)
  note merges = grid_merges_bill[OF X inv M e]
  show ?thesis unfolding grid_work_def
    by (rule order_trans[OF add_right_mono[OF merges] Gr.nested_call_price[folded count, OF nn size tol _ _ spent]])
       (simp_all only: L_band order_refl)
qed

end

ML \<open>
  if null (Thm_Deps.all_oracles @{thms grid_csr.grid_shape_post grid_csr.grid_work_bound})
  then () else error "Unexpected oracle in the two-grid split"
\<close>

end
