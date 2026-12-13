section \<open>Charging every vertex copied by a local split\<close>
theory Split_Mass
  imports Clip_Set_W
begin

text \<open>The number of rows alone does not bound the work of clipping them.
  A center produces exactly five rows. On a side split each band is
  charged to its associated core, and the cores are disjoint.\<close>

context band_ram
begin

lemma local_containment:
  assumes P: "P \<subseteq> V" and b: "6 \<le> b" and z: "Z \<in> set (local_outer_sets P)"
  shows "Z \<subseteq> P"
proof -
  let ?tr = "deep_exact P (local_split_plan P)"
  let ?w = "min B.lw B.hw"
  have p: "local_outer_sets P = pieces ?w ?tr"
    unfolding local_outer_sets_def residual_local_pieces[OF P B.residual_grid_order[OF b]] by (rule refl)
  obtain i where ix: "i < length (pieces ?w ?tr)" "Z = pieces ?w ?tr ! i"
    using z unfolding p in_set_conv_nth by blast
  show ?thesis unfolding ix(2) using pieces_sub[OF ix(1)] by simp
qed

lemma light_row_limit:
  assumes P: "P \<subseteq> V"
    and run: "band_collect G.vol P (budget_trial P) (sorted_list_of_set P) P P = Some (Band_Side out xs R)"
  shows "sum_list (map (G.vol \<circ> snd) (side_outs out xs R)) \<le> (B.bG+1)*G.vol P"
proof -
  have ledger: "G.vol P = G.vol R + sum_list (map (G.vol \<circ> fst) xs)"
    "\<forall>x\<in>set xs. B.cut_bill_ok P x"
    using B.collect_ledger[OF run subset_refl subset_refl P budget_trial_ok[OF P] budget_trial_thin[OF P]]
      by simp_all
  have each: "G.vol (fst x) + G.vol (snd (snd x)) \<le> (B.bG+1) * (G.vol \<circ> fst) x"
    if "x \<in> set xs" for x
  proof -
    let ?a = "G.vol (fst x)"
    let ?t = "deficit (G.vol P) ?a"
    have bill: "G.vol (snd (snd x)) \<le> ?a * (?t * B.bG) div (12*L)"
      using ledger(2)[rule_format, OF that] by (simp add: B.cut_bill_ok_def case_prod_unfold)
    have deficit: "?t \<le> 12*L" using deficit_le[OF G.vol_le[OF P], of ?a] by linarith
    have "G.vol (snd (snd x)) \<le> ?a * (12*L * B.bG) div (12*L)"
      by (rule order_trans[OF bill], intro div_le_mono mult_le_mono2 mult_le_mono1 deficit)
    also have "\<dots> = ?a * B.bG" using G.L_pos by (simp add: mult_ac)
    finally show ?thesis by (simp add: distrib_right mult.commute)
  qed
  have s: "sum_list (map (\<lambda>x. G.vol (fst x) + G.vol (snd (snd x))) xs) \<le>
      (B.bG+1) * sum_list (map (G.vol \<circ> fst) xs)"
    unfolding sum_list_const_mult[symmetric] by (rule sum_list_mono, rule each)
  have r: "G.vol R \<le> (B.bG+1)*G.vol R" by (simp add: distrib_right)
  show ?thesis unfolding side_outs_sum ledger(1)
    using add_mono[OF s r] by (simp only: distrib_left add.commute)
qed

theorem local_row_limit:
  assumes P: "P \<subseteq> V" and b: "6 \<le> b"
  shows "sum_list (map G.vol (local_outer_sets P)) \<le> (B.bG+5)*G.vol P"
proof (cases rule: budget_collect_cases[OF P, case_names center side])
  case (center s)
  have count: "length (local_outer_sets P) = 5"
    by (simp add: local_outer_sets_def B.band_center_def center(1) B.heavy_pieces_at_def Let_def)
  have copies: "sum_list (map (\<lambda>_. G.vol P) ys) = length ys * G.vol P" for ys :: "nat set list"
    by (induction ys) simp_all
  have "sum_list (map G.vol (local_outer_sets P)) \<le>
       sum_list (map (\<lambda>_. G.vol P) (local_outer_sets P))"
    by (rule sum_list_mono, rule G.vol_mono[OF local_containment[OF P b] P])
  also have "\<dots> = 5 * G.vol P" by (simp only: copies count)
  also have "\<dots> \<le> (B.bG+5)*G.vol P" by (rule mult_le_mono1) simp
  finally show ?thesis .
next
  case (side out xs R)
  have eq: "local_outer_sets P = map snd (side_outs out xs R)"
    by (simp add: local_outer_sets_def B.band_center_def B.band_shape_def side)
  show ?thesis unfolding eq map_map
    by (rule order_trans[OF light_row_limit[OF P side]], rule mult_le_mono1) simp
qed

lemma local_lengths:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and mem: "split_memory B p z"
  shows "length (node_kids (budget_shape P)) \<le> 4 * G.vol P"
    "length (local_outer_sets P) \<le> 7 * G.vol P"
proof -
  obtain W where W: "rws_ok W"
    using mem unfolding split_memory_def case_prod_unfold rws_ok_def by blast
  have finite: "finite P" by (rule G.finite_sub[OF P(1)])
  have ps: "sorted_wrt (<) (sorted_list_of_set P)" "set (sorted_list_of_set P) = P"
    using finite by (simp_all add: strict_sorted_iff)
  have np: "length (sorted_list_of_set P) \<le> G.vol P"
    by (rule target_capacity(2)[OF distinct_sorted_list_of_set ps(2) P(1)])
  note len = rshape_spec(6,7)[OF P(1) ps W]
  have v: "1 \<le> G.vol P" using G.vol_pos[OF P] .
  show "length (node_kids (budget_shape P)) \<le> 4 * G.vol P" using len(1) np v by linarith
  show "length (local_outer_sets P) \<le> 7 * G.vol P"
    unfolding local_outer_sets_def
    using len(2) np v by (cases "B.band_center budget_trial P"; simp add: B.heavy_pieces_at_def Let_def; linarith)
qed

lemma local_clip_limit:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and b: "6 \<le> b"
    and mem: "split_memory B p z"
    and rows: "map (\<lambda>x. set (snd x)) os = local_outer_sets P"
    and sort: "\<And>x. x \<in> set os \<Longrightarrow> sorted_wrt (<) (snd x)"
    and xs: "sorted_wrt (<) xs" "set xs \<subseteq> P"
  shows "6 * length xs + clip_charge os + 2 \<le> (B.bG + 49) * G.vol P"
proof -
  have row: "length (snd x) \<le> G.vol (set (snd x))" if x: "x \<in> set os" for x
  proof -
    have m: "set (snd x) \<in> set (local_outer_sets P)" unfolding rows[symmetric] by (rule set_map[THEN equalityD2, THEN subsetD], rule imageI[OF x])
    have d: "distinct (snd x)" using sort[OF x] by (simp add: strict_sorted_iff)
    show ?thesis by (rule target_capacity(2)[OF d refl subset_trans[OF local_containment[OF P(1) b m] P(1)]])
  qed
  have s: "sum_list (map (\<lambda>x. length (snd x)) os) \<le> sum_list (map G.vol (local_outer_sets P))"
    unfolding rows[symmetric] map_map comp_def by (rule sum_list_mono, rule row)
  have l: "length os \<le> 7 * G.vol P" using local_lengths(2)[OF P mem] arg_cong[OF rows, of length] by simp
  have count: "clip_charge os = sum_list (map (\<lambda>x. length (snd x)) os) + 5 * length os + 1"
    by (induction os) simp_all
  have d: "distinct xs" using xs(1) by (simp add: strict_sorted_iff)
  have x: "length xs \<le> G.vol P" using target_capacity(2)[OF d refl subset_trans[OF xs(2) P(1)]] G.vol_mono[OF xs(2) P(1)] by linarith
  show ?thesis using order_trans[OF s local_row_limit[OF P(1) b]] x l G.vol_pos[OF P]
    by (simp only: count distrib_right; linarith)
qed

end

end
