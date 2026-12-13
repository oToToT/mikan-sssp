section \<open>Accepting a capped frontier or removing its compact leaves\<close>
theory Grid_Frontier
  imports Capped_Charge Nested_Grid
begin

context grid_csr
begin

abbreviation "grid_plan X t A \<equiv> cap_flat X t (8*t) A"
abbreviation "grid_exact X t A \<equiv> leaves (deep_exact A (grid_plan X t A))"
abbreviation "grid_kids X t A \<equiv> deep_children A (grid_plan X t A)"
definition grid_targets where
  "grid_targets X t A = batch_targets G.vol (G.vol X) t (grid_exact X t A) (grid_kids X t A)"

lemma grid_targets_mass:
  assumes A: "A \<subseteq> V"
  shows "sum_list (map (\<lambda>Z. G.vol (Z \<inter> R)) (grid_targets X t A)) \<le> G.vol (A \<inter> R)"
proof -
  have "sum_list (map (\<lambda>Z. G.vol (Z \<inter> R)) (grid_exact X t A)) =
      sum_list (map G.vol (leaves (deep_exact (A \<inter> R) (grid_plan X t A))))"
    using exact_intersect[of R A "grid_plan X t A"] by (simp flip: exact_intersect add: comp_def)
  also have "\<dots> = G.vol (A \<inter> R)"
    unfolding G.vol_def by (rule exact_partition_mass) (use G.finite_sub[OF A] in simp)
  finally show ?thesis unfolding grid_targets_def by (rule order_trans[OF batch_subset_mass order_eq_refl])
qed

theorem grid_target_compact:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and hit: "Z \<in> set (grid_targets X t A)"
  shows "Z \<subseteq> A \<and> G.vol X < 2^(t+1) * G.vol Z \<and>
    (\<exists>u. directed_balls.compact_at (walk_radius E c X) D u Z)"
proof -
  have AV: "A \<subseteq> V" using A X by blast
  have ai: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  interpret C: residual_division X G.vol t "cap_skin" E c
    "directed_balls.compact_at (walk_radius E c X) D" "cap_children"
    by (rule cap_residual_contract[OF X inv])
  let ?ls = "frontier (C.divide_residual (8*t) A None)"
  obtain Q e where data: "(Q,e) \<in> set (grid_kids X t A)" "Z \<subseteq> Q"
    "G.vol X < 2^t * G.vol Q" "G.vol Q < 2 * G.vol Z"
    using batch_target_origin[OF hit[unfolded grid_targets_def] deep_exact_in_children[OF subset_refl]] by blast
  have eq: "map fst (grid_kids X t A) = map fst ?ls"
    using cap_flat_post[where X=X and depth_bits=t and k="8*t", OF AV ai]
    unfolding C.divide_residual_def by blast
  have "Q \<in> set (map fst ?ls)" unfolding eq[symmetric] using data(1) by force
  then obtain q where q: "(Q,q) \<in> set ?ls" by auto
  note leaves = C.residual_leaves[where k="8*t" and j=0 and s=None, OF A]
  have all: "\<forall>(Q,q)\<in>set ?ls. Q \<subseteq> A \<and> (G.vol X < 2^t * G.vol Q \<longrightarrow>
    (\<exists>u. q = Some u \<and> u \<in> Q \<and> directed_balls.compact_at (walk_radius E c X) D u Q))"
    by (rule leaves) (use G.vol_mono[OF A X] in simp_all)
  obtain u where Q: "Q \<subseteq> A" "directed_balls.compact_at (walk_radius E c X) D u Q"
    using bspec[OF all q] data(3) by auto
  have "2^t * G.vol Q \<le> 2^t * (2 * G.vol Z)" by (intro mult_le_mono2 less_imp_le data(4))
  from less_le_trans[OF data(3) this] have large: "G.vol X < 2^(t+1) * G.vol Z"
    by (simp add: mult_ac)
  show ?thesis using large Q data(2)
    unfolding directed_balls.compact_at_def[OF walk_radius_directed] by blast
qed

theorem grid_tolerate_frontier:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and t: "t \<le> L"
    and stop: "tolerate (G.vol X) t (G.vol A) (sum_list (map G.vol (grid_targets X t A)))"
  shows "real t * real (G.vol A) \<le> 4 * node_credit (G.vol X) d G.vol (grid_kids X t A)
      + real (G.vol X)"
proof -
  let ?ks = "grid_kids X t A"
  let ?C = "sum_list (map G.vol (grid_targets X t A))"
  let ?P = "node_credit (G.vol X) d G.vol ?ks"
  let ?ex = "real (sum_list (map (G.vol \<circ> fst) ?ks)) - real (G.vol A)"
  have AV: "A \<subseteq> V" using A X by blast
  have ai: "call_inv E c A d" by (rule call_inv_mono[OF inv A G.finite_sub[OF X] order_refl])
  have exact: "sum_list (map G.vol (grid_exact X t A)) = G.vol A"
    unfolding G.vol_def by (rule exact_partition_mass[OF G.finite_sub[OF AV]])
  have le: "?C \<le> G.vol A" unfolding grid_targets_def by (rule order_trans[OF batch_subset_mass order_eq_refl[OF exact]])
  have ok: "G.vol Q \<le> G.vol X \<and> 1 \<le> e \<and> e \<le> d \<and> (\<forall>Z\<subseteq>Q. G.vol Z \<le> G.vol Q)"
    if "(Q,e) \<in> set ?ks" for Q e
  proof -
    have Q: "Q \<subseteq> A" "1 \<le> e" "e \<le> d"
      using cap_flat_post[where X=X and depth_bits=t and k="8*t", OF AV ai] that by blast+
    have QV: "Q \<subseteq> V" using Q AV by blast
    show ?thesis using G.vol_mono[OF subset_trans[OF Q(1) A] X] Q(2,3) G.vol_mono[OF _ QV] by blast
  qed
  have price: "real t * (real (G.vol A) - real ?C) \<le> ?P + real t * ?ex"
    using batch_complement[where t=t and zs="grid_exact X t A",
      OF deep_exact_in_children[OF subset_refl] ok] by (simp only: exact grid_targets_def)
  have pad: "?ex \<le> ?P/(9*real L)"
    using cap_frontier_payment(2)[where depth_bits=t and k="8*t", OF X A ai]
    by (simp only: real_sum_list comp_def)
  have pos: "0 < real L" using G.L_pos by simp
  have pay: "9 * real L * ?ex \<le> ?P" using pad pos by (simp add: field_simps)
  have mult: "real t * ?ex \<le> ?P" if "0 \<le> ?ex"
    by (intro order_trans[OF _ pay] mult_right_mono[OF _ that]) (use t in linarith)
  have smaller: "0 \<le> real t * (real (G.vol A) - real ?C)"
    by (intro mult_nonneg_nonneg) (use le in simp_all)
  have "real t * (real (G.vol A) - real ?C) \<le> 2*?P"
  proof (cases "0 \<le> ?ex")
    case True then show ?thesis using price mult[OF True] by linarith
  next
    case False then have "real t * ?ex \<le> 0" by (intro mult_nonneg_nonpos) simp_all
    then show ?thesis using price smaller by linarith
  qed
  moreover have "real t * real (G.vol A) \<le> 2 * (real t * (real (G.vol A) - real ?C)) + real (G.vol X)"
  proof -
    have m: "2 * (real t * real ?C) \<le> real t * real (G.vol A) \<or>
        real t * real ?C \<le> real (G.vol X)"
    proof (cases "2 * ?C \<le> G.vol A")
      case True
      from of_nat_mono[OF mult_le_mono2[OF True, of t], where 'a=real]
      show ?thesis by (simp only: of_nat_mult of_nat_numeral mult.left_commute[of "real t" 2]; blast)
    next
      case False
      then have "t * ?C \<le> G.vol X" using stop by (simp add: tolerate_def)
      from of_nat_mono[OF this, where 'a=real] show ?thesis by (simp only: of_nat_mult; blast)
    qed
    then show ?thesis using smaller unfolding right_diff_distrib by linarith
  qed
  ultimately show ?thesis unfolding right_diff_distrib by linarith
qed

theorem grid_abort_shrinks:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and abort: "\<not> tolerate (G.vol X) t (G.vol A) (sum_list (map G.vol (grid_targets X t A)))"
    and run: "remove_batch G.vol search (grid_targets X t A) A = (R,cs,None)"
    and cut: "\<And>Z P z. Z \<in> set (grid_targets X t A) \<Longrightarrow> P \<subseteq> A \<Longrightarrow>
      G.vol Z < 2 * G.vol (Z \<inter> P) \<Longrightarrow> search (Z \<inter> P) P = Some z \<Longrightarrow>
      after_wide_cut P (Some z) \<inter> Z = {}"
  shows "4*G.vol R < 3*G.vol A" "G.vol X < t * G.vol A"
proof -
  have sub: "Z \<subseteq> A" if "Z \<in> set (grid_targets X t A)" for Z
    using grid_target_compact[OF X inv A that] by blast
  have AV: "A \<subseteq> V" using A X by blast
  let ?C = "sum_list (map G.vol (grid_targets X t A))"
  have C: "?C \<le> G.vol A" using grid_targets_mass[OF AV, where R=UNIV and X=X and t=t] by simp
  have "?C \<le> 2 * G.vol (A \<inter> (A-R))"
    by (rule order_trans[OF G.batch_removed[OF run AV cut sub] mult_le_mono2[OF grid_targets_mass[OF AV]]])
  moreover have "G.vol (A \<inter> (A-R)) = G.vol A - G.vol R"
    unfolding G.vol_def Int_absorb1[OF Diff_subset]
    by (rule sum_diff_nat[OF finite_subset[OF remove_batch_sub[OF run] G.finite_sub[OF AV]]
      remove_batch_sub[OF run]])
  moreover have "G.vol A < 2 * ?C" "G.vol X < t * ?C" using abort unfolding tolerate_def by auto
  ultimately show "4*G.vol R < 3*G.vol A" "G.vol X < t * G.vol A"
    using mult_le_mono2[OF C, of t] by arith+
qed

definition grid_next_division where
  "grid_next_division X t search A =
    (let zs = grid_targets X t A in
     if tolerate (G.vol X) t (G.vol A) (sum_list (map G.vol zs)) then None
     else (case remove_batch G.vol search zs A of
        (R,cs,h) \<Rightarrow> if h = None then Some R else None))"

abbreviation "grid_division_trace X e search \<equiv>
  batch_trace (grid_next_division X (2^e) search) (3*e) X"

theorem grid_division_trace_bound:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and cut: "\<And>S P z. S \<subseteq> P \<Longrightarrow> P \<subseteq> X \<Longrightarrow> search S P = Some z \<Longrightarrow>
      after_wide_cut P (Some z) \<inter> S = {}"
  defines "As \<equiv> grid_division_trace X e search"
  shows "grid_next_division X (2^e) search (last As) = None"
    "length As \<le> Suc (3*e)" "sum_list (map G.vol As) \<le> 4 * G.vol X"
    "\<And>P. P \<in> set As \<Longrightarrow> P \<subseteq> X"
proof -
  have step: "R \<subseteq> A \<and> 4*G.vol R < 3*G.vol A \<and> G.vol X < 2^e * G.vol A"
    if A: "A \<subseteq> X" and nextA: "grid_next_division X (2^e) search A = Some R" for A R
  proof -
    let ?zs = "grid_targets X (2^e) A"
    obtain cs where run: "remove_batch G.vol search ?zs A = (R,cs,None)"
      and abort: "\<not> tolerate (G.vol X) (2^e) (G.vol A) (sum_list (map G.vol ?zs))"
      using nextA by (auto simp: grid_next_division_def Let_def split: if_splits prod.splits)
    have hit: "after_wide_cut P (Some z) \<inter> Z = {}"
      if "Z \<in> set ?zs" "P \<subseteq> A" "G.vol Z < 2 * G.vol (Z \<inter> P)"
        "search (Z \<inter> P) P = Some z" for Z P z
      using cut[OF Int_lower2 subset_trans[OF that(2) A] that(4)] after_wide_sub[of P "Some z"] by blast
    show ?thesis using grid_abort_shrinks[OF X inv A abort run hit] remove_batch_sub[OF run] by blast
  qed
  note all = batch_trace_bound[OF subset_refl step batch_trace_fuel]
  show "grid_next_division X (2^e) search (last As) = None"
    "length As \<le> Suc (3*e)" "sum_list (map G.vol As) \<le> 4 * G.vol X"
    "\<And>P. P \<in> set As \<Longrightarrow> P \<subseteq> X" using all unfolding As_def by blast+
qed

end

subsection \<open>The total search allowance of all divisions\<close>

context grid_csr
begin

abbreviation "cap_param q \<equiv> if q = None then d else d div 2"

abbreviation "cap_tree X depth_bits R \<equiv>
  residual_division.divide_residual X G.vol depth_bits cap_children (8*depth_bits) R None"

theorem cap_residual_price:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "(\<Sum>(B,q)\<leftarrow>frontier (cap_tree X depth_bits R). Phi L (G.vol B) (cap_param q))
      \<le> Phi L (G.vol R) d"
proof -
  interpret C: residual_division X G.vol depth_bits cap_skin E c
    "directed_balls.compact_at (walk_radius E c X) D" cap_children
    by (rule cap_residual_contract[OF X inv])
  have rv: "R \<subseteq> V" using R X by blast
  have call: "call_inv E c R d" by (rule call_inv_mono[OF inv R G.finite_sub[OF X] order_refl])
  have eq: "deep_children R (cap_flat X depth_bits (8*depth_bits) R) =
      map (frontier_child d) (frontier (cap_tree X depth_bits R))"
    unfolding C.divide_residual_def
    by (rule conjunct1[OF conjunct2[OF cap_flat_children[where X=X and depth_bits=depth_bits and k="8*depth_bits", OF rv call]]])
  have proj: "frontier_child d p = (fst p, cap_param (snd p))" for p
    by (cases p) simp
  show ?thesis using cap_conservation[OF rv call, where X=X and depth_bits=depth_bits and k="8*depth_bits"]
    by (simp add: eq comp_def case_prod_unfold proj)
qed

theorem cap_residual_mass:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "real (frontier_mass G.vol (cap_tree X depth_bits R)) \<le> (143/128)*real (G.vol R)"
proof -
  let ?tree = "cap_tree X depth_bits R"
  let ?charge = "\<lambda>(B,q). Phi L (G.vol B) (cap_param q)"
  have L: "0 < real L" and d: "1 \<le> d" using G.L_pos diam by simp_all
  have half: "1 \<le> d div 2" using diam by presburger
  have cheap: "real (G.vol B) \<le> Phi L (G.vol B) (cap_param q)" for B and q :: "nat option"
    by (rule Phi_ge[OF L G.nat_real_cases]) (use d half in auto)
  have first: "real (frontier_mass G.vol ?tree) \<le> sum_list (map ?charge (frontier ?tree))"
  proof -
    have le: "sum_list (map (\<lambda>p. real (G.vol (fst p))) (frontier ?tree)) \<le> sum_list (map ?charge (frontier ?tree))"
      by (rule sum_list_mono) (use cheap in \<open>auto split: prod.splits\<close>)
    have eq: "real (sum_list (map (G.vol \<circ> fst) ps)) = sum_list (map (\<lambda>p. real (G.vol (fst p))) ps)" for ps
      by (induction ps) simp_all
    show ?thesis unfolding frontier_mass_def eq by (rule le)
  qed
  have Rv: "R \<subseteq> V" by (rule subset_trans[OF R X])
  have upper: "Phi L (G.vol R) d \<le> (143/128)*real (G.vol R)"
  proof (cases "R={}")
    case True
    then show ?thesis by (simp add: G.vol_def Phi_def)
  next
    case False
    have m: "1 \<le> real (G.vol R)" using G.vol_pos[OF Rv False] by simp
    have cap: "density L (G.vol R) d \<le> 143/128"
      by (rule density_bounds(2)[OF L m G.log_vol_le[OF Rv False] _ G.log_d_le[OF d diam(2)]]) (use d in simp)
    show ?thesis using mult_right_mono[OF cap, of "real (G.vol R)"] by (simp only: density_def Phi_def mult_ac; simp)
  qed
  show "real (frontier_mass G.vol ?tree) \<le> (143/128)*real (G.vol R)"
    using first cap_residual_price[OF X inv R, where depth_bits=depth_bits] upper by linarith
qed

theorem cap_residual_expanded_work:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "real (expanded_work G.vol (cap_tree X depth_bits R))
    \<le> real (8*depth_bits) * (143/128) * real (G.vol R)"
proof -
  interpret C: residual_division X G.vol depth_bits "cap_skin" E c
    "directed_balls.compact_at (walk_radius E c X) D" "cap_children"
    by (rule cap_residual_contract[OF X inv])
  let ?tree = "cap_tree X depth_bits R"
  note mass = cap_residual_mass[where depth_bits=depth_bits, OF X inv R]
  have work: "expanded_work G.vol ?tree \<le> (8*depth_bits)*frontier_mass G.vol ?tree"
    using C.residual_work[OF R, of "8*depth_bits" None] by blast
  have "real (expanded_work G.vol ?tree) \<le> real (8*depth_bits)*real (frontier_mass G.vol ?tree)"
    using of_nat_mono[OF work, where 'a=real] by (simp only: of_nat_mult)
  also have "\<dots> \<le> real (8*depth_bits)*((143/128)*real (G.vol R))"
    by (rule mult_left_mono[OF mass]) simp
  finally show ?thesis by (simp only: mult.assoc)
qed

theorem cap_tree_allowance:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "real (expanded_work (\<lambda>A. cap_allowance A (sorted_list_of_set A) A A)
        (cap_tree X depth_bits R))
    \<le> real 60*real (8*depth_bits)*(143/128)*real (G.vol R)"
proof -
  interpret C: residual_division X G.vol depth_bits "cap_skin" E c
    "directed_balls.compact_at (walk_radius E c X) D" "cap_children"
    by (rule cap_residual_contract[OF X inv])
  let ?k = "60::nat"
  let ?work = "\<lambda>A. cap_allowance A (sorted_list_of_set A) A A"
  have counted: "expanded_work ?work (cap_tree X depth_bits R) \<le> ?k*expanded_work G.vol (cap_tree X depth_bits R)"
    by (rule C.charge_expanded_work[OF R]) (rule cap_total[OF subset_trans[OF _ X]])
  have "real(expanded_work ?work (cap_tree X depth_bits R)) \<le> real ?k*real(expanded_work G.vol (cap_tree X depth_bits R))"
    using of_nat_mono[OF counted, where 'a=real] by (simp only: of_nat_mult)
  also have "\<dots> \<le> real ?k * (real(8*depth_bits)*(143/128)*real(G.vol R))"
    by (rule mult_left_mono[OF cap_residual_expanded_work[OF X inv R]]) simp
  also have "\<dots> = real ?k * real (8*depth_bits) * (143/128) * real (G.vol R)"
    by (simp only: mult.assoc)
  finally show ?thesis .
qed

definition grid_division_searches where
  "grid_division_searches X t A =
    expanded_work (\<lambda>P. cap_allowance P (sorted_list_of_set P) P P) (cap_tree X t A)"

theorem grid_all_division_searches:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and cut: "\<And>S P z. S \<subseteq> P \<Longrightarrow> P \<subseteq> X \<Longrightarrow> search S P = Some z \<Longrightarrow>
      after_wide_cut P (Some z) \<inter> S = {}"
  shows "real (sum_list (map (grid_division_searches X (2^e)) (grid_division_trace X e search)))
    \<le> 4 * real 60 * real (8*2^e) * (143/128) * real (G.vol X)"
proof -
  let ?As = "grid_division_trace X e search"
  let ?K = "real 60 * real (8*2^e) * (143/128)"
  note trace = grid_division_trace_bound[where e=e and search=search, OF X inv cut]
  have "real (sum_list (map (grid_division_searches X (2^e)) ?As)) \<le>
      sum_list (map (\<lambda>A. ?K * real (G.vol A)) ?As)"
    unfolding real_sum_list grid_division_searches_def
    by (rule sum_list_mono) (rule cap_tree_allowance[OF X inv trace(4)]; assumption)
  also have "\<dots> = ?K * real (sum_list (map G.vol ?As))"
    by (simp only: real_sum_list sum_list_const_mult)
  also have "\<dots> \<le> ?K * real (4 * G.vol X)"
    by (rule mult_left_mono[OF of_nat_mono[OF trace(3)]]; (assumption | simp))
  finally show ?thesis by (simp only: of_nat_mult of_nat_numeral mult_ac)
qed

abbreviation "grid_search X e \<equiv> nested_search E c D G.vol (G.vol X) L Gr.Go Gr.Gi
    (capped_count (2*L) Gr.Go (Suc e))"

theorem grid_divisions:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  defines "As \<equiv> grid_division_trace X e (grid_search X e)"
  shows "grid_next_division X (2^e) (grid_search X e) (last As) = None"
    "length As \<le> Suc (3*e)" "sum_list (map G.vol As) \<le> 4 * G.vol X"
    "real (sum_list (map (grid_division_searches X (2^e)) As))
       \<le> 4 * real 60 * real (8*2^e) * (143/128) * real (G.vol X)"
  unfolding As_def
  by (rule grid_division_trace_bound(1)[OF X inv], rule nested_search_removes, assumption, assumption,
      rule grid_division_trace_bound(2)[OF X inv], rule nested_search_removes, assumption, assumption,
      rule grid_division_trace_bound(3)[OF X inv], rule nested_search_removes, assumption, assumption,
      rule grid_all_division_searches[OF X inv], rule nested_search_removes, assumption, assumption)

end
end
