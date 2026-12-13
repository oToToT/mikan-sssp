section \<open>The total search allowance of all divisions\<close>
theory Grid_Trace
  imports Grid_Frontier
begin

context grid_csr
begin

abbreviation "cap_tree X depth_bits R \<equiv>
  residual_division.divide_residual X G.vol depth_bits cap_children (8*depth_bits) R None"

theorem cap_residual_price:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "(\<Sum>(B,q)\<leftarrow>frontier (cap_tree X depth_bits R). Phi L (G.vol B) (divider.param q))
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
  have proj: "frontier_child d p = (fst p, divider.param (snd p))" for p
    by (cases p) simp
  show ?thesis using cap_conservation[OF rv call, where X=X and depth_bits=depth_bits and k="8*depth_bits"]
    by (simp add: eq comp_def case_prod_unfold proj)
qed

theorem cap_residual_mass:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "real (frontier_mass G.vol (cap_tree X depth_bits R)) \<le> (143/128)*real (G.vol R)"
proof -
  let ?tree = "cap_tree X depth_bits R"
  let ?charge = "\<lambda>(B,q). Phi L (G.vol B) (divider.param q)"
  have L: "0 < real L" and d: "1 \<le> d" using G.L_pos diam by simp_all
  have half: "1 \<le> d div 2" using diam by presburger
  have cheap: "real (G.vol B) \<le> Phi L (G.vol B) (divider.param q)" for B and q :: "nat option"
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

abbreviation "grid_search X e \<equiv> seed_search E c D G.vol (G.vol X) L Gr.G1 (capped_count L Gr.G1 (Suc e))"

theorem grid_divisions:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
  defines "As \<equiv> grid_division_trace X e (grid_search X e)"
  shows "grid_next_division X (2^e) (grid_search X e) (last As) = None"
    "length As \<le> Suc (3*e)" "sum_list (map G.vol As) \<le> 4 * G.vol X"
    "real (sum_list (map (grid_division_searches X (2^e)) As))
       \<le> 4 * real 60 * real (8*2^e) * (143/128) * real (G.vol X)"
  unfolding As_def
  by (rule grid_division_trace_bound(1)[OF X inv], rule seed_search_removes, assumption, assumption,
      rule grid_division_trace_bound(2)[OF X inv], rule seed_search_removes, assumption, assumption,
      rule grid_division_trace_bound(3)[OF X inv], rule seed_search_removes, assumption, assumption,
      rule grid_all_division_searches[OF X inv], rule seed_search_removes, assumption, assumption)

end
end
