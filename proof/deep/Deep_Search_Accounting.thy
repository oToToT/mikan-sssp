section \<open>Charging the searches in the computed residual division\<close>
theory Deep_Search_Accounting
  imports Deep_Division "Mikan_Staged.Residual_Price"
begin

context residual_division
begin

lemma charge_expanded_work:
  assumes A: "A \<subseteq> X" and charge: "\<And>B. B \<subseteq> X \<Longrightarrow> charge B \<le> factor*vol B"
  shows "expanded_work charge (divide_residual k A s) \<le> factor*expanded_work vol (divide_residual k A s)"
  using A
proof (induction k arbitrary: A s)
  case 0
  show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "s \<noteq> None \<or> 2^tau*vol A \<le> vol X")
    case True
    then show ?thesis by simp
  next
    case False
    have big: "vol X < 2^tau*vol A" using False by simp
    let ?child = "\<lambda>p. divide_residual k (fst p) (snd p)"
    have subX: "fst p \<subseteq> X" if "p \<in> set (divide A)" for p
    proof -
      have "fst p \<subseteq> A" by (rule sub[OF Suc.prems big, of "fst p" "snd p"]) (use that in simp)
      then show ?thesis using Suc.prems by blast
    qed
    have kids: "(\<Sum>p\<leftarrow>divide A. expanded_work charge (?child p)) \<le>
        (\<Sum>p\<leftarrow>divide A. factor*expanded_work vol (?child p))"
      by (rule sum_list_mono) (use Suc.IH[OF subX] in auto)
    have "charge A + (\<Sum>p\<leftarrow>divide A. expanded_work charge (?child p)) \<le>
      factor*vol A + (\<Sum>p\<leftarrow>divide A. factor*expanded_work vol (?child p))"
      by (rule add_mono[OF charge[OF Suc.prems] kids])
    then show ?thesis using False by (simp add: comp_def case_prod_unfold sum_list_const_mult distrib_left)
  qed
qed

end

context band_divider
begin

lemma division_children_price:
  assumes A: "A \<subseteq> V" and inv: "call_inv E c A d" and tr: "trial_ok A (btr A)"
  shows "(\<Sum>(B,q)\<leftarrow>division_children btr A. Phi L (G.vol B) (param q))
      \<le> Phi L (G.vol A) d"
proof -
  let ?kids = "node_kids (band_shape btr A)"
  let ?tag = "\<lambda>(B,e). (B, if e < d then band_center btr A else None)"
  let ?price = "\<lambda>(B,q). Phi L (G.vol B) (param q)"
  note geom = band_shape_geometry[where btr=btr, OF A inv tr]
  have size: "e=d \<or> e=d div 2" if "(B,e) \<in> set ?kids" for B e
  proof -
    show ?thesis using that unfolding band_shape_def
      by (auto simp: band_heavy_node_def Let_def split: option.splits band_cover.splits)
  qed
  have tag: "?price (?tag (B,e)) = Phi L (G.vol B) e" if hit: "(B,e) \<in> set ?kids" for B e
  proof (cases "e < d")
    case True
    then have mid: "e = d div 2" using size[OF hit] by auto
    obtain s where "band_center btr A = Some s" using geom hit True by fastforce
    then show ?thesis using True mid by simp
  next
    case False
    then have "e = d" using size[OF hit] by auto
    then show ?thesis using False by simp
  qed
  have kids: "kids_ok A ?kids" using geom by blast
  have prices: "map (\<lambda>p. ?price (?tag p)) ?kids =
      map (\<lambda>(B,e). Phi (real L) (real (G.vol B)) (real e)) ?kids"
  proof (rule map_cong[OF refl])
    fix x assume hit: "x \<in> set ?kids"
    obtain B e where x: "x = (B,e)" by (cases x)
    show "?price (?tag x) = (\<lambda>(K,k). Phi (real L) (real (G.vol K)) (real k)) x"
      using tag[OF hit[unfolded x]] unfolding x prod.case .
  qed
  have total: "(\<Sum>(B,e)\<leftarrow>?kids. Phi (real L) (real (G.vol B)) (real e))
    \<le> Phi (real L) (real (G.vol A)) (real d)" using kids by blast
  show ?thesis using total unfolding division_children_def map_map comp_def prices .
qed

end

context band_csr
begin

abbreviation "residual_tree X depth_bits R \<equiv>
  residual_division.divide_residual X G.vol depth_bits (B.division_children budget_trial) (8*depth_bits) R None"

theorem band_residual_price:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "(\<Sum>(B,q)\<leftarrow>frontier (residual_tree X depth_bits R). Phi L (G.vol B) (divider.param q))
      \<le> Phi L (G.vol R) d"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  let ?charge = "\<lambda>(B,q). Phi L (G.vol B) (divider.param q)"
  have local: "sum_list (map ?charge (B.division_children budget_trial A)) \<le> ?charge (A,None)" if "A \<subseteq> X" for A
  proof -
    have Av: "A \<subseteq> V" by (rule subset_trans[OF that X])
    have call: "call_inv E c A d" by (rule call_inv_mono[OF inv that G.finite_sub[OF X] order_refl])
    show ?thesis using B.division_children_price[where btr=budget_trial, OF Av call budget_trial_ok[OF Av]] by simp
  qed
  show ?thesis using C.frontier_charge[where charge="?charge" and k="8*depth_bits" and s=None, OF _ R] local by simp
qed

theorem band_residual_mass:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "real (frontier_mass G.vol (residual_tree X depth_bits R)) \<le> (143/128)*real (G.vol R)"
proof -
  let ?tree = "residual_tree X depth_bits R"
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
    using first band_residual_price[OF X inv R, where depth_bits=depth_bits] upper by linarith
qed

theorem band_residual_expanded_work:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "real (expanded_work G.vol (residual_tree X depth_bits R))
    \<le> real (8*depth_bits) * (143/128) * real (G.vol R)"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  let ?tree = "residual_tree X depth_bits R"
  note mass = band_residual_mass[where depth_bits=depth_bits, OF X inv R]
  have work: "expanded_work G.vol ?tree \<le> (8*depth_bits)*frontier_mass G.vol ?tree"
    using C.residual_work[OF R, of "8*depth_bits" None] by blast
  have "real (expanded_work G.vol ?tree) \<le> real (8*depth_bits)*real (frontier_mass G.vol ?tree)"
    using of_nat_mono[OF work, where 'a=real] by (simp only: of_nat_mult)
  also have "\<dots> \<le> real (8*depth_bits)*((143/128)*real (G.vol R))"
    by (rule mult_left_mono[OF mass]) simp
  finally show ?thesis by (simp only: mult.assoc)
qed


theorem budgeted_residual_allowance:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "real (expanded_work (\<lambda>A. band_allowance A (sorted_list_of_set A) A A)
        (residual_tree X depth_bits R))
    \<le> real (26*Suc B.bG+8)*real (8*depth_bits)*(143/128)*real (G.vol R)"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  let ?k = "26*Suc B.bG+8"
  let ?work = "\<lambda>A. band_allowance A (sorted_list_of_set A) A A"
  have counted: "expanded_work ?work (residual_tree X depth_bits R) \<le> ?k*expanded_work G.vol (residual_tree X depth_bits R)"
    by (rule C.charge_expanded_work[OF R]) (rule constructor_allowance[OF subset_trans[OF _ X]])
  have "real(expanded_work ?work (residual_tree X depth_bits R)) \<le> real ?k*real(expanded_work G.vol (residual_tree X depth_bits R))"
    using of_nat_mono[OF counted, where 'a=real] by (simp only: of_nat_mult)
  also have "\<dots> \<le> real ?k * (real(8*depth_bits)*(143/128)*real(G.vol R))"
    by (rule mult_left_mono[OF band_residual_expanded_work[OF X inv R]]) simp
  also have "\<dots> = real ?k * real (8*depth_bits) * (143/128) * real (G.vol R)"
    by (simp only: mult.assoc)
  finally show ?thesis .
qed

end

end
