section \<open>Combining the two merge budgets and the divisions\<close>
theory Batch_Charges
  imports Batch_Decision
begin

text \<open>In the first pair of terms we count an accepted residual division.
  For a heavy ending these terms vanish. The remaining terms include all
  wide cuts and, if present, the heavy ending. They can share an upper
  bound using J + H blocks and at most two copies of the parent mass.\<close>

definition batch_merge_units :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
    real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "batch_merge_units N W G M R Y X P Z =
     N * (2 * R+Y) + N * G * (2 * Y+X) + W * (2 * (2 * M)+P) + W * G * (2 * P+Z)"

lemma batch_merge_price:
  fixes L N W G t b M R Y X P Z C :: real
  assumes pos: "0 < L" "0 < b" "1 \<le> t" "1 \<le> G"
    and nn: "0 \<le> C" "0 \<le> N" "0 \<le> W"
    and tol: "t * R \<le> 4 * C + M" "M \<le> 8 * C"
    and div: "Y \<le> G * C/(4 * L)" "X \<le> C/(9 * L)"
    and wide: "P \<le> G * C/(6 * L)" "Z \<le> C/(12 * L)"
    and knobs: "b * N \<le> 87 * L" "b * t * W \<le> 27 * L" "t * G^2 \<le> L"
  shows "batch_merge_units N W G M R Y X P Z \<le> 9360 * L * C / (b * t)"
proof -
  have cp: "C \<le> 12 * C" using nn by linarith
  have r: "t * R \<le> 12 * C" and more: "2 * M \<le> 8 * (12 * C + C)" using nn tol by (simp only: distrib_left; linarith)+
  have y: "Y \<le> G * (12*C)/(4 * L)"
    by (rule order_trans[OF div(1)], intro divide_right_mono mult_left_mono cp) (use pos in linarith)+
  have x: "X \<le> 12*C/(9*L)"
    by (rule order_trans[OF div(2)], intro divide_right_mono cp) (use pos in linarith)
  have t: "0 < t" and c: "0 \<le> 12 * C" using pos nn by linarith+
  have "batch_merge_units N W G M R Y X P Z \<le>
      (261 + 17 * 27) * L * (12 * C + C)/(b * t)"
    unfolding batch_merge_units_def
    by (rule deep_merge_budget[OF pos(1,2) t c nn pos(4) r y x wide more knobs pos(3)]) simp
  also have "\<dots> = 9360 * L * C / (b * t)" by (rule arg_cong[where f="\<lambda>y. y/(b*t)"]) algebra
  finally show ?thesis .
qed

lemma batch_search_charge:
  fixes b t G L q D M C :: real
  assumes pos: "0 < b" "1 \<le> t" "1 \<le> G" "0 \<le> q" "0 \<le> M" "0 \<le> L"
    and size: "M \<le> 8*C"
    and charge: "D \<le> 4 * (26*(G+1)+8) * (8*t) * (143/128) * M"
    and depth: "b*t*(t*G*q) \<le> 16 * L"
  shows "2*q*(D+32*M) \<le> 640000 * L * C / (b*t)"
proof -
  have tg: "1 \<le> t*G" using mult_mono[OF pos(2,3)] pos by simp
  have a: "26*(G+1)+8 \<le> 60*G" using pos by (simp only: distrib_left; linarith)
  have d: "D \<le> 4 * (60*G) * (8*t) * (143/128) * M"
    by (rule order_trans[OF charge], intro mult_left_mono mult_right_mono a) (use pos in linarith)+
  have "M \<le> t*G*M" using mult_right_mono[OF tg pos(5)] by simp
  moreover have "4*(60*G)*(8*t)*(143/128)*M = 2145*t*G*M" by algebra
  ultimately have "D+32*M \<le> 2500*t*G*M" using d pos(5) by (simp only: mult.assoc; linarith)
  then have "2*q*(D+32*M) \<le> 2*q*(2500*t*G*M)" by (rule mult_left_mono) (use pos in simp)
  also have "\<dots> = 5000 * M * (t*G*q)" by algebra
  finally have cost: "2*q*(D+32*M) \<le> 5000 * M * (t*G*q)" .
  have tp: "0 < b*t" using pos by simp
  have "2*q*(D+32*M) * (b*t) \<le> 5000 * M * (t*G*q) * (b*t)"
    by (rule mult_right_mono[OF cost less_imp_le[OF tp]])
  also have "\<dots> = 5000 * M * (b*t*(t*G*q))" by algebra
  also have "\<dots> \<le> 5000 * M * (16*L)"
    by (rule mult_left_mono[OF depth]) (use pos in simp)
  also have "\<dots> \<le> 5000 * (8*C) * (16*L)"
    by (rule mult_right_mono[OF mult_left_mono[OF size]]) (use pos in simp_all)
  also have "\<dots> = 640000 * L * C" by algebra
  finally show ?thesis by (simp only: pos_le_divide_eq[OF tp])
qed

context batch_parameters
begin

abbreviation "local_blocks \<equiv> band_blocks L G b (7*b)"
abbreviation "outer_blocks \<equiv> capped_count L G (Suc e) + 24*x^6"

lemma parameter_charges:
  "b*local_blocks \<le> 87*L" "b*tau*outer_blocks \<le> 27*L"
  "1 \<le> G" "1 \<le> L"
proof -
  show "b*local_blocks \<le> 87*L" by (rule band_parameter_bounds(2)[OF x L G refl])
  show "b*tau*outer_blocks \<le> 27*L" using batch_wide_budget batch_search_price(2)
    by (simp only: distrib_left; linarith)
  show "1 \<le> G" "1 \<le> L" using x_large unfolding G L by simp_all
qed

theorem batch_call_price:
  fixes M C R Y X P Z D :: real
  assumes nn: "0 \<le> M" "0 \<le> C"
    and tol: "real tau * R \<le> 4*C+M" "M \<le> 8*C"
    and div: "Y \<le> real G * C/(4*real L)" "X \<le> C/(9*real L)"
    and wide: "P \<le> real G * C/(6*real L)" "Z \<le> C/(12*real L)"
    and searches: "D \<le> 4 * real (26*Suc G+8) * real (8*tau) * (143/128) * M"
  shows "513 * batch_merge_units (real local_blocks) (real outer_blocks) (real G) M R Y X P Z
      + 2 * real (x^4) * (D+32*M) \<le> 5441680 * real L / (real b * real tau) * C"
proof -
  have p: "0 < real L" "0 < real b" "1 \<le> real tau" "1 \<le> real G"
    using b tau_large parameter_charges(3,4) by simp_all
  have merges: "batch_merge_units (real local_blocks) (real outer_blocks) (real G) M R Y X P Z
      \<le> 9360 * real L * C / (real b * real tau)"
    by (rule batch_merge_price[OF p nn(2) _ _ tol div wide])
      (use of_nat_mono[OF parameter_charges(1), where 'a=real]
        of_nat_mono[OF parameter_charges(2), where 'a=real]
        of_nat_mono[OF batch_grid_budget(1), where 'a=real]
        in \<open>simp_all only: of_nat_mult of_nat_numeral of_nat_power; simp_all\<close>)+
  have search: "2 * real (x^4) * (D+32*M) \<le> 640000 * real L * C / (real b * real tau)"
    by (rule batch_search_charge[OF p(2-4) _ nn(1) _ tol(2)])
      (use searches of_nat_mono[OF batch_search_price(1), where 'a=real]
        in \<open>simp_all only: of_nat_mult of_nat_numeral of_nat_add of_nat_Suc; simp_all\<close>)+
  show ?thesis using merges search by (simp only: divide_inverse mult_ac; linarith)
qed

text \<open>The local hypotheses below are stated for a tree with the
  small band subtrees contracted to leaves. Scaling both coefficients
  and the denominator in the deep tree lemma by tau allows their
  larger leaf price. The bound still holds when the root is a leaf.\<close>

theorem batch_scale_price:
  fixes mass diam work R Y X P Z D :: "'v call \<Rightarrow> real" and F :: real
  assumes F: "0 \<le> F"
    and sizes: "\<And>s. s \<in> subtrees tree \<Longrightarrow> 1 \<le> mass s \<and> log 2 (mass s) \<le> real L \<and>
      1 \<le> diam s \<and> log 2 (diam s) \<le> 3 * real L"
    and smaller: "\<And>s i. s \<in> subtrees tree \<Longrightarrow> i \<in> set (children s) \<Longrightarrow>
      mass i \<le> mass s \<and> diam i \<le> diam s"
    and cover: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      mass s \<le> sum_list (map mass (children s))"
    and conserve: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      (\<Sum>i\<leftarrow>children s. Phi (real L) (mass i) (diam i)) \<le> Phi (real L) (mass s) (diam s)"
    and leaf: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow>
      work s \<le> F * real tau * real L * mass s"
    and costs: "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      let C = (\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i)) in
        mass s \<le> 8*C \<and> real tau * R s \<le> 4*C + mass s \<and>
        Y s \<le> real G * C/(4*real L) \<and> X s \<le> C/(9*real L) \<and>
        P s \<le> real G * C/(6*real L) \<and> Z s \<le> C/(12*real L) \<and>
        D s \<le> 4 * real (26*Suc G+8) * real (8*tau) * (143/128) * mass s \<and>
        work s \<le> 513 * batch_merge_units (real local_blocks) (real outer_blocks) (real G)
          (mass s) (R s) (Y s) (X s) (P s) (Z s) + 2 * real (x^4) * (D s+32 * mass s)"
  shows "tsum work tree \<le> 6 * (5441680+F) * mass tree * real x^15 / sqrt (real b)"
proof -
  let ?t = "real tau" and ?b = "real b" and ?L = "real L"
  let ?k = "5441680::real"
  have pos: "1 \<le> ?L" "0 < ?b" "0 < ?t" using parameter_charges(4) b tau_large by simp_all
  have tt: "0 < ?t * ?t" using pos by simp
  have room: "?b * (?t * ?t) \<le> ?L" using of_nat_mono[OF batch_search_price(3), where 'a=real]
    by (simp only: of_nat_mult mult.assoc)
  have a: "0 \<le> ?k * ?t" and f: "0 \<le> F * ?t" using F by simp_all
  have "tsum work tree \<le> 3 * (?k*?t + F*?t) * mass tree * ?L^2/(?b*(?t*?t))"
  proof (rule deep_scale_budget[where mass=mass and diam=diam, OF pos(1,2) tt room a f])
    show "\<And>s. s \<in> subtrees tree \<Longrightarrow> 1 \<le> mass s \<and> log 2 (mass s) \<le> ?L \<and>
      1 \<le> diam s \<and> log 2 (diam s) \<le> 3*?L" by (rule sizes)
    show "\<And>s i. s \<in> subtrees tree \<Longrightarrow> i \<in> set (children s) \<Longrightarrow> mass i \<le> mass s \<and> diam i \<le> diam s"
      by (rule smaller)
    show "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow> mass s \<le> sum_list (map mass (children s))"
      by (rule cover)
    show "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s \<noteq> [] \<Longrightarrow>
      (\<Sum>i\<leftarrow>children s. Phi ?L (mass i) (diam i)) \<le> Phi ?L (mass s) (diam s)" by (rule conserve)
    show "\<And>s. s \<in> subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow> work s \<le> F * ?t * ?L * mass s"
      by (rule leaf)
    fix s assume at: "s \<in> subtrees tree" "children s \<noteq> []"
    let ?C = "(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
    have nn: "0 \<le> mass s" "0 \<le> ?C"
      using sizes[OF at(1)] costs[OF at, unfolded Let_def] by (elim conjE; linarith)+
    have eq: "?k*?t*?L/(?b*(?t*?t)) = ?k*?L/(?b*?t)" using pos by (simp add: field_simps)
    have local: "work s \<le> 513 * batch_merge_units (real local_blocks) (real outer_blocks) (real G)
        (mass s) (R s) (Y s) (X s) (P s) (Z s) + 2 * real (x^4) * (D s+32 * mass s)"
      using costs[OF at, unfolded Let_def] by blast
    show "work s \<le> ?k*?t*?L/(?b*(?t*?t)) * ?C"
      unfolding eq by (rule order_trans[OF local batch_call_price[OF nn]])
        (use costs[OF at, unfolded Let_def] in blast)+
  qed
  also have "\<dots> = 3 * (?k+F) * mass tree * (?L^2/(?b*?t))"
    using pos by (simp add: field_simps; algebra)
  also have "\<dots> \<le> 3 * (?k+F) * mass tree * (2 * real x^15 / sqrt ?b)"
    by (rule mult_left_mono[OF batch_rate], intro mult_nonneg_nonneg)
      (use F sizes[of tree, OF subtrees_self] in linarith)+
  also have "\<dots> = 6 * (?k+F) * mass tree * real x^15 / sqrt ?b" by (simp add: divide_inverse mult_ac)
  finally show ?thesis .
qed

end


ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_csr.batch_divisions band_csr.tolerate_frontier
      band_csr.target_decision seeded_middle batch_exponent_choice
      batch_parameters.batch_call_price batch_parameters.batch_scale_price}) then ()
  else error "A batched split theorem depends on an oracle"
\<close>

end
