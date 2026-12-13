section \<open>Summing local peel charges by telescoping the price\<close>
theory Flat_Charge
  imports Capped_Charge
begin

text \<open>The price argument for the earlier division also applies to
the capped reader. State it for any plan satisfying the local credit
bound. The two inequalities travel together through the induction
because both kinds of copies consume the same decrease in price.\<close>

context band_csr
begin

lemma plan_split_price:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and kids: "B.kids_ok P ks"
  defines "F \<equiv> \<lambda>(K,e). reconstruction_price (real L) (real (G.vol K)) (real e)"
  shows "node_credit (G.vol P) d G.vol ks \<le> (143/128)*(F (P,d) - sum_list (map F ks))"
    "12*real L*((\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P)) \<le> F (P,d) - sum_list (map F ks)"
proof -
  let ?v = "\<lambda>x. real (G.vol (fst x))" and ?d = "\<lambda>x. real (snd x)"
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

theorem flat_price:
  fixes width w k M depth_bits :: nat and split :: "nat set \<Rightarrow> nat deep_plan"
    and F :: "nat set \<times> nat \<Rightarrow> real" and v :: "nat set \<times> nat \<Rightarrow> real"
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
    and local: "\<And>A. A \<subseteq> V \<Longrightarrow> call_inv E c A d \<Longrightarrow> B.kids_ok A (deep_children A (split A))"
    and pay: "\<And>A. A \<subseteq> V \<Longrightarrow> call_inv E c A d \<Longrightarrow>
      real (B.peel_mass w A (split A)) \<le>
      real width * node_credit (G.vol A) d G.vol (deep_children A (split A))/(6*real L)"
  defines "F \<equiv> \<lambda>(K,e). reconstruction_price (real L) (real (G.vol K)) (real e)"
    and "v \<equiv> \<lambda>x. real (G.vol (fst x))"
    and "cG \<equiv> (143/128)*(real width/(6*real L))"
  shows "real (B.peel_mass w P (flat_division split G.vol depth_bits M d k P)) \<le>
      cG*(F (P,d) - sum_list (map F (deep_children P (flat_division split G.vol depth_bits M d k P)))) \<and>
    12*real L*(sum_list (map v (deep_children P (flat_division split G.vol depth_bits M d k P))) - v (P,d)) \<le>
      F (P,d) - sum_list (map F (deep_children P (flat_division split G.vol depth_bits M d k P)))"
  using P inv
proof (induction k arbitrary: P)
  case 0
  show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "2^depth_bits*G.vol P \<le> M")
    case True
    then show ?thesis by simp
  next
    case False
    let ?local = "split P" and ?ks = "deep_children P (split P)"
    let ?refine = "\<lambda>K e. if e < d then Deep_Leaf e else flat_division split G.vol depth_bits M d k K"
    let ?piece = "\<lambda>x. deep_children (fst x) (?refine (fst x) (snd x))"
    let ?z = "\<lambda>x. real (B.peel_mass w (fst x) (?refine (fst x) (snd x)))"
    let ?tree = "graft_deep ?refine P ?local"
    let ?child = "\<lambda>f x. sum_list (map f (?piece x))"
    let ?sum = "\<lambda>f. sum_list (map f ?ks)"
    let ?drop = "\<lambda>x. F x - ?child F x"
    let ?p = "F (P,d) - ?sum F"
    have nonempty: "P \<noteq> {}" using False by (auto simp: G.vol_def)
    note kids = local[OF Suc.prems]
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
      using plan_split_price[OF Suc.prems(1) nonempty kids]
      unfolding F_def v_def by auto
    have local_Z: "real (B.peel_mass w P ?local) \<le> cG*?p"
    proof -
      have "real (B.peel_mass w P ?local) \<le> real width*node_credit (G.vol P) d G.vol ?ks/(6*real L)"
        by (rule pay[OF Suc.prems])
      also have "\<dots> \<le> real width*((143/128)*?p)/(6*real L)"
        by (intro divide_right_mono mult_left_mono drop) simp_all
      also have "\<dots> = cG*?p" by (simp add: cG_def mult_ac)
      finally show ?thesis .
    qed
    have concatenated: "sum_list (map f (concat (map g xs))) = (\<Sum>x\<leftarrow>xs. sum_list (map f (g x)))" for f g xs
      by (induction xs) simp_all
    have total: "sum_list (map f (deep_children P ?tree)) = ?sum (?child f)" for f
      by (simp only: graft_deep_children case_prod_unfold concatenated)
    have z_max: "real (B.peel_mass w P ?tree) \<le> real (B.peel_mass w P ?local)+?sum ?z"
    proof -
      have "B.peel_mass w P ?tree \<le> B.peel_mass w P ?local +
          (\<Sum>(K,e)\<leftarrow>?ks. B.peel_mass w K (?refine K e))"
        using B.graft_peel_mass[OF subset_refl Suc.prems(1), of w ?refine ?local] .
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

theorem flat_charge:
  fixes width w t :: nat and tree :: "nat deep_plan" and ks :: "(nat set \<times> nat) list"
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and inv: "call_inv E c P d"
    and ok: "deep_plan_ok E c t P tree"
    and req: "\<forall>(A,e)\<in>set (deep_children P tree). A \<subseteq> P \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv E c A e"
    and empty: "P = {} \<Longrightarrow> tree = Deep_Leaf d"
    and paid: "real (B.peel_mass w P tree) \<le> (143/128)*(real width/(6*real L)) *
      (reconstruction_price L (G.vol P) d - (\<Sum>(K,e)\<leftarrow>deep_children P tree. reconstruction_price (real L) (real (G.vol K)) (real e))) \<and>
      12*real L*((\<Sum>x\<leftarrow>deep_children P tree. real (G.vol (fst x)))-real (G.vol P)) \<le>
         reconstruction_price L (G.vol P) d - (\<Sum>(K,e)\<leftarrow>deep_children P tree. reconstruction_price (real L) (real (G.vol K)) (real e))"
  defines "ks \<equiv> deep_children P tree"
    and "C \<equiv> node_credit (G.vol X) d G.vol ks"
  shows "real (B.peel_mass w P tree) \<le> real width*C/(4*real L)"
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
    using req that unfolding ks_def by blast+
  have ref: "padded_refinement E c t P (map fst ks)"
    unfolding ks_def by (rule deep_plan_padded[OF ok])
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
    have "tree = Deep_Leaf d" by (rule empty[OF True])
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
  have Z: "real (B.peel_mass w P tree) \<le>
      ((143/128)*(real width/(6*real L)))*?drop"
    and Y: "12*real L*(sum_list (map ?v ks)-?v (P,d)) \<le> ?drop"
    using paid unfolding ks_def by (simp_all only: case_prod_unfold fst_conv snd_conv)
  have z: "0 \<le> (143/128)*(real width/(6*real L))" by simp
  have "real (B.peel_mass w P tree) \<le>
    ((143/128)*(real width/(6*real L)))*((13/12)*C)"
    by (rule order_trans[OF Z mult_left_mono[OF detail z]])
  also have "\<dots> \<le> real width*C/(4*real L)"
  proof -
    let ?z = "real width*C/real L"
    have eq: "((143/128)*(real width/(6*real L)))*((13/12)*C) = (1859/9216)*?z"
      using L by (simp add: field_simps; algebra)
    have rhs: "real width*C/(4*real L) = (1/4)*?z" using L by (simp add: field_simps; algebra)
    show ?thesis unfolding eq rhs by (rule mult_right_mono) (use nonneg in simp_all)
  qed
  finally show "real (B.peel_mass w P tree) \<le> real width*C/(4*real L)" .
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

end

context grid_csr
begin

lemma cap_kids_ok:
  assumes "P \<subseteq> V" "call_inv E c P d"
  shows "B.kids_ok P (cap_kids P)"
  using cap_plan_post[OF assms grid_scale] by blast

lemmas cap_price = flat_price[OF _ _ cap_kids_ok cap_local_payment]

theorem cap_frontier_payment:
  fixes depth_bits k :: nat and ks :: "(nat set \<times> nat) list"
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and inv: "call_inv E c P d"
  defines "ks \<equiv> deep_children P (cap_flat X depth_bits k P)"
    and "C \<equiv> node_credit (G.vol X) d G.vol ks"
  shows "real (B.peel_mass cap_peel P (cap_flat X depth_bits k P)) \<le> real Gr.G0*C/(4*real L)"
    "(\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P) \<le> C/(9*real L)"
proof -
  have PV: "P \<subseteq> V" using X P by blast
  note ok = cap_flat_post[where X=X and depth_bits=depth_bits and k=k, OF PV inv]
  note pay = cap_price[where M="G.vol X" and depth_bits=depth_bits and k=k, OF PV inv]
  have empty: "P = {} \<Longrightarrow> cap_flat X depth_bits k P = Deep_Leaf d"
    by (cases k) (simp_all add: G.vol_def)
  show "real (B.peel_mass cap_peel P (cap_flat X depth_bits k P)) \<le> real Gr.G0*C/(4*real L)"
    "(\<Sum>x\<leftarrow>ks. real (G.vol (fst x))) - real (G.vol P) \<le> C/(9*real L)"
    unfolding C_def ks_def
    using flat_charge[OF X P inv conjunct1[OF ok] conjunct2[OF conjunct2[OF ok]] empty pay[unfolded prod.case fst_conv]]
    by blast+
qed

theorem cap_conservation:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "(\<Sum>(K,e)\<leftarrow>deep_children P (cap_flat X depth_bits k P). Phi L (G.vol K) e) \<le> Phi L (G.vol P) d"
proof -
  let ?ks = "deep_children P (cap_flat X depth_bits k P)"
  let ?v = "\<lambda>x. real (G.vol (fst x))"
  let ?phi = "\<lambda>x. Phi (real L) (?v x) (real (snd x))"
  let ?price = "\<lambda>x. reconstruction_price (real L) (?v x) (real (snd x))"
  have credit: "12*real L*(sum_list (map ?v ?ks)-?v (P,d)) \<le>
      ?price (P,d) - sum_list (map ?price ?ks)"
    using cap_price[where M="G.vol X" and depth_bits=depth_bits and k=k, OF P inv]
    unfolding case_prod_unfold by blast
  have price: "sum_list (map ?price ?ks) = 12*real L*(sum_list (map ?phi ?ks)-sum_list (map ?v ?ks))"
    unfolding reconstruction_price_def by (simp only: sum_list_subtractf sum_list_const_mult)
  have L: "0 < 12*real L" using G.L_pos by simp
  have "12*real L * (sum_list (map ?phi ?ks)) \<le> 12*real L * Phi L (G.vol P) d"
    using credit[unfolded price] unfolding reconstruction_price_def fst_conv snd_conv right_diff_distrib by linarith
  then show ?thesis unfolding case_prod_unfold using L by (simp add: comp_def)
qed

end

end
