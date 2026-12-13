section \<open>Paying for the peel of each capped cut\<close>
theory Capped_Charge
  imports Capped_Plan
begin

lemma pick_band_test:
  assumes ch: "capped_pick L T G s hv n = Some (Light_Cut k i)"
  shows "band_cut_test L T G s i"
proof -
  obtain j where a: "hv (s (4*G*Suc j)) \<longrightarrow> Light_Cut k i = Heavy_Block j"
    and b: "\<not> hv (s (4*G*Suc j)) \<longrightarrow> (\<exists>u. List.find (band_cut_test L T G s)
         [4*G*j+G..<4*G*j+3*G] = Some u \<and> Light_Cut k i = Light_Cut j u)"
    by (rule batch_pick_parts[OF ch]) blast
  have "List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i" using a b by auto
  then show ?thesis by (auto dest: find_Some_iff[THEN iffD1])
qed

context band_csr
begin

lemma cap_peel_bound:
  assumes Q: "Q \<subseteq> V" and s: "s \<in> Q"
    and cut: "cap_trial T (points out Q s) = Some (A,B,Z)"
  shows "G.vol Z \<le> G.vol A * (deficit T (G.vol A) * Gr.G0) div (12*L)"
proof -
  interpret S: settled_balls E c Q s out D mass "points out Q s" by (rule divider.traces[OF Q s])
  let ?ps = "points out Q s"
  let ?f = "\<lambda>i. prefix_weight mass ?ps (cap_rad i)"
  obtain i where pick: "cap_index T ?ps = Some i"
    using cut unfolding cap_trial_def by (cases "cap_index T ?ps") auto
  then obtain k where ch: "local_pick L T Gr.G0 ?f Gr.N0 = Some (Light_Cut k i)"
    unfolding cap_index_def by (auto split: option.splits band_choice.splits)
  have A: "A = prefix_ball ?ps (cap_rad i)" and Z: "Z = prefix_band ?ps (cap_rad i) cap_peel"
    using cut unfolding cap_trial_def pick by simp_all
  note k = local_pick_light[OF ch]
  have end_le: "4*Gr.G0*Suc k \<le> cap_shells" by (rule mult_le_mono2) (use k(2) in simp)
  have ib: "i+Gr.G0 \<le> cap_shells" "Gr.G0 \<le> i" using k(3,4) end_le by simp_all
  have lo: "cap_rad (i-Gr.G0)+cap_peel \<le> cap_rad i"
    using grid_step[of D cap_shells "i-Gr.G0" Gr.G0] ib(2) by simp
  have hi: "cap_rad i + cap_peel \<le> cap_rad (i+Gr.G0)" by (rule grid_step)
  have top: "cap_rad (i+Gr.G0) \<le> 2*D" using cap_rad_le[OF ib(1)] by simp
  have eq: "S.vol X = G.vol X" for X by (simp add: G.vol_def)
  have sv: "?f j = G.vol (S.ball (cap_rad j))" if "j \<le> cap_shells" for j
    using S.prefix_facts(2)[of "cap_rad j"] cap_rad_le[OF that] by (simp add: eq)
  have va: "G.vol A = ?f i" using sv[of i] S.prefix_facts(1)[of "cap_rad i"] cap_rad_le[of i] ib by (simp add: A)
  have ib': "i-Gr.G0 \<le> cap_shells" using ib by arith
  have band: "G.vol Z \<le> ?f (i+Gr.G0)-?f (i-Gr.G0)"
    using S.prefix_band_vol[OF lo hi top] sv[OF ib(1)] sv[OF ib'] by (simp add: Z eq)
  show ?thesis unfolding va using band pick_band_test[OF ch] unfolding band_cut_test_def by linarith
qed

lemma cap_charge:
  assumes P: "P \<subseteq> V" and sub: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and cut: "cap_budget_trial P U W s = Band_Cut out A B Z"
  defines "C \<equiv> size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d)"
  shows "A \<subseteq> (if out then U else W)" "real (G.vol Z) \<le> real Gr.G0*C/(6*real L)"
proof -
  let ?Q = "if out then U else W"
  let ?a = "G.vol A" and ?p = "G.vol B" and ?T = "G.vol P"
  have Q: "?Q \<subseteq> P" "s \<in> ?Q" using sub s by auto
  have full: "cap_full P out ?Q s = Side_Light A B Z" by (rule cap_measured(3)[OF P sub s cut])
  have bound: "G.vol Z \<le> ?a * (deficit ?T ?a * Gr.G0) div (12*L)"
    by (rule cap_peel_bound[OF subset_trans[OF Q(1) P] Q(2) cap_full_trial(1)[OF P Q full]])
  have a: "s\<in>A" "A\<subseteq>B" "B\<subseteq>?Q" "?a < (?T+7) div 8"
    and gain: "?p-?a \<le> fraction ?a (bits (?T div ?a) - 1) (24*L)"
    using cap_ok_cases(2)[OF cap_budget_ok[OF P] sub s cut] by blast+
  show "A \<subseteq> ?Q" using a by blast
  have pos: "0 < ?a" using G.vol_pos[of A] a Q P by fastforce
  have ap: "?a \<le> ?p" by (rule G.vol_mono[OF a(2)]) (use a Q P in blast)
  have pad: "24*?p \<le> 25*?a" by (rule integer_light_pad[OF G.vol_le[OF P] G.L_pos gain])
  have quarter: "4*?a \<le> ?T" using a(4) by arith
  have skin: "?p-?a \<le> ?a*deficit ?T ?a div (24*L)" using gain by (simp add: fraction_eq deficit_def)
  note pay = thin_nat_cut_charges[OF pos ap pad quarter B.params_pos(6) bound skin]
  have "C = real ?p*(log 2 (real ?T)-log 2 (real ?p))" unfolding C_def size_diameter_credit_def by simp
  then show "real (G.vol Z) \<le> real Gr.G0*C/(6*real L)" using pay by simp
qed

definition cap_paid where
  "cap_paid P x \<longleftrightarrow> (case x of (A,B,Z) \<Rightarrow> real (G.vol Z) \<le> real Gr.G0 *
     size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d)/(6*real L))"

lemma cap_ledger:
  fixes side :: bool
  assumes run: "band_collect G.vol P (cap_budget_trial P) cs U W = Some (Band_Side side xs R)"
    and sub: "U \<subseteq> P" "W \<subseteq> P" and P: "P \<subseteq> V"
  shows "R \<subseteq> (if side then U else W) \<and>
    G.vol (if side then U else W) = G.vol R + sum_list (map (G.vol \<circ> fst) xs) \<and>
    (\<forall>x\<in>set xs. cap_paid P x)"
using run sub proof (induction cs arbitrary: U W xs)
  case Nil
  then have "xs = [] \<and> R = (if side then U else W)" by (auto split: if_splits)
  then show ?case by simp
next
  case (Cons s ss)
  note run = Cons.prems(1)
  show ?case
  proof (cases "4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P")
    case True
    then have "xs = [] \<and> R = (if side then U else W)" using run by (auto split: if_splits)
    then show ?thesis by simp
  next
    case big: False
    show ?thesis
    proof (cases "s\<in>U\<inter>W")
      case False
      then have "band_collect G.vol P (cap_budget_trial P) ss U W = Some (Band_Side side xs R)" using run big by simp
      then show ?thesis by (rule Cons.IH[OF _ Cons.prems(2,3)])
    next
      case su: True
      show ?thesis
      proof (cases "cap_budget_trial P U W s")
        case Band_Heavy then show ?thesis using run big su by simp
      next
        case (Band_Cut out A B Z)
        note pay = cap_charge[OF P Cons.prems(2,3) su Band_Cut]
        let ?S = "if out then U else W"
        have AS: "A \<subseteq> ?S" "?S \<subseteq> P" using pay(1) Cons.prems(2,3) by auto
        have cut_ok: "cap_paid P (A,B,Z)" using pay(2) by (simp add: cap_paid_def)
        have split: "G.vol ?S = G.vol A + G.vol (?S - A)"
        proof -
          have "G.vol (?S - A) = G.vol ?S - G.vol A" by (rule G.vol_diff) (use AS P in blast)+
          moreover have "G.vol A \<le> G.vol ?S" by (rule G.vol_mono) (use AS P in blast)+
          ultimately show ?thesis by simp
        qed
        let ?rec = "if out then band_collect G.vol P (cap_budget_trial P) ss (U-A) W else band_collect G.vol P (cap_budget_trial P) ss U (W-A)"
        obtain r' where rec: "?rec = Some r'" and j: "join_cut out (A,B,Z) r' = Band_Side side xs R"
          using run big su Band_Cut by (auto split: if_splits)
        obtain xs' where r': "r' = Band_Side side xs' R" and xs: "xs = (if out = side then (A,B,Z)#xs' else xs')"
          using j by (cases r') auto
        show ?thesis
        proof (cases out)
          case True
          have rec1: "band_collect G.vol P (cap_budget_trial P) ss (U-A) W = Some (Band_Side side xs' R)" using rec r' True by simp
          have ih: "R \<subseteq> (if side then U-A else W) \<and>
              G.vol (if side then U-A else W) = G.vol R + sum_list (map (G.vol \<circ> fst) xs') \<and>
              (\<forall>x\<in>set xs'. cap_paid P x)"
            by (rule Cons.IH[OF rec1 _ Cons.prems(3)]) (use Cons.prems(2) in blast)
          show ?thesis using ih xs True split cut_ok by (cases side) (auto simp: comp_def)
        next
          case False
          have rec1: "band_collect G.vol P (cap_budget_trial P) ss U (W-A) = Some (Band_Side side xs' R)" using rec r' False by simp
          have ih: "R \<subseteq> (if side then U else W-A) \<and>
              G.vol (if side then U else W-A) = G.vol R + sum_list (map (G.vol \<circ> fst) xs') \<and>
              (\<forall>x\<in>set xs'. cap_paid P x)"
            by (rule Cons.IH[OF rec1 Cons.prems(2)]) (use Cons.prems(3) in blast)
          show ?thesis using ih xs False split cut_ok by (cases side) (auto simp: comp_def)
        qed
      qed
    qed
  qed
qed

lemma cap_side_charge:
  assumes P: "P \<subseteq> V"
    and run: "band_collect G.vol P (cap_budget_trial P) (sorted_list_of_set P) P P = Some (Band_Side out xs R)"
  defines "C \<equiv> node_credit (G.vol P) d G.vol (map (\<lambda>K. (K,d)) (side_kids out xs R))"
  shows "(\<Sum>x\<leftarrow>side_outs out xs R. real (G.vol (snd x))) - real (G.vol P) \<le> real Gr.G0*C/(6*real L)"
proof -
  let ?v = "\<lambda>K. real (G.vol K)"
  let ?c = "\<lambda>K. size_diameter_credit (real (G.vol P)) (real d) (?v K) (real d)"
  let ?B = "\<lambda>x. fst (snd x)" and ?Z = "snd \<circ> snd"
  let ?Cs = "sum_list (map (\<lambda>x. ?c (?B x)) xs)"
  have ledger: "R \<subseteq> P" "G.vol P = G.vol R + sum_list (map (G.vol \<circ> fst) xs)"
    "\<forall>x\<in>set xs. cap_paid P x"
    using cap_ledger[OF run subset_refl subset_refl P] by simp_all
  have pay: "?v (?Z x) \<le> real Gr.G0*?c (?B x)/(6*real L)" if "x \<in> set xs" for x
    using ledger(3) that by (auto simp: cap_paid_def case_prod_unfold)
  have C: "?Cs \<le> C" unfolding C_def using B.credit_nonneg[OF ledger(1) P]
    by (simp add: comp_def side_kids_sum)
  have mass: "?v P = ?v R + (\<Sum>x\<leftarrow>xs. ?v (fst x))"
    using arg_cong[OF ledger(2), of real] by (simp only: of_nat_add real_sum_list comp_def)
  have outs: "(\<Sum>x\<leftarrow>side_outs out xs R. ?v (snd x)) - ?v P = (\<Sum>x\<leftarrow>xs. ?v (?Z x))"
  proof -
    have f: "(\<Sum>x\<leftarrow>side_outs out xs R. ?v (snd x)) =
      (\<Sum>x\<leftarrow>xs. ?v (fst x)+?v (?Z x)) + ?v R"
      using arg_cong[OF side_outs_sum[of G.vol out xs R], of real]
      by (simp only: real_sum_list of_nat_add comp_def)
    show ?thesis unfolding f mass sum_list_addf by linarith
  qed
  have peel: "(\<Sum>x\<leftarrow>xs. real Gr.G0*?c (?B x)/(6*real L)) = real Gr.G0*?Cs/(6*real L)"
    by (simp only: divide_inverse sum_list_mult_const sum_list_const_mult)
  have Z: "(\<Sum>x\<leftarrow>xs. ?v (?Z x)) \<le> real Gr.G0*?Cs/(6*real L)"
    by (subst peel[symmetric], rule sum_list_mono, rule pay(1))
  show "(\<Sum>x\<leftarrow>side_outs out xs R. ?v (snd x)) - ?v P \<le> real Gr.G0*C/(6*real L)"
    unfolding outs by (rule order_trans[OF Z]) (intro divide_right_mono mult_left_mono C; simp)
qed

end

context thin_grid
begin

lemma thin_peel_charge:
  assumes PV: "P \<subseteq> V" and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P T ori D)"
    and M: "batch_v P \<le> 8*C"
  shows "real (B.peel_mass peel P (thin_plan P T)) \<le> real width*C/(6*real L)"
proof -
  note os = direction_post[where out=True, OF PV big]
  note ins = direction_post[where out=False, OF PV big]
  let ?A = "{v\<in>P. set_height P T True v \<le> threshold_at P T True}"
  let ?Z = "\<lambda>Q out. band peel (set_height P T out) (threshold_at P T out) Q"
  have un: "{v\<in>R. h v \<le> r} \<union> {v\<in>R. r < h v} = R" for R and h :: "nat \<Rightarrow> int" and r by auto
  have z: "G.vol (?Z ?A False) \<le> G.vol (?Z P False)"
    by (rule G.vol_mono) (use PV in \<open>auto simp: band_def\<close>)
  have bound: "B.peel_mass peel P (thin_plan P T) \<le> 2 * (G.vol P div blocks)"
    using z ins(7) os(7) by (simp only: thin_plan_def deep_exact.simps exact_peels_simps verts.simps un
      list.map sum_list.Cons sum_list.Nil append_Nil append_Cons; arith)
  show "real (B.peel_mass peel P (thin_plan P T)) \<le> real width*C/(6*real L)"
    using of_nat_mono[OF bound, where 'a=real] thin_copy_price(1)[OF M] by simp
qed

end

context grid_csr
begin

theorem cap_local_payment:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "real (B.peel_mass cap_peel P (cap_plan P)) \<le>
    real Gr.G0 * node_credit (G.vol P) d G.vol (cap_kids P)/(6*real L)"
proof (cases rule: cap_cases[OF P inv, case_names center side])
  case (center s)
  note plan = cap_center_plan(1)[OF center(1)]
  have kids: "B.kids_ok P (cap_kids P)" using cap_plan_post[OF P inv grid_scale] by blast
  have mono: "real (B.peel_mass cap_peel P (cap_plan P)) \<le> real (B.peel_mass Inner.peel P (cap_plan P))"
    using B.peel_mass_mono[OF subset_refl P cap_width(3), of "cap_plan P"] by (simp only: of_nat_le_iff)
  show ?thesis by (rule order_trans[OF mono]) (unfold plan,
    rule Inner.thin_peel_charge[OF P cap_big[OF center(3)] B.kids_credit[OF P kids[unfolded plan]]])
next
  case (side out xs R)
  let ?O = "side_outs out xs R"
  have ok: "deep_plan_ok E c cap_skin P (cap_plan P)"
    and kids: "cap_kids P = map (\<lambda>K. (K,d)) (side_kids out xs R)"
    and layout: "pieces cap_peel (deep_exact P (cap_plan P)) = map snd ?O"
    using cap_side_plan[OF P side(1)] by (simp_all add: side_outs_pieces)
  have exact: "cut_ok E c (deep_exact P (cap_plan P))" by (rule deep_plan_exact[OF ok subset_refl])
  have mass: "sum_list (map (G.vol \<circ> snd) ?O) = G.vol P + B.peel_mass cap_peel P (cap_plan P)"
    using B.exact_pieces_mass[OF exact, of cap_peel] P by (simp only: layout map_map deep_exact_verts)
  have eq: "real (B.peel_mass cap_peel P (cap_plan P)) =
      (\<Sum>x\<leftarrow>?O. real (G.vol (snd x))) - real (G.vol P)"
    using arg_cong[OF mass, of real] by (simp only: real_sum_list of_nat_add comp_def; linarith)
  show ?thesis unfolding eq kids by (rule cap_side_charge[OF P side(1)])
qed

end
subsection \<open>Summing local peel charges by telescoping the price\<close>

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
