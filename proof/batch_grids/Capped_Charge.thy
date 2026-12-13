section \<open>Paying for the peel of every retained cut\<close>
theory Capped_Charge
  imports Capped_Plan
begin

lemma pick_band_test:
  assumes ch: "local_pick L T G s n = Some (Light_Cut k i)"
  shows "band_cut_test L T G s i"
proof -
  obtain j where a: "(T+7) div 8 \<le> s (4*G*Suc j) \<longrightarrow> Light_Cut k i = Heavy_Block j"
    and b: "\<not> (T+7) div 8 \<le> s (4*G*Suc j) \<longrightarrow> (\<exists>u. List.find (band_cut_test L T G s)
         [4*G*j+G..<4*G*j+3*G] = Some u \<and> Light_Cut k i = Light_Cut j u)"
    by (rule choose_band_parts[OF ch]) blast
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
    "real (skin_extra (G.vol P) (G.vol A)) \<le> real Gr.G0*C/(6*real L)"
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
  then show "real (G.vol Z) \<le> real Gr.G0*C/(6*real L)"
    "real (skin_extra (G.vol P) (G.vol A)) \<le> real Gr.G0*C/(6*real L)"
    using pay thin_nat_cut_charges(1)[where G=Gr.G0, OF pos ap pad quarter B.params_pos(6) order_refl skin]
    by simp_all
qed
lemma lifts_credit:
  assumes P: "P \<subseteq> V" and R: "R \<subseteq> P" and ne: "R\<noteq>{}"
  shows "node_credit (G.vol R) d G.vol ks \<le> node_credit (G.vol P) d G.vol ks"
proof -
  have lg: "log 2 (real (G.vol R)) \<le> log 2 (real (G.vol P))"
    using G.vol_mono[OF R P] G.vol_pos[OF subset_trans[OF R P] ne] by simp
  show ?thesis unfolding case_prod_unfold size_diameter_credit_def by (rule sum_list_mono, rule mult_left_mono) (use lg in linarith, simp)
qed

lemma exact_local_mass:
  assumes rv: "R\<subseteq>V" and ok: "deep_plan_ok E c cap_skin R plan"
  shows "sum_list (map G.vol (pieces cap_peel (deep_exact R plan))) =
     G.vol R + B.peel_mass cap_peel R plan"
  using B.exact_pieces_mass[OF deep_plan_exact[OF ok subset_refl], of cap_peel] rv
  by (simp only: deep_exact_verts)

lemma cap_sweep_time:
  assumes P: "P\<subseteq>V" and R: "R\<subseteq>P"
  shows "cap_allowance P ss R \<le> length ss * (6*G.vol P) + 2*G.vol P"
  using R
proof (induction ss arbitrary: R)
  case Nil then show ?case by (simp add: cap_allowance_def)
next
  case (Cons s ss)
  show ?case
  proof (cases "s\<in>R")
    case False
    then show ?thesis using Cons.IH[OF Cons.prems] by (simp add: cap_allowance_def split: if_splits)
  next
    case True
    have sr: "s\<in>R\<inter>R" using True by simp
    note spend = cap_measured(1)[OF P Cons.prems Cons.prems sr]
    have sub: "R-A\<subseteq>P" for A using Cons.prems by blast
    show ?thesis
    proof (cases "cap_budget_trial P R R s")
      case Band_Heavy
      show ?thesis using spend True by (simp add: Band_Heavy cap_allowance_def split: if_splits)
    next
      case (Band_Cut out A B Z)
      have r: "cap_allowance P ss (R-A) \<le> length ss * (6*G.vol P) + 2*G.vol P" by (rule Cons.IH[OF sub])
      show ?thesis using spend True r by (simp add: Band_Cut cap_allowance_def split: if_splits; arith)
    qed
  qed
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

context band_csr
begin

abbreviation "chain_credit P R tr \<equiv> node_credit (G.vol P) d G.vol (chain_kids P R tr)"
abbreviation "chain_fee P R tr \<equiv> real Gr.G0 * chain_credit P R tr / (6*real L)"
abbreviation "chain_peel R P tr \<equiv> B.peel_mass cap_peel R (chain_plan P R tr)"

lemma chain_cut_mass:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and scale: "32*D\<le>d"
    and R: "R\<subseteq>P" and s: "s\<in>R" and cut: "cap_budget_trial P R R s = Band_Cut out A B Z"
    and good: "valid_chain P (R-A) tr"
  shows "G.vol R = G.vol A + G.vol (R-A)"
    "chain_peel R P (Local_Cut s out A B Z tr) = G.vol Z + chain_peel (R-A) P tr"
proof -
  have rv: "R\<subseteq>V" using R P by blast
  have sub: "R-A\<subseteq>P" using R by blast
  have ar: "A\<subseteq>R" using light_data[OF P R s cut] by blast
  show mass: "G.vol R = G.vol A + G.vol (R-A)" using G.vol_diff[OF ar rv] G.vol_mono[OF ar rv] by arith
  note geom = chain_cut[where tr=tr, OF P R s cut]
  note ok = conjunct1[OF valid_chain_post[OF P inv scale sub good]]
  note first = exact_local_mass[OF rv geom(1)[OF ok]]
  note row = exact_local_mass[OF subset_trans[OF sub P] ok]
  show "chain_peel R P (Local_Cut s out A B Z tr) = G.vol Z + chain_peel (R-A) P tr"
    using first[unfolded geom(3)] row mass
    by (cases out; simp only: if_True if_False list.map map_append sum_list.Cons sum_list.Nil sum_list_append; linarith)
qed

lemma chain_pay:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and scale: "32*D\<le>d" and R: "R\<subseteq>P"
    and good: "valid_chain P R tr"
  shows "real (chain_peel R P tr) \<le> chain_fee P R tr \<and>
    real (chain_work P R tr) \<le> 8*real (G.vol P) + 12*(real (G.vol R) + chain_fee P R tr)"
  using R good
proof (induction tr arbitrary: R)
  case (Local_Stop X q)
  note sub = Local_Stop.prems(1)
  show ?case
  proof (cases q)
    case None
    have pay: "0 \<le> chain_fee P R (Local_Stop X None)"
      by (intro divide_nonneg_nonneg mult_nonneg_nonneg) (simp_all add: B.credit_nonneg[OF sub P])
    show ?thesis using pay by (simp only: None chain_plan.simps chain_work.simps deep_exact.simps exact_peels_simps list.map sum_list.Nil of_nat_0; simp)
  next
    case (Some s)
    have s: "s\<in>R" "cap_budget_trial P R R s = Band_Heavy" using Local_Stop.prems(2) Some by simp_all
    note h = common_heavy[OF P sub s]
    note rv = subset_trans[OF sub P]
    note kids = chain_heavy_kids[OF P inv scale sub s(1) h]
    have ne: "R\<noteq>{}" using s(1) by blast
    let ?ks = "deep_children R (Inner.thin_plan R {s})"
    have cr: "real (G.vol R) \<le> 8 * node_credit (G.vol P) d G.vol ?ks"
      by (rule order_trans[OF B.kids_credit[OF rv kids]]) (intro mult_left_mono lifts_credit[OF P sub ne]; simp)
    have price: "real (B.peel_mass cap_peel R (Inner.thin_plan R {s})) \<le>
      real Gr.G0 * node_credit (G.vol P) d G.vol ?ks / (6*real L)"
      by (rule order_trans[OF _ Inner.thin_peel_charge[OF rv cap_big[OF h] cr]])
         (simp only: of_nat_le_iff, rule B.peel_mass_mono[OF subset_refl rv cap_width(3)])
    have sr: "s\<in>R\<inter>R" using s by simp
    have spent: "real (cap_spent P R R s) \<le> 6*real (G.vol P)"
      using of_nat_mono[OF cap_measured(1)[OF P sub sub sr], where 'a=real] by simp
    have nn: "0 \<le> real (B.peel_mass cap_peel R (Inner.thin_plan R {s}))" by simp
    have rn: "0 \<le> real (G.vol R)" by simp
    show ?thesis using price spent nn rn
      by (simp only: Some chain_plan.simps chain_work.simps of_nat_add of_nat_mult of_nat_numeral distrib_left simp_thms; linarith)
  qed
next
  case (Local_Cut s out A B Z tr)
  let ?u = "Local_Cut s out A B Z tr"
  let ?F = "real Gr.G0 * size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d) / (6*real L)"
  note R = Local_Cut.prems(1)
  have good: "s\<in>R" "cap_budget_trial P R R s = Band_Cut out A B Z" "valid_chain P (R-A) tr"
    using Local_Cut.prems(2) by simp_all
  have sr: "s\<in>R\<inter>R" using good by simp
  have sub: "R-A\<subseteq>P" using R by blast
  note ih = Local_Cut.IH[OF sub good(3)]
  note m = chain_cut_mass[OF P inv scale R good]
  note add = chain_cut(2)[where tr=tr, OF P R good(1,2)]
  note pay = cap_charge[OF P R R sr good(2)]
  have fee: "chain_fee P R ?u = ?F + chain_fee P (R-A) tr"
    by (simp only: add split: if_splits; simp add: distrib_left add_divide_distrib add.commute)
  have spent: "real (cap_spent P R R s) \<le> 12*(real (G.vol A)+?F)"
  proof -
    have "real (cap_spent P R R s) \<le> real (12*settled_limit P A)"
      by (simp only: of_nat_le_iff cap_measured(2)[OF P R R sr good(2)])
    also have "\<dots> \<le> 12*(real (G.vol A)+?F)"
      by (simp only: of_nat_mult of_nat_add of_nat_numeral; intro mult_left_mono add_left_mono pay(3); simp)
    finally show ?thesis .
  qed
  have mass: "real (G.vol R) = real (G.vol A) + real (G.vol (R-A))"
    using arg_cong[OF m(1), of real] by simp
  show ?case using ih spent pay(2) mass by (simp only: m(2) fee chain_work.simps of_nat_add distrib_left; intro conjI; linarith)
qed

lemma cap_search_charge:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and scale: "32*D\<le>d"
  shows "real (cap_allowance P (sorted_list_of_set P) P) \<le>
      20*real (G.vol P) + 12*(real Gr.G0 * node_credit (G.vol P) d G.vol (deep_children P (cap_plan P))/(6*real L))"
  using conjunct2[OF chain_pay[OF P inv scale subset_refl collection_valid[OF P]]]
  by (simp only: cap_plan_def cap_allowance_def distrib_left; linarith)

end

context grid_csr
begin

theorem cap_local_payment:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
  shows "real (B.peel_mass cap_peel P (cap_plan P)) \<le>
    real Gr.G0 * node_credit (G.vol P) d G.vol (cap_kids P)/(6*real L)"
  unfolding cap_plan_def by (rule conjunct1[OF chain_pay[OF P inv grid_scale subset_refl collection_valid[OF P]]])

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
