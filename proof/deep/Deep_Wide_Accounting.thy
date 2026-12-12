section \<open>The wide peels and skins pay for their merges\<close>
theory Deep_Wide_Accounting
  imports Deep_Wide_Stage Deep_Merge_Accounting "Mikan_Staged.Stage_Conservation"
begin

fun wide_pads where
  "wide_pads select [] A = []"
| "wide_pads select (z#zs) A =
    (case select z A of None \<Rightarrow> wide_pads select zs A
     | Some (h,r,out,p) \<Rightarrow>
        (if out then low_pad A h r out p else high_pad A h r out p) #
        wide_pads select zs (after_wide_cut A (Some (h,r,out,p))))"

lemma wide_pad_sum:
  "(\<Sum>(K,e)\<leftarrow>deep_children A (carve_deep select cs A d). f K) =
    f (wide_remainder (\<lambda>z R. after_wide_cut R (select z R)) cs A) + sum_list (map f (wide_pads select cs A))"
  for f :: "'v set \<Rightarrow> 'a::comm_monoid_add"
proof (induction cs arbitrary: A)
  case Nil
  then show ?case by simp
next
  case (Cons z cs)
  show ?case
  proof (cases "select z A")
    case None
    then show ?thesis using Cons.IH[of A] by simp
  next
    case (Some data)
    obtain h r out p where data: "data = (h,r,out,p)" by (cases data) auto
    show ?thesis using Cons.IH[of "after_wide_cut A (Some data)"] Some
      by (cases out) (simp_all add: data add_ac)
  qed
qed

lemma wide_peels_step:
  fixes f :: "'v set \<Rightarrow> 'a::comm_monoid_add"
  assumes "select z A = Some (h,r,out,p)"
  shows "sum_list (map f (exact_peels w (deep_exact A (carve_deep select (z#zs) A d)))) =
    f (band w h r A) +
    sum_list (map f (exact_peels w (deep_exact (after_wide_cut A (Some (h,r,out,p)))
         (carve_deep select zs (after_wide_cut A (Some (h,r,out,p))) d))))"
proof -
  have un: "{v\<in>A. h v \<le> r} \<union> {v\<in>A. r < h v} = A"
    "{v\<in>A. r < h v} \<union> {v\<in>A. h v \<le> r} = A" by auto
  show ?thesis using assms
    by (cases out) (simp_all add: low_pad_def high_pad_def un add_ac)
qed

context settled_balls
begin

lemma selected_wide_payment:
  fixes K R :: "nat set" and C :: real
  assumes gap: "D = 4*gap" and A: "A \<subseteq> U" and pos: "0 < vol U" "0 < L" "0 < G"
    and cap: "4*vol (ball (7*gap)) \<le> vol U" and size: "vol U \<le> 2^L"
    and select: "selected_wide_cut L G e gap A = Some (h,r,out,p)"
  defines "K \<equiv> if out then low_pad A h r out p else high_pad A h r out p"
    and "R \<equiv> after_wide_cut A (Some (h,r,out,p))"
    and "C \<equiv> real (vol K)*(log 2 (real (vol U))-log 2 (real (vol K)))"
  shows "real (vol (band (gap*G div (4*G*wide_blocks L G e)) h r A)) \<le> real G*C/(6*real L)"
    "real (vol K)+real (vol R)-real (vol A) \<le> C/(12*real L)"
proof -
  obtain u where u: "0 < u" "u \<le> vol K" "24*vol K \<le> 25*u" "4*u \<le> vol U"
    "vol R = vol A-u" "vol K-u \<le> u*deficit (vol U) u div (24*L)"
    "vol (band (gap*G div (4*G*wide_blocks L G e)) h r A) \<le> u*(deficit (vol U) u * G) div (12*L)"
    using selected_wide_pad_bound(3)[OF gap A pos cap size select] unfolding K_def R_def by blast
  have K: "K \<subseteq> A" unfolding K_def by (rule selected_wide_pad_bound(1)[OF gap A pos cap size select])
  have "vol K \<le> vol A" by (rule sum_mono2[OF finite_subset[OF A finite] K]) simp
  then have a: "u \<le> vol A" by (rule order_trans[OF u(2)])
  have rem: "real (vol K)+real (vol R)-real (vol A) = real (vol K)-real u"
    unfolding u(5) of_nat_diff[OF a] by linarith
  note pay = thin_nat_cut_charges[OF u(1-4) pos(2) u(7,6)]
  show "real (vol (band (gap*G div (4*G*wide_blocks L G e)) h r A)) \<le> real G*C/(6*real L)"
    unfolding C_def by (rule pay(1))
  show "real (vol K)+real (vol R)-real (vol A) \<le> C/(12*real L)"
    unfolding rem C_def by (rule pay(2))
qed

lemma selected_wide_conservation:
  fixes K R :: "nat set"
  assumes gap: "D = 4*gap" and A: "A \<subseteq> U" and pos: "0 < vol U" "0 < L" "0 < G"
    and cap: "4*vol (ball (7*gap)) \<le> vol U" and size: "vol U \<le> 2^L"
    and select: "selected_wide_cut L G e gap A = Some (h,r,out,p)"
    and d: "1 \<le> d"
  defines "K \<equiv> if out then low_pad A h r out p else high_pad A h r out p"
    and "R \<equiv> after_wide_cut A (Some (h,r,out,p))"
  shows "Phi L (vol K) d + real (vol R)*density L (vol U) d \<le> real (vol A)*density L (vol U) d"
proof -
  let ?rho = "density L (vol U) d"
  have K: "K \<subseteq> A" unfolding K_def by (rule selected_wide_pad_bound(1)[OF gap A pos cap size select])
  have KA: "vol K \<le> vol A" by (rule sum_mono2[OF finite_subset[OF A finite] K]) simp
  have AU: "vol A \<le> vol U" by (rule sum_mono2[OF finite A]) simp
  obtain u where u: "0 < u" "u \<le> vol K" "vol R = vol A-u"
    "vol K-u \<le> u*deficit (vol U) u div (24*L)"
    using selected_wide_pad_bound(3)[OF gap A pos cap size select] unfolding K_def R_def by blast
  have "real (vol U) \<le> real ((2::nat)^L)" using size by (simp only: of_nat_le_iff)
  then have M: "real (vol U) \<le> 2^L" by simp
  have "0 < real (vol U)" using pos(1) by (simp only: of_nat_0_less_iff)
  then have "log 2 (real (vol U)) \<le> log 2 (2^L)" using M by (subst log_le_cancel_iff) auto
  then have ld: "log 2 (real (vol U)) \<le> real L" by (simp add: log_nat_power)
  have thin: "(vol K-u)*(24*L) \<le> u*(bits (vol U div u)-1)" unfolding deficit_def[symmetric]
    by (rule order_trans[OF mult_le_mono1[OF u(4)] div_times_less_eq_dividend])
  have "Phi L (vol K) d \<le> real u*?rho"
    by (rule thin_pad_potential[OF _ d ld u(2) order_trans[OF KA AU] thin]) (use pos in simp)
  then show ?thesis unfolding u(3) of_nat_diff[OF order_trans[OF u(2) KA]]
    by (simp only: left_diff_distrib; linarith)
qed

end

context deep_wide_stage
begin

theorem stored_wide_payments:
  fixes v C :: "nat set \<Rightarrow> real" and w :: nat
  assumes centers: "wide_centers_ok cs" and mass_cap: "sum ((!) mass) P \<le> 2^L" and A: "A \<subseteq> P" and d: "1 \<le> d"
  defines "v \<equiv> \<lambda>K. real (sum ((!) mass) K)"
    and "C \<equiv> \<lambda>K. v K * (log 2 (v P)-log 2 (v K))"
    and "w \<equiv> D div (4*wide_blocks L G e)"
  shows "(\<Sum>K\<leftarrow>exact_peels w (deep_exact A (carve_deep stored_wide_cut cs A d)). v K) \<le>
       (\<Sum>K\<leftarrow>wide_pads stored_wide_cut cs A. real G*C K/(6*real L)) \<and>
    (\<Sum>(K,k)\<leftarrow>deep_children A (carve_deep stored_wide_cut cs A d). v K) - v A \<le>
       (\<Sum>K\<leftarrow>wide_pads stored_wide_cut cs A. C K/(12*real L)) \<and>
    (\<Sum>(K,k)\<leftarrow>deep_children A (carve_deep stored_wide_cut cs A d). Phi (real L) (v K) (real d)) \<le>
       v A*density (real L) (v P) (real d) \<and>
    (\<forall>K\<in>set (wide_pads stored_wide_cut cs A). \<not> K \<subseteq> wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs A)"
  using centers A
proof (induction cs arbitrary: A)
  case Nil
  have m: "sum ((!) mass) A \<le> sum ((!) mass) P" by (rule sum_mono2[OF finite Nil.prems(2)]) simp
  have "v P \<le> real ((2::nat)^L)" unfolding v_def using mass_cap by (simp only: of_nat_le_iff)
  then have M: "v P \<le> 2^L" by simp
  have "0 < v P" unfolding v_def using mass_pos by (simp only: of_nat_0_less_iff)
  then have "log 2 (v P) \<le> log 2 (2^L)" using M by (subst log_le_cancel_iff) auto
  then have log: "log 2 (v P) \<le> real L" by (simp add: log_nat_power)
  have "Phi (real L) (v A) (real d) \<le> v A*density (real L) (v P) (real d)"
    unfolding v_def by (rule thin_pad_potential[OF _ _ log[unfolded v_def] order_refl m]) (use levels d in simp_all)
  then show ?case by simp
next
  case (Cons z cs)
  have tail: "wide_centers_ok cs" using Cons.prems(1) by (simp add: wide_centers_ok_def)
  show ?case
  proof (cases "stored_wide_cut z A")
    case None
    then show ?thesis using Cons.IH[OF tail Cons.prems(2)] by simp
  next
    case (Some data)
    obtain Z u dir where z: "z = (Z,u,dir)" by (cases z) auto
    obtain h r out p where data: "data = (h,r,out,p)" by (cases data) auto
    have u: "u \<in> P"
      and cap: "4*sum ((!) mass) (oriented_ball E c P u dir (7*D)) \<le> sum ((!) mass) P"
      using Cons.prems(1) unfolding z wide_centers_ok_def by simp_all
    interpret S: settled_balls E c P u dir "4*D" mass "pts dir u" by (rule traces[OF u])
    have select: "S.selected_wide_cut L G e D A = Some (h,r,out,p)"
      using Some by (simp add: stored_wide_cut_def z data)
    let ?K = "if out then low_pad A h r out p else high_pad A h r out p"
    let ?R = "after_wide_cut A (Some data)"
    have rem: "?R \<subseteq> P" using Cons.prems(2) by (cases out) (auto simp: data low_pad_def high_pad_def)
    have width: "D*G div (4*G*wide_blocks L G e) = w"
    proof -
      have "4*G*wide_blocks L G e = (4*wide_blocks L G e)*G" by (simp add: mult_ac)
      then show ?thesis unfolding w_def using levels(2) by simp
    qed
    have paid: "v (band w h r A) \<le> real G*C ?K/(6*real L)"
      "v ?K + v ?R-v A \<le> C ?K/(12*real L)"
      using S.selected_wide_payment[OF refl Cons.prems(2) mass_pos levels cap mass_cap select]
      by (simp_all only: v_def C_def data width)
    have phi: "Phi (real L) (v ?K) (real d) + v ?R*density (real L) (v P) (real d) \<le>
        v A*density (real L) (v P) (real d)"
      using S.selected_wide_conservation[OF refl Cons.prems(2) mass_pos levels cap mass_cap select, of "real d"] d
      by (simp add: v_def data)
    have distinct: "\<not> ?K \<subseteq> ?R"
      using S.selected_wide_pad_bound(4)[OF refl Cons.prems(2) mass_pos levels cap mass_cap select] unfolding data .
    have peel: "(\<Sum>K\<leftarrow>exact_peels w (deep_exact A (carve_deep stored_wide_cut (z#cs) A d)). v K) =
      v (band w h r A) + (\<Sum>K\<leftarrow>exact_peels w (deep_exact ?R (carve_deep stored_wide_cut cs ?R d)). v K)"
      unfolding data by (rule wide_peels_step) (rule Some[unfolded data])
    have pads: "wide_pads stored_wide_cut (z#cs) A = ?K # wide_pads stored_wide_cut cs ?R"
      by (simp add: Some data)
    have sum: "(\<Sum>(K,k)\<leftarrow>deep_children A (carve_deep stored_wide_cut (z#cs) A d). f K) =
      f ?K + (\<Sum>(K,k)\<leftarrow>deep_children ?R (carve_deep stored_wide_cut cs ?R d). f K)"
      for f :: "nat set \<Rightarrow> real"
      using Some by (cases out) (simp_all add: data add_ac)
    have ih: "(\<Sum>K\<leftarrow>exact_peels w (deep_exact ?R (carve_deep stored_wide_cut cs ?R d)). v K)
        \<le> (\<Sum>K\<leftarrow>wide_pads stored_wide_cut cs ?R. real G*C K/(6*real L))"
      "(\<Sum>(K,k)\<leftarrow>deep_children ?R (carve_deep stored_wide_cut cs ?R d). v K) - v ?R
        \<le> (\<Sum>K\<leftarrow>wide_pads stored_wide_cut cs ?R. C K/(12*real L))"
      "(\<Sum>(K,k)\<leftarrow>deep_children ?R (carve_deep stored_wide_cut cs ?R d). Phi (real L) (v K) (real d)) \<le>
        v ?R*density (real L) (v P) (real d)"
      using Cons.IH[OF tail rem] by blast+
    have tail_pad: "\<forall>K\<in>set (wide_pads stored_wide_cut cs ?R). \<not> K \<subseteq>
        wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs ?R" using Cons.IH[OF tail rem] by blast
    have rest: "wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs ?R \<subseteq> ?R"
      by (rule carved_remainder_sub)
    show ?thesis
      unfolding peel pads sum
      by (simp only: list.map sum_list.Cons; intro conjI;
          (use paid ih phi in linarith | use distinct tail_pad rest Some in \<open>simp; blast\<close>))
  qed
qed

lemma wide_pad_requests_sum:
  fixes f :: "nat set \<Rightarrow> nat \<Rightarrow> 'a::comm_monoid_add"
  assumes centers: "wide_centers_ok cs" and cap: "sum ((!) mass) P \<le> 2^L" and d: "1 \<le> d"
  shows "(\<Sum>(K,k)\<leftarrow>filter (\<lambda>x. fst x \<noteq> wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs P)
       (deep_children P (carve_deep stored_wide_cut cs P d)). f K k) =
    (\<Sum>K\<leftarrow>wide_pads stored_wide_cut cs P. f K d)"
proof -
  let ?R = "wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs P"
  let ?ks = "deep_children P (carve_deep stored_wide_cut cs P d)"
  let ?ft = "\<lambda>K. if K = ?R then 0 else f K d"
  have e: "snd x = d" if "x \<in> set ?ks" for x
    using wide_children_post[OF centers cap subset_refl, where d=d] that by (cases x) auto
  have nonrest: "K \<noteq> ?R" if "K \<in> set (wide_pads stored_wide_cut cs P)" for K
    using stored_wide_payments[OF centers cap subset_refl d] that by blast
  have "(\<Sum>(K,k)\<leftarrow>filter (\<lambda>x. fst x \<noteq> ?R) ?ks. f K k) = (\<Sum>x\<leftarrow>filter (\<lambda>x. fst x \<noteq> ?R) ?ks. ?ft (fst x))"
    by (rule arg_cong[where f=sum_list], rule map_cong[OF refl]) (use e in \<open>auto simp: case_prod_unfold\<close>)
  also have "\<dots> = (\<Sum>x\<leftarrow>?ks. ?ft (fst x))" by (rule sum_list_map_filter) simp
  also have "\<dots> = (\<Sum>K\<leftarrow>wide_pads stored_wide_cut cs P. ?ft K)"
    using wide_pad_sum[where select=stored_wide_cut and cs=cs and A=P and d=d and f="?ft"]
    unfolding case_prod_unfold by simp
  also have "\<dots> = (\<Sum>K\<leftarrow>wide_pads stored_wide_cut cs P. f K d)"
    by (rule arg_cong[where f=sum_list], rule map_cong[OF refl]) (use nonrest in simp)
  finally show ?thesis .
qed

end

context band_divider
begin

theorem wide_band_bill:
  fixes nd :: band_node and e :: nat
  assumes P: "P \<subseteq> V" and stage: "deep_wide_stage E c P mass D L bG stored_points"
    and centers: "deep_wide_stage.wide_centers_ok E c P mass D cs"
  defines "nd \<equiv> deep_wide_stage.wide_node E c P mass D L bG e cs d"
    and "C \<equiv> (\<Sum>K\<leftarrow>wide_pads (deep_wide_stage.stored_wide_cut E c P mass D L bG e) cs P.
          size_diameter_credit (real (G.vol P)) (real d) (real (G.vol K)) (real d))"
  shows "real (merge_bill G.vol nd) \<le>
    real (Suc (inner_limit nd))*(2*(real bG*C/(6*real L))+C/(12*real L)) +
    real (Suc (outer_limit nd))*(2*real (G.vol P)+real bG*C/(6*real L))"
proof -
  interpret W: deep_wide_stage E c P mass D L bG e stored_points by (rule stage)
  let ?plan = "carve_deep W.stored_wide_cut cs P d" and ?n = "wide_blocks L bG e"
  let ?w = "D div (4*?n)" and ?t = "Suc (D div (4*bG*?n))"
  let ?pads = "wide_pads W.stored_wide_cut cs P"
  let ?credit = "\<lambda>K. size_diameter_credit (real (G.vol P)) (real d) (real (G.vol K)) (real d)"
  have plan: "deep_plan_ok E c ?t P ?plan" by (rule W.wide_stage_post(2)[OF centers])
  have size: "sum ((!) mass) P \<le> 2^L" using G.vol_le[OF P] unfolding G.vol_def .
  have d: "1 \<le> d" using diam by simp
  have eq: "?credit K = real (G.vol K)*(log 2 (real (G.vol P))-log 2 (real (G.vol K)))" for K
    by (simp add: size_diameter_credit_def)
  have rates: "(\<Sum>K\<leftarrow>?pads. real bG*?credit K/(6*real L)) = real bG*C/(6*real L)"
    "(\<Sum>K\<leftarrow>?pads. ?credit K/(12*real L)) = C/(12*real L)"
    unfolding C_def by (simp_all only: divide_inverse sum_list_mult_const sum_list_const_mult)
  note pay = W.stored_wide_payments[OF centers size subset_refl d]
  have ch: "(\<Sum>K\<leftarrow>exact_peels ?w (deep_exact P ?plan). real (G.vol K)) \<le> real bG*C/(6*real L)"
    using conjunct1[OF pay, unfolded rates(1)[unfolded eq, unfolded G.vol_def]] unfolding G.vol_def .
  have pad: "(\<Sum>x\<leftarrow>deep_children P ?plan. real (G.vol (fst x)))-real (G.vol P) \<le> C/(12*real L)"
    using conjunct1[OF conjunct2[OF pay], unfolded rates(2)[unfolded eq, unfolded G.vol_def]]
    unfolding G.vol_def case_prod_unfold .
  have peel: "real (peel_mass ?w P ?plan) \<le> real bG*C/(6*real L)" using ch by (simp only: real_sum_list)
  have node: "nd = deep_band_node P ?plan ?t ?w (128*(4*bG*?n)) (512*?n)"
    by (simp add: nd_def W.wide_node_def Let_def)
  have limits: "inner_limit nd = 128*(4*bG*?n)" "outer_limit nd = 512*?n"
    by (simp_all add: node deep_band_node_def)
  show ?thesis
    apply (subst limits(1), subst limits(2))
    unfolding node by (rule deep_merge_bill_real_bound[OF P plan peel pad])
qed

end

end
