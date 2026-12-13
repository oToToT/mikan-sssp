section \<open>Charging the merges of a cut tree\<close>
theory Deep_Merge_Accounting
  imports Deep_Layout "Mikan_Band.Band_Bill"
begin

definition exact_peels where
  "exact_peels w tr = map snd (filter (\<lambda>z. fst z = None) (tagged_pieces w tr))"

lemma exact_peels_simps[simp]:
  "exact_peels w (Leaf A) = []"
  "exact_peels w (Cut h r lo hi) =
       exact_peels w lo @ band w h r (verts lo \<union> verts hi) # exact_peels w hi"
proof -
  show "exact_peels w (Leaf A) = []" by (simp add: exact_peels_def)
  have shift: "map snd (filter (\<lambda>z. fst z = None) (map (map_prod (map_option f) id) xs)) =
      map snd (filter (\<lambda>z. fst z = None) xs)" for xs and f :: "nat \<Rightarrow> nat"
    by (induction xs) (auto simp: map_prod_def split: prod.splits)
  show "exact_peels w (Cut h r lo hi) =
      exact_peels w lo @ band w h r (verts lo \<union> verts hi) # exact_peels w hi"
    unfolding exact_peels_def by (simp add: shift)
qed

lemma exact_peel_sub:
  assumes "A \<in> set (exact_peels w tr)"
  shows "A \<subseteq> verts tr"
proof -
  have mem: "A \<in> set (pieces w tr)"
    using assms unfolding exact_peels_def tagged_pieces_sets[symmetric] by force
  then obtain i where i: "i < length (pieces w tr)" "A = pieces w tr ! i" by (auto simp: in_set_conv_nth)
  show ?thesis unfolding i(2) by (rule pieces_sub[OF i(1)])
qed

lemma thin_cut_charges:
  fixes a p M f L G z :: real
  assumes core: "0 < a" "a \<le> p" "24*p \<le> 25*a" "4*a \<le> M"
    and f: "f \<le> log 2 (M/a)" and lg: "0 < L" "0 \<le> G"
    and peel: "z \<le> a*f*G/(12*L)" and skin: "p-a \<le> a*f/(24*L)"
  defines "C \<equiv> p*(log 2 M-log 2 p)"
  shows "z \<le> G*C/(6*L)" "p-a \<le> C/(12*L)"
proof -
  have M: "0 < M" using core by arith
  have p: "0 < p" using core by arith
  have logM: "log 2 (M/a) = log 2 M-log 2 a" using M core(1) by (simp add: log_divide)
  have "log 2 (4::real) \<le> log 2 (M/a)" using core by (simp add: field_simps)
  moreover have "log 2 (4::real) = 2" by (simp add: log_nat_power[of 2 2 2, simplified] numeral_eq_Suc)
  ultimately have two: "2 \<le> log 2 (M/a)" by simp
  have p2: "p \<le> 2*a" using core by linarith
  have "log 2 p \<le> log 2 (2*a)" using p p2 by simp
  then have plus: "log 2 p \<le> log 2 a+1" using core(1) by (simp add: log_mult)
  have gap: "log 2 (M/a)/2 \<le> log 2 M-log 2 p" using two logM plus by linarith
  have pos: "0 \<le> log 2 (M/a)/2" using two by simp
  have "a*f \<le> a*log 2 (M/a)" by (rule mult_left_mono[OF f]) (use core in simp)
  also have "\<dots> = 2*(a*(log 2 (M/a)/2))" by simp
  also have "\<dots> \<le> 2*C" unfolding C_def
    by (rule mult_left_mono[OF mult_mono[OF core(2) gap _ pos]]) (use p in simp_all)
  finally have credit: "a*f \<le> 2*C" .
  have "z \<le> (2*C)*G/(12*L)"
    by (rule order_trans[OF peel divide_right_mono[OF mult_right_mono[OF credit lg(2)]]]) (use lg in simp)
  then show "z \<le> G*C/(6*L)" by (simp add: mult_ac)
  have "p-a \<le> (2*C)/(24*L)" by (rule order_trans[OF skin divide_right_mono[OF credit]]) (use lg in simp)
  then show "p-a \<le> C/(12*L)" by simp
qed

lemma thin_nat_cut_charges:
  fixes a p M L G z :: nat
  assumes core: "0 < a" "a \<le> p" "24*p \<le> 25*a" "4*a \<le> M"
    and L: "0 < L"
    and peel: "z \<le> a*(deficit M a*G) div (12*L)"
    and skin: "p-a \<le> a*deficit M a div (24*L)"
  defines "C \<equiv> real p*(log 2 (real M)-log 2 (real p))"
  shows "real z \<le> real G*C/(6*real L)" "real p-real a \<le> C/(12*real L)"
proof -
  let ?f = "real (deficit M a)"
  have q: "0 < M div a" using core(1,4) by (simp add: div_greater_zero_iff)
  have delta: "?f \<le> log 2 (real M/real a)"
  proof -
    have "?f \<le> log 2 (real (M div a))" unfolding deficit_def by (rule bits_minus_one_le_log[OF q])
    also have "\<dots> \<le> log 2 (real M/real a)"
      using q core(1) of_nat_div_le_of_nat[of M a] by (subst log_le_cancel_iff) auto
    finally show ?thesis .
  qed
  have cr: "0 < real a" "real a \<le> real p" "24*real p \<le> 25*real a" "4*real a \<le> real M"
    using core by simp_all
  have Lr: "0 < real L" "0 \<le> real G" using L by simp_all
  have zr: "real z \<le> real a*?f*real G/(12*real L)"
  proof -
    have "real z \<le> real (a*(deficit M a*G) div (12*L))" using peel by (simp only: of_nat_le_iff)
    also have "\<dots> \<le> real (a*(deficit M a*G))/real (12*L)" by (rule of_nat_div_le_of_nat)
    finally show ?thesis by (simp add: mult.assoc)
  qed
  have sr: "real p-real a \<le> real a*?f/(24*real L)"
  proof -
    have "real p-real a = real (p-a)" by (rule of_nat_diff[OF core(2), symmetric])
    also have "\<dots> \<le> real (a*deficit M a div (24*L))" using skin by (simp only: of_nat_le_iff)
    also have "\<dots> \<le> real (a*deficit M a)/real (24*L)" by (rule of_nat_div_le_of_nat)
    finally show ?thesis by simp
  qed
  show "real z \<le> real G*C/(6*real L)" "real p-real a \<le> C/(12*real L)"
    unfolding C_def by (rule thin_cut_charges[OF cr delta Lr zr sr])+
qed

context band_divider
begin

abbreviation "peel_mass w Q plan \<equiv> sum_list (map G.vol (exact_peels w (deep_exact Q plan)))"

lemma peel_mass_mono:
  assumes "A \<subseteq> Q" "Q \<subseteq> V" "w \<le> W"
  shows "peel_mass w A plan \<le> peel_mass W Q plan"
  using assms(1,2)
proof (induction plan arbitrary: A Q)
  case (Deep_Leaf d)
  show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  have low: "{v\<in>A. h v \<le> r} \<subseteq> {v\<in>Q. h v \<le> r}"
    "{v\<in>Q. h v \<le> r} \<subseteq> V" using Deep_Cut.prems by auto
  have high: "{v\<in>A. r < h v} \<subseteq> {v\<in>Q. r < h v}"
    "{v\<in>Q. r < h v} \<subseteq> V" using Deep_Cut.prems by auto
  have sub: "band w h r A \<subseteq> band W h r Q" using Deep_Cut.prems(1) assms(3)
    by (auto simp: band_def)
  have v: "G.vol (band w h r A) \<le> G.vol (band W h r Q)"
    by (rule G.vol_mono[OF sub]) (use Deep_Cut.prems(2) in \<open>auto simp: band_def\<close>)
  have un: "{v\<in>R. h v \<le> r} \<union> {v\<in>R. r < h v} = R" for R by auto
  show ?case using add_mono[OF Deep_Cut.IH(1)[OF low] add_mono[OF v Deep_Cut.IH(2)[OF high]]]
    by (simp add: un)
qed

lemma graft_peel_mass:
  assumes "A \<subseteq> Q" "Q \<subseteq> V"
  shows "peel_mass w A (graft_deep refine Q plan) \<le> peel_mass w A plan +
    (\<Sum>(K,e)\<leftarrow>deep_children Q plan. peel_mass w K (refine K e))"
  using assms
proof (induction plan arbitrary: A Q)
  case (Deep_Leaf d)
  show ?case using peel_mass_mono[OF Deep_Leaf.prems le_refl, of w "refine Q d"] by simp
next
  case (Deep_Cut h r out p lo hi)
  let ?L = "{v\<in>A. h v \<le> r}" and ?R = "{v\<in>A. r < h v}"
  let ?Lp = "low_pad Q h r out p" and ?Rp = "high_pad Q h r out p"
  have low: "?L \<subseteq> ?Lp" "?Lp \<subseteq> V" and high: "?R \<subseteq> ?Rp" "?Rp \<subseteq> V"
    using Deep_Cut.prems by (cases out; auto simp: low_pad_def high_pad_def)+
  have un: "?L \<union> ?R = A" by auto
  show ?case using Deep_Cut.IH(1)[OF low] Deep_Cut.IH(2)[OF high]
    by (simp add: un; arith)
qed

lemma exact_pieces_mass:
  assumes "cut_ok E c tr" "verts tr \<subseteq> V"
  shows "sum_list (map G.vol (pieces w tr)) =
    G.vol (verts tr) + sum_list (map G.vol (exact_peels w tr))"
  using assms
proof (induction tr)
  case (Leaf A)
  then show ?case by simp
next
  case (Cut h r lo hi)
  have ok: "cut_ok E c lo" "cut_ok E c hi" using Cut.prems(1) by auto
  have sub: "verts lo \<subseteq> V" "verts hi \<subseteq> V" using Cut.prems(2) by auto
  have disj: "verts lo \<inter> verts hi = {}" using Cut.prems(1) by (auto dest: leD)
  have vol: "G.vol (verts lo \<union> verts hi) = G.vol (verts lo) + G.vol (verts hi)"
    unfolding G.vol_def by (rule sum.union_disjoint[OF G.finite_sub[OF sub(1)] G.finite_sub[OF sub(2)] disj])
  show ?case using Cut.IH(1)[OF ok(1) sub(1)] Cut.IH(2)[OF ok(2) sub(2)] vol
    by (simp add: add_ac)
qed

theorem deep_merge_bill_bound:
  fixes w Z X :: nat
  assumes P: "P \<subseteq> V" and plan: "deep_plan_ok E c t P plan"
  defines "Z \<equiv> sum_list (map G.vol (exact_peels w (deep_exact P plan)))"
    and "X \<equiv> sum_list (map (G.vol \<circ> fst) (deep_children P plan)) - G.vol P"
  shows "merge_bill G.vol (deep_band_node P plan t w inner outer)
       \<le> Suc inner*(2*Z+X) + Suc outer*(2*G.vol P+Z)"
proof -
  let ?tr = "deep_exact P plan" and ?kids = "deep_children P plan"
  let ?outs = "tagged_pieces w ?tr"
  let ?U = "band_union ?outs" and ?I = "sum_list (map (\<lambda>(K,e). G.vol (K \<inter> band_union ?outs)) ?kids)"
  let ?kvol = "sum_list (map (G.vol \<circ> fst) ?kids)"
  have ref: "padded_refinement E c t P (map fst ?kids)" by (rule deep_plan_padded[OF plan])
  have paid: "G.vol P \<le> ?kvol" using padded_mass[OF ref P] by (simp add: comp_def)
  have U: "?U = \<Union>(set (exact_peels w ?tr))" by (simp add: band_union_def exact_peels_def)
  have sub: "A \<subseteq> P" if "A \<in> set (exact_peels w ?tr)" for A
    using exact_peel_sub[OF that] by simp
  have UP: "?U \<subseteq> P" unfolding U using sub by blast
  have fin: "\<forall>A\<in>set (exact_peels w ?tr). finite (id A)"
    using sub P by (auto intro: G.finite_sub)
  have uz: "G.vol ?U \<le> Z" unfolding U Z_def
    using vol_Union_le[OF fin] by (simp add: comp_def)
  have input: "?I + G.vol P \<le> G.vol ?U + ?kvol"
  proof -
    have eq: "P \<inter> ?U = ?U" using UP by blast
    from inner_cover_incidence[where mass="(!) mass" and U="?U", OF ref G.finite_sub[OF P]] show ?thesis
      unfolding G.vol_def[abs_def] eq by (simp add: comp_def case_prod_unfold)
  qed
  have work: "G.vol ?U + ?I \<le> 2*Z + X" unfolding X_def using uz input paid by arith
  have ok: "cut_ok E c ?tr" by (rule deep_plan_exact[OF plan subset_refl])
  have outer: "sum_list (map (G.vol \<circ> snd) ?outs) = G.vol P + Z"
    using exact_pieces_mass[OF ok, of w] P unfolding Z_def
    by (simp only: map_map[symmetric] tagged_pieces_sets deep_exact_verts)
  show ?thesis unfolding deep_band_node_def merge_bill_def band_node.case outer
    by (rule add_mono[OF mult_le_mono2[OF work]]) simp
qed

lemma deep_merge_bill_real_bound:
  fixes w :: nat and Z X :: real
  assumes P: "P \<subseteq> V" and plan: "deep_plan_ok E c t P plan"
    and peel: "real (peel_mass w P plan) \<le> Z"
    and padding: "(\<Sum>x\<leftarrow>deep_children P plan. real (G.vol (fst x)))-real (G.vol P) \<le> X"
  shows "real (merge_bill G.vol (deep_band_node P plan t w inner outer)) \<le>
      real (Suc inner)*(2*Z+X) + real (Suc outer)*(2*real (G.vol P)+Z)"
proof -
  let ?ks = "deep_children P plan"
  let ?X = "sum_list (map (G.vol \<circ> fst) ?ks)-G.vol P"
  let ?Z = "peel_mass w P plan"
  have ref: "padded_refinement E c t P (map fst ?ks)" by (rule deep_plan_padded[OF plan])
  have m: "G.vol P \<le> sum_list (map (G.vol \<circ> fst) ?ks)"
    using padded_mass[OF ref P] by (simp only: map_map)
  have cast: "real ?X = real (sum_list (map (G.vol \<circ> fst) ?ks))-real (G.vol P)"
    by (rule of_nat_diff[OF m])
  have x: "real ?X \<le> X"
    apply (subst cast)
    using padding by (simp only: real_sum_list comp_def)
  have raw: "merge_bill G.vol (deep_band_node P plan t w inner outer) \<le>
      Suc inner*(2*?Z+?X) + Suc outer*(2*G.vol P+?Z)"
    by (rule deep_merge_bill_bound[OF P plan])
  have "real (merge_bill G.vol (deep_band_node P plan t w inner outer)) \<le>
      real (Suc inner)*(2*real ?Z+real ?X) + real (Suc outer)*(2*real (G.vol P)+real ?Z)"
    using of_nat_mono[OF raw, where 'a=real] by (simp only: of_nat_add of_nat_mult of_nat_numeral)
  also have "\<dots> \<le> real (Suc inner)*(2*Z+X) + real (Suc outer)*(2*real (G.vol P)+Z)"
    by (intro add_mono mult_left_mono peel x order_refl) simp_all
  finally show ?thesis .
qed

end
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

end
