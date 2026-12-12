section \<open>Computing the wide cover from stored centers\<close>
theory Deep_Wide_Stage
  imports Deep_Layout "Mikan_Band.Band_Budget"
begin

lemma wide_remainder_leaf:
  "(wide_remainder (\<lambda>z A. after_wide_cut A (select z A)) cs P,d)
    \<in> set (deep_children P (carve_deep select cs P d))"
proof (induction cs arbitrary: P)
  case Nil
  then show ?case by simp
next
  case (Cons z cs)
  show ?case
  proof (cases "select z P")
    case None
    then show ?thesis using Cons.IH[of P] by simp
  next
    case (Some cut)
    obtain h r out p where cut: "cut = (h,r,out,p)" by (cases cut) auto
    show ?thesis using Cons.IH[of "after_wide_cut P (Some cut)"] Some
      by (cases out) (simp_all add: cut)
  qed
qed

context settled_balls
begin

lemma selected_wide_pad_bound:
  assumes gap: "D = 4*gap" and A: "A \<subseteq> U" and pos: "0 < vol U" "0 < L" "0 < G"
    and cap: "4*vol (ball (7*gap)) \<le> vol U" and size: "vol U \<le> 2^L"
    and select: "selected_wide_cut L G e gap A = Some (h,r,out,p)"
  defines "pad \<equiv> if out then low_pad A h r out p else high_pad A h r out p"
  shows "pad \<subseteq> A" "8*vol pad \<le> 7*vol U"
    "\<exists>u>0. u \<le> vol pad \<and> 24*vol pad \<le> 25*u \<and> 4*u \<le> vol U \<and>
       vol (after_wide_cut A (Some (h,r,out,p))) = vol A-u \<and>
       vol pad-u \<le> u*deficit (vol U) u div (24*L) \<and>
       vol (band (gap*G div (4*G*wide_blocks L G e)) h r A)
         \<le> u*(deficit (vol U) u * G) div (12*L)"
    "\<not> pad \<subseteq> after_wide_cut A (Some (h,r,out,p))"
proof -
  let ?S = "4*G*wide_blocks L G e" and ?rad = "wide_radius gap (4*G*wide_blocks L G e)"
  let ?sz = "\<lambda>i. vol (A \<inter> ball (?rad i))"
  let ?j = "the (choose_wide L (vol U) G ?sz e)"
  let ?C = "A \<inter> ball (?rad ?j)" and ?K = "A \<inter> ball (?rad (Suc ?j))"
  have hide: "\<not> 2^(2^e)*vol (A \<inter> ball (6*gap)) \<le> vol U"
    using select by (auto simp: selected_wide_cut_def split: if_splits)
  have start: "vol U < 2^(2^e)*vol (A \<inter> ball (6*gap))" using hide by simp
  have pair: "(height, level (?rad ?j), outward, ?rad (Suc ?j)-?rad ?j) = (h,r,out,p)"
    using select unfolding selected_wide_cut_def Let_def if_not_P[OF hide] by (simp only: option.inject)
  have cut: "h=height" "r=level (?rad ?j)" "out=outward" "p=?rad (Suc ?j) - ?rad ?j"
    using pair by (simp_all add: eq_commute)
  note geom = wide_cut_geometry[OF gap A pos start cap]
  have horizon: "7*gap \<le> 2*D" using gap by simp
  have pad: "pad = ?K" unfolding pad_def cut
    using wide_ball_children[OF A geom(9) order_trans[OF geom(10) horizon]] by (cases outward) simp_all
  show "pad \<subseteq> A" unfolding pad by (rule geom(2))
  have delta: "deficit (vol U) (vol ?C) \<le> L" using size by (rule deficit_le)
  have skin: "vol ?K - vol ?C \<le> vol ?C * L div (24*L)"
    by (rule order_trans[OF geom(5) div_le_mono]) (rule mult_le_mono2[OF delta])
  have "(vol ?K-vol ?C)*(24*L) \<le> vol ?C*L"
    by (rule order_trans[OF mult_le_mono1[OF skin] div_times_less_eq_dividend])
  then have skin': "(vol ?K-vol ?C)*24 \<le> vol ?C" using pos(2) by (simp add: mult.assoc)
  have fin: "finite ?K" by (rule finite_subset[OF subset_trans[OF geom(2) A] finite])
  have mono: "vol ?C \<le> vol ?K" by (rule sum_mono2[OF fin geom(1)]) simp
  have skin_bound: "24*vol ?K \<le> 25*vol ?C" using mono skin' by arith
  then show "8*vol pad \<le> 7*vol U" using geom(3) unfolding pad by arith
  have C: "?C \<subseteq> A" using geom(1,2) by blast
  have finA: "finite A" by (rule finite_subset[OF A finite])
  have lower: "vol (A \<inter> ball (6*gap)) \<le> vol ?C"
    by (rule sum_mono2[OF finite_subset[OF C finA] geom(4)]) simp
  have posC: "0 < vol ?C" using start pos(1) lower by (cases "vol ?C") auto
  have rest: "after_wide_cut A (Some (h,r,out,p)) = A - ?C" unfolding cut
    using wide_ball_children[OF A geom(9) order_trans[OF geom(10) horizon]] by (cases outward) simp_all
  have rem: "vol (after_wide_cut A (Some (h,r,out,p))) = vol A-vol ?C"
    unfolding rest by (rule sum_diff_nat[OF finite_subset[OF C finA] C])
  have "?C \<noteq> {}" using posC by auto
  then show "\<not> pad \<subseteq> after_wide_cut A (Some (h,r,out,p))"
    unfolding pad rest using geom(1) by blast
  show "\<exists>u>0. u \<le> vol pad \<and> 24*vol pad \<le> 25*u \<and> 4*u \<le> vol U \<and>
       vol (after_wide_cut A (Some (h,r,out,p))) = vol A-u \<and>
       vol pad-u \<le> u*deficit (vol U) u div (24*L) \<and>
       vol (band (gap*G div (4*G*wide_blocks L G e)) h r A)
         \<le> u*(deficit (vol U) u * G) div (12*L)"
    unfolding pad by (intro exI[of _ "vol ?C"] conjI posC mono skin_bound geom(3) rem geom(5))
      (unfold cut; rule geom(8))

qed

end

locale deep_wide_stage =
  fixes E :: "(nat \<times> nat) set" and c :: "nat \<Rightarrow> nat \<Rightarrow> int"
    and P :: "nat set" and mass :: "nat list" and D L G e :: nat
    and pts :: "bool \<Rightarrow> nat \<Rightarrow> helem list"
  assumes finite: "finite P" and mass_pos: "0 < sum ((!) mass) P"
    and levels: "0 < L" "0 < G"
    and traces: "\<And>u out. u \<in> P \<Longrightarrow> settled_balls E c P u out (4*D) mass (pts out u)"
begin

interpretation Restart: wide_restarts P "(!) mass" "2^e" D "walk_radius E c P"
  by (rule wide_restarts.intro[OF finite mass_pos walk_radius_directed])

definition wide_centers_ok where
  "wide_centers_ok cs \<longleftrightarrow> (\<forall>(Z,u,out)\<in>set cs.
    u \<in> P \<and> 4*sum ((!) mass) (oriented_ball E c P u out (7*D)) \<le> sum ((!) mass) P)"

definition stored_wide_cut where
  "stored_wide_cut z A = (case z of (Z,u,out) \<Rightarrow>
    settled_balls.selected_wide_cut E c P u out (4*D) mass L G e D A)"

abbreviation "wide_rest cs \<equiv>
  wide_remainder (\<lambda>z A. after_wide_cut A (stored_wide_cut z A)) cs P"

abbreviation "wide_width \<equiv> Suc (D div (4*G*wide_blocks L G e))"

theorem wide_stage_post:
  assumes good: "wide_centers_ok cs"
  shows "Restart.remainder_ok cs (wide_rest cs)"
    "deep_plan_ok E c wide_width P (carve_deep stored_wide_cut cs P d)"
proof -
  have center: "u \<in> P"
    and cap: "4*sum ((!) mass) (oriented_ball E c P u out (7*D)) \<le> sum ((!) mass) P"
    if "(Z,u,out) \<in> set cs" for Z u out
    using good that by (auto simp: wide_centers_ok_def)
  show "Restart.remainder_ok cs (wide_rest cs)"
  proof (rule Restart.wide_remainder_cap[OF subset_refl])
    fix Z u out A assume mem: "(Z,u,out) \<in> set cs" and A: "A \<subseteq> P"
    interpret S: settled_balls E c P u out "4*D" mass "pts out u" by (rule traces[OF center[OF mem]])
    let ?R = "after_wide_cut A (stored_wide_cut (Z,u,out) A)"
    have rest: "?R \<subseteq> A" "2^(2^e)*S.vol (?R \<inter> S.ball (6*D)) \<le> Restart.M"
      using S.selected_wide_cut_remainder[where e=e, OF refl A mass_pos levels cap[OF mem]]
      by (simp_all only: stored_wide_cut_def prod.case)
    have core: "?R \<inter> {v. if out then walk_radius E c P u (6*D) v else walk_radius E c P v (6*D) u} =
        ?R \<inter> S.ball (6*D)"
      using rest(1) A by (auto simp: oriented_ball_def)
    show "?R \<subseteq> A \<and> 2^(2^e) * sum ((!) mass)
         (?R \<inter> {v. if out then walk_radius E c P u (6*D) v else walk_radius E c P v (6*D) u}) \<le> sum ((!) mass) P"
      unfolding core by (intro conjI rest)
  qed
  show "deep_plan_ok E c wide_width P (carve_deep stored_wide_cut cs P d)"
  proof (rule carve_deep_ok[OF subset_refl])
    fix z A h r out p
    assume mem: "z \<in> set cs" and A: "A \<subseteq> P"
      and pick: "stored_wide_cut z A = Some (h,r,out,p)"
    obtain Z u dir where z: "z = (Z,u,dir)" by (cases z) auto
    interpret S: settled_balls E c P u dir "4*D" mass "pts dir u"
      by (rule traces[OF center[OF mem[unfolded z]]])
    show "rises E c A h \<and> wide_width \<le> Suc p"
      by (rule S.selected_wide_cut_lawful[OF A]) (use pick in \<open>simp add: z stored_wide_cut_def\<close>)
  qed
qed


theorem wide_children_post:
  assumes centers: "wide_centers_ok cs" and mass_cap: "Restart.M \<le> 2^L"
    and A: "A \<subseteq> P"
  shows "\<forall>(B,k)\<in>set (deep_children A (carve_deep stored_wide_cut cs A d)).
    B \<subseteq> A \<and> k = d \<and>
      (B \<noteq> wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs A \<longrightarrow>
        8*sum ((!) mass) B \<le> 7*Restart.M)"
  using centers A
proof (induction cs arbitrary: A)
  case Nil
  then show ?case by simp
next
  case (Cons z cs)
  have tail: "wide_centers_ok cs" using Cons.prems(1) by (simp add: wide_centers_ok_def)
  show ?case
  proof (cases "stored_wide_cut z A")
    case None
    then show ?thesis using Cons.IH[OF tail Cons.prems(2)] by simp
  next
    case (Some cut)
    obtain Z u dir where z: "z = (Z,u,dir)" by (cases z) auto
    obtain h r out p where cut: "cut = (h,r,out,p)" by (cases cut) auto
    have u: "u \<in> P"
      and cap: "4*sum ((!) mass) (oriented_ball E c P u dir (7*D)) \<le> Restart.M"
      using Cons.prems(1) unfolding z wide_centers_ok_def by simp_all
    interpret S: settled_balls E c P u dir "4*D" mass "pts dir u" by (rule traces[OF u])
    have select: "S.selected_wide_cut L G e D A = Some (h,r,out,p)"
      using Some by (simp add: stored_wide_cut_def z cut)
    let ?B = "if out then low_pad A h r out p else high_pad A h r out p"
    let ?R = "after_wide_cut A (stored_wide_cut z A)"
    have pad: "?B \<subseteq> A" "8*S.vol ?B \<le> 7*Restart.M"
      using S.selected_wide_pad_bound[OF refl Cons.prems(2) mass_pos levels cap mass_cap select] by simp_all
    have rem: "?R \<subseteq> A" using Some by (auto simp: cut low_pad_def high_pad_def split: if_splits)
    have rec: "(\<forall>(B,k)\<in>set (deep_children ?R (carve_deep stored_wide_cut cs ?R d)).
      B \<subseteq> A \<and> k=d \<and>
      (B \<noteq> wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs ?R
        \<longrightarrow> 8*sum ((!) mass) B \<le> 7*Restart.M))"
    proof (intro ballI)
      fix x assume hit: "x \<in> set (deep_children ?R (carve_deep stored_wide_cut cs ?R d))"
      obtain B k where x: "x = (B,k)" by (cases x)
      have each: "B \<subseteq> ?R" "k = d"
        "B \<noteq> wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs ?R
          \<Longrightarrow> 8*sum ((!) mass) B \<le> 7*Restart.M"
        using bspec[OF Cons.IH[OF tail subset_trans[OF rem Cons.prems(2)]] hit] unfolding x by simp_all
      show "case x of (B,k) \<Rightarrow> B \<subseteq> A \<and> k=d \<and>
        (B \<noteq> wide_remainder (\<lambda>z R. after_wide_cut R (stored_wide_cut z R)) cs ?R
           \<longrightarrow> 8*sum ((!) mass) B \<le> 7*Restart.M)"
        unfolding x prod.case using subset_trans[OF each(1) rem] each(2,3) by blast
    qed
    show ?thesis using rec pad Some by (cases out) (simp_all add: cut)
  qed
qed

definition wide_node where
  "wide_node cs d =
    (let n = wide_blocks L G e in
       deep_band_node P (carve_deep stored_wide_cut cs P d) wide_width
         (D div (4*n)) (128*(4*G*n)) (512*n))"

theorem wide_node_post:
  assumes good: "wide_centers_ok cs" and scale: "d div 64 \<le> D"
  shows "node_domain (wide_node cs d) = P"
    "band_lawful E c d (wide_node cs d)"
    "(wide_rest cs,d) \<in> set (node_kids (wide_node cs d))"
proof -
  let ?n = "wide_blocks L G e"
  have n: "0 < ?n" by (simp add: wide_blocks_def)
  show "node_domain (wide_node cs d) = P"
    by (simp add: wide_node_def deep_band_node_def Let_def)
  have p: "0 < 4*G*?n" "0 < 4*?n" using n levels by simp_all
  have outer: "128*(4*?n) = 512*?n" by simp
  have r: "2*d \<le> Suc (128*(4*G*?n))*wide_width"
    "2*d \<le> Suc (512*?n)*Suc (D div (4*?n))"
    using round_cap[OF p(1) scale] round_cap[OF p(2) scale] by (simp_all only: outer)
  show "band_lawful E c d (wide_node cs d)"
    unfolding wide_node_def Let_def
    by (rule deep_band_lawful[OF wide_stage_post(2)[OF good] _ r]) simp
  show "(wide_rest cs,d) \<in> set (node_kids (wide_node cs d))"
    unfolding wide_node_def deep_band_node_def Let_def using wide_remainder_leaf by simp
qed

end

end
