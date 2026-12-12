section \<open>The number of residual children, including empty ones\<close>
theory Deep_Slots
  imports Deep_Assembly Deep_Search_Accounting
begin

text \<open>A light cut has a nonempty pad and leaves a nonempty
  remainder. A heavy split can have two empty sides, but its center
  belongs to the middle child and that child is terminal. Reserve two
  slots there. Thus empty leaves cost no factor of the division depth.\<close>

fun nonempty_pads where
  "nonempty_pads (Band_Center s) = True"
| "nonempty_pads (Band_Side side xs R) = ({} \<notin> set (side_kids side xs R))"

lemma keep_nonempty_pads:
  assumes "K \<noteq> {}" "nonempty_pads y"
  shows "nonempty_pads (join_cut out (A,K,Z) y)"
proof (cases y)
  case Band_Center then show ?thesis by simp
next
  case (Band_Side side xs R)
  then show ?thesis using assms by (cases side; cases out; auto)
qed

definition vacant :: "'v set \<Rightarrow> nat" where "vacant A = (if A={} then 1 else 0)"
definition reserved :: "'v set \<Rightarrow> 'v option \<Rightarrow> nat" where
  "reserved A q = (if q = None \<or> A={} then 0 else 2)"

context band_csr
begin

lemma collected_nonempty:
  assumes P: "P \<subseteq> V" and sub: "U \<subseteq> P" "W \<subseteq> P" and ne: "U \<noteq> {}" "W \<noteq> {}"
    and run: "band_collect G.vol P (budget_trial P) cs U W = Some y"
  shows "nonempty_pads y"
  using sub ne run
proof (induction cs arbitrary: U W y)
  case Nil then show ?case by (auto split: if_splits)
next
  case (Cons s ss)
  show ?case
  proof (cases "4*G.vol U \<le> 3*G.vol P \<or> 4*G.vol W \<le> 3*G.vol P")
    case True then show ?thesis using Cons.prems by (auto split: if_splits)
  next
    case False
    then have big: "3*G.vol P < 4*G.vol U" "3*G.vol P < 4*G.vol W" by simp_all
    show ?thesis
    proof (cases "s \<in> U \<inter> W")
      case False
      show ?thesis by (rule Cons.IH[OF Cons.prems(1-4)]) (use Cons.prems(5) big False in simp)
    next
      case hit: True
      show ?thesis
      proof (cases "budget_trial P U W s")
        case Band_Heavy then show ?thesis using big hit Cons.prems(5) by auto
      next
        case (Band_Cut out A K Z)
        let ?U = "if out then U-A else U" and ?W = "if out then W else W-A"
        have cut: "s \<in> A" "A \<subseteq> K" "K \<subseteq> (if out then U else W)" "G.vol A < (G.vol P+7) div 8"
          using B.trial_ok_cases(2)[OF budget_trial_ok[OF P] Cons.prems(1,2) hit Band_Cut] by blast+
        have K: "K \<noteq> {}" using cut(1,2) by blast
        have Q: "(if out then U else W) \<subseteq> P" using Cons.prems(1,2) by simp
        have Av: "A \<subseteq> V" by (rule subset_trans[OF cut(2) subset_trans[OF cut(3) subset_trans[OF Q P]]])
        have rest: "Q-A \<noteq> {}" if "3*G.vol P < 4*G.vol Q" for Q
        proof
          assume "Q-A = {}"
          then have "Q \<subseteq> A" by blast
          note le = G.vol_mono[OF this Av]
          have "Suc (G.vol A) * 8 \<le> ((G.vol P + 7) div 8) * 8"
            by (rule mult_le_mono1) (use cut(4) in simp)
          also have "\<dots> \<le> G.vol P+7" by (rule div_times_less_eq_dividend)
          finally have "G.vol A*8+8 \<le> G.vol P+7" by simp
          then show False using that le by linarith
        qed
        have sub: "?U \<subseteq> P" "?W \<subseteq> P" "?U \<noteq> {}" "?W \<noteq> {}"
          using Cons.prems(1-4) rest[OF big(1)] rest[OF big(2)] by auto
        obtain z where tail: "band_collect G.vol P (budget_trial P) ss ?U ?W = Some z"
          "y = join_cut out (A,K,Z) z"
          using Cons.prems(5) big hit by (cases out; auto simp: Band_Cut split: option.splits)
        show ?thesis unfolding tail(2) by (rule keep_nonempty_pads[OF K Cons.IH[OF sub tail(1)]])
      qed
    qed
  qed
qed

lemma local_vacancies:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and ne: "P \<noteq> {}"
  shows "sum_list (map (vacant \<circ> fst) (B.division_children budget_trial P)) \<le>
    sum_list (map (\<lambda>p. reserved (fst p) (snd p)) (B.division_children budget_trial P))"
proof (cases rule: budget_collect_cases[OF P, case_names center side])
  case (center s)
  have half: "d div 2 < d" using diam by simp
  have "\<exists>A M C. node_kids (budget_shape P) = [(A,d),(M,d div 2),(C,d)]"
    by (simp add: B.band_shape_def center(1) B.band_heavy_node_def Let_def)
  then obtain A M C where ch: "node_kids (budget_shape P) = [(A,d),(M,d div 2),(C,d)]" by blast
  have tag: "B.band_center budget_trial P = Some s" by (simp add: B.band_center_def center(1))
  have hit: "(M,d div 2) \<in> set (node_kids (budget_shape P))" by (simp add: ch)
  have "M \<noteq> {}" using B.band_shape_geometry[where btr=budget_trial, OF P inv budget_trial_ok[OF P]]
    hit half by fastforce
  then show ?thesis by (simp add: B.division_children_def ch tag half reserved_def vacant_def; arith)
next
  case (side out xs R)
  have good: "{} \<notin> set (side_kids out xs R)"
    using collected_nonempty[OF P subset_refl subset_refl ne ne side] by simp
  have zero: "sum_list (map vacant (side_kids out xs R)) = 0"
    using good by (induction "side_kids out xs R") (auto simp: vacant_def)
  have eq: "sum_list (map (vacant \<circ> fst) (B.division_children budget_trial P)) = 0"
    by (simp add: B.division_children_def B.band_shape_def side comp_def zero)
  show ?thesis by (simp only: eq zero_le)
qed

lemma terminal_slot:
  assumes A: "A \<subseteq> V"
  shows "1 + reserved A q \<le> 3*G.vol A + vacant A"
proof (cases "A={}")
  case True then show ?thesis by (simp add: vacant_def reserved_def)
next
  case False
  have "0 < G.vol A" using G.vol_pos[OF A False] by simp
  then show ?thesis by (simp add: reserved_def split: if_splits)
qed

lemma residual_slot_balance:
  fixes depth_bits :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  defines "tree \<equiv> divide_to_cutoff X G.vol depth_bits (B.division_children budget_trial)"
  shows "length (frontier (tree k R s)) + reserved R s \<le>
    3*frontier_mass G.vol (tree k R s) + vacant R"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  show ?thesis using R
  proof (induction k arbitrary: R s)
    case 0
    then show ?case using terminal_slot[OF subset_trans[OF 0 X], of s]
      by (simp add: tree_def frontier_mass_def)
  next
    case (Suc k)
    have RV: "R \<subseteq> V" by (rule subset_trans[OF Suc.prems X])
    show ?case
    proof (cases "s \<noteq> None \<or> 2^depth_bits*G.vol R \<le> G.vol X")
      case True then show ?thesis using terminal_slot[OF RV, of s]
        by (simp add: tree_def frontier_mass_def)
    next
      case False
      then have big: "G.vol X < 2^depth_bits*G.vol R" and tag: "s = None" by simp_all
      have ne: "R \<noteq> {}" using big by (auto simp: G.vol_def)
      have call: "call_inv E c R d" by (rule call_inv_mono[OF inv Suc.prems G.finite_sub[OF X] order_refl])
      let ?cs = "B.division_children budget_trial R"
      let ?t = "\<lambda>p. tree k (fst p) (snd p)"
      have sub: "fst p \<subseteq> X" if "p \<in> set ?cs" for p
      proof -
        have "fst p \<subseteq> R" by (rule C.sub[OF Suc.prems big, of "fst p" "snd p"]) (use that in simp)
        then show ?thesis using Suc.prems by blast
      qed
      have sum: "(\<Sum>p\<leftarrow>?cs. length (frontier (?t p)) + reserved (fst p) (snd p)) \<le>
          (\<Sum>p\<leftarrow>?cs. 3*frontier_mass G.vol (?t p) + vacant (fst p))"
        by (rule sum_list_mono) (rule Suc.IH[OF sub], assumption)
      have slots: "(\<Sum>p\<leftarrow>?cs. length (frontier (?t p))) \<le> 3*(\<Sum>p\<leftarrow>?cs. frontier_mass G.vol (?t p))"
        using sum local_vacancies[OF RV call ne]
        by (simp only: sum_list_addf sum_list_const_mult comp_def; linarith)
      have len: "length (concat ys) = sum_list (map length ys)" for ys :: "'a list list"
        by (induction ys) simp_all
      have node: "tree (Suc k) R s = Residual_Split R (map ?t ?cs)"
        using False by (simp add: tree_def case_prod_unfold)
      show ?thesis unfolding node using slots by (simp add: tag ne vacant_def reserved_def len comp_def)
    qed
  qed
qed
theorem residual_child_count:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "128 * length (node_kids (residual_band_node X depth_bits R)) \<le>
    429 * G.vol R + 128 * vacant R"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
       (meson subset_trans X budget_trial_ok)
  let ?tr = "residual_tree X depth_bits R"
  let ?plan = "residual_plan X depth_bits (8*depth_bits) R"
  have call: "call_inv E c R d" by (rule call_inv_mono[OF inv R G.finite_sub[OF X] order_refl])
  have eq: "map fst (deep_children R ?plan) = map fst (frontier ?tr)"
    using residual_plan_post[where X=X and depth_bits=depth_bits and k="8*depth_bits",
      OF subset_trans[OF R X] call] unfolding C.divide_residual_def by blast
  have len: "length (node_kids (residual_band_node X depth_bits R)) = length (frontier ?tr)"
    using arg_cong[OF eq, of length] by (simp only: length_map residual_band_node_def deep_band_node_def band_node.sel)
  have n: "length (frontier ?tr) \<le> 3*frontier_mass G.vol ?tr + vacant R"
    using residual_slot_balance[where depth_bits=depth_bits and k="8*depth_bits" and s=None, OF X inv R]
    by (simp add: C.divide_residual_def reserved_def)
  have m: "128 * frontier_mass G.vol ?tr \<le> 143 * G.vol R"
    using band_residual_mass[where depth_bits=depth_bits, OF X inv R] by linarith
  show ?thesis unfolding len using n m by linarith
qed

corollary residual_slots:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
    and run: "computed_division X depth_bits R = Inr fs"
  shows "length fs \<le> 4*G.vol R + 1"
  using residual_child_count[where depth_bits=depth_bits, OF X inv R]
  unfolding residual_node_children[OF X inv R run] length_map vacant_def
  by (split if_splits; arith)

end

end
