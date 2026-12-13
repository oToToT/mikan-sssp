section \<open>The number of residual children, including empty ones\<close>
theory Cap_Slots
  imports Number_Walk_W "Mikan_Batch_Grids.Grid_Work"
begin

text \<open>A light cut has a nonempty pad and leaves a nonempty
  remainder. A heavy split can have two empty sides, but its center
  belongs to the middle child and that child is terminal. Reserve two
  slots there. Thus empty leaves cost no factor of the division depth.\<close>

definition vacant :: "'v set \<Rightarrow> nat" where "vacant A = (if A={} then 1 else 0)"
definition reserved :: "'v set \<Rightarrow> 'v option \<Rightarrow> nat" where
  "reserved A q = (if q = None \<or> A={} then 0 else 2)"

context grid_csr
begin

definition sweep_children where "sweep_children P R tr =
   map (\<lambda>(K,j). (K,if j<d then chain_tag tr else None)) (chain_kids P R tr)"

abbreviation "balances_slots ys \<equiv> sum_list (map (vacant \<circ> fst) ys) \<le>
   sum_list (map (\<lambda>p. reserved (fst p) (snd p)) ys)"

lemma sweep_vacancies:
  assumes P: "P\<subseteq>V" and sub: "R\<subseteq>P" and ne: "R\<noteq>{}"
  shows "balances_slots (sweep_children P R (cap_sweep P ss R))"
  using sub ne
proof (induction ss arbitrary: R)
  case Nil then show ?case by (simp add: sweep_children_def vacant_def)
next
  case (Cons s ss)
  show ?case
  proof (cases "4*G.vol R \<le> 3*G.vol P")
    case True then show ?thesis using Cons.prems by (simp add: sweep_children_def vacant_def)
  next
    case False
    then have big: "3*G.vol P < 4*G.vol R" by simp
    show ?thesis
    proof (cases "s\<in>R")
      case False then show ?thesis using big Cons.IH[OF Cons.prems] by simp
    next
      case hit: True
      show ?thesis
      proof (cases "cap_budget_trial P R R s")
        case Band_Heavy
        note rv = subset_trans[OF Cons.prems(1) P]
        note large = common_heavy[OF P Cons.prems(1) hit Band_Heavy]
        have half: "d div 2 < d" using diam by simp
        have center: "Inner.outer_ball R {s} True \<inter> Inner.outer_ball R {s} False \<noteq> {}"
          using cap_middle(1)[OF rv hit large] by blast
        have run: "cap_sweep P (s#ss) R = Local_Stop R (Some s)"
          using big hit by (simp add: Band_Heavy)
        show ?thesis unfolding run sweep_children_def
          by (simp add: Inner.thin_plan_children(2)[OF rv cap_big[OF large]]
               half center vacant_def reserved_def; arith)
      next
        case (Band_Cut out A K Z)
        note cut = light_data[OF P Cons.prems(1) hit Band_Cut]
        have K: "K\<noteq>{}" using cut(1,2) by blast
        have Av: "A\<subseteq>V" using cut(2,3) Cons.prems P by blast
        have rest: "R-A\<noteq>{}"
        proof
          assume "R-A={}"
          then have "R\<subseteq>A" by blast
          note le = G.vol_mono[OF this Av]
          have "Suc (G.vol A) * 8 \<le> ((G.vol P + 7) div 8) * 8"
            by (rule mult_le_mono1) (use cut(4) in simp)
          also have "\<dots> \<le> G.vol P+7" by (rule div_times_less_eq_dividend)
          finally have "G.vol A*8+8 \<le> G.vol P+7" by simp
          then show False using big le by linarith
        qed
        have sub: "R-A\<subseteq>P" using Cons.prems(1) by blast
        note rec = Cons.IH[OF sub rest]
        note step = chain_cut(2)[OF P Cons.prems(1) hit Band_Cut, where tr="cap_sweep P ss (R-A)"]
        have run: "cap_sweep P (s#ss) R = Local_Cut s out A K Z (cap_sweep P ss (R-A))"
          using big hit by (simp add: Band_Cut)
        have ext: "sweep_children P R (cap_sweep P (s#ss) R) =
             (if out then (K,None)#sweep_children P (R-A) (cap_sweep P ss (R-A))
              else sweep_children P (R-A) (cap_sweep P ss (R-A)) @ [(K,None)])"
          unfolding run sweep_children_def step chain_tag.simps by (cases out) (simp_all add: case_prod_unfold)
        show ?thesis unfolding ext by (cases out; insert rec; simp add: K vacant_def reserved_def)
      qed
    qed
  qed
qed

lemma local_vacancies:
  assumes P: "P\<subseteq>V" and ne: "P\<noteq>{}"
  shows "balances_slots (cap_children P)"
  unfolding cap_children_def cap_plan_def by (rule sweep_vacancies[OF P subset_refl ne, unfolded sweep_children_def])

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
  defines "tree \<equiv> divide_to_cutoff X G.vol depth_bits (cap_children)"
  shows "length (frontier (tree k R s)) + reserved R s \<le>
    3*frontier_mass G.vol (tree k R s) + vacant R"
proof -
  interpret C: residual_division X G.vol depth_bits "cap_skin" E c
    "directed_balls.compact_at (walk_radius E c X) D" "cap_children"
    by (rule cap_residual_contract[OF X inv])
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
      let ?cs = "cap_children R"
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
        using sum local_vacancies[OF RV ne]
        by (simp only: sum_list_addf sum_list_const_mult comp_def; linarith)
      have len: "length (concat ys) = sum_list (map length ys)" for ys :: "'a list list"
        by (induction ys) simp_all
      have node: "tree (Suc k) R s = Residual_Split R (map ?t ?cs)"
        using False by (simp add: tree_def case_prod_unfold)
      show ?thesis unfolding node using slots by (simp add: tag ne vacant_def reserved_def len comp_def)
    qed
  qed
qed

theorem cap_child_count:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "128 * length (grid_kids X depth_bits R) \<le> 429 * G.vol R + 128 * vacant R"
proof -
  interpret C: residual_division X G.vol depth_bits cap_skin E c
    "directed_balls.compact_at (walk_radius E c X) D" cap_children
    by (rule cap_residual_contract[OF X inv])
  let ?tr = "cap_tree X depth_bits R"
  have call: "call_inv E c R d" by (rule call_inv_mono[OF inv R G.finite_sub[OF X] order_refl])
  have eq: "grid_kids X depth_bits R = map (frontier_child d) (frontier ?tr)"
    using cap_flat_children[where X=X and depth_bits=depth_bits and k="8*depth_bits",
      OF subset_trans[OF R X] call] unfolding C.divide_residual_def by blast
  have n: "length (frontier ?tr) \<le> 3*frontier_mass G.vol ?tr + vacant R"
    using residual_slot_balance[where depth_bits=depth_bits and k="8*depth_bits" and s=None, OF X inv R]
    by (simp add: C.divide_residual_def reserved_def)
  have m: "128 * frontier_mass G.vol ?tr \<le> 143 * G.vol R"
    using cap_residual_mass[where depth_bits=depth_bits, OF X inv R] by linarith
  show ?thesis unfolding eq length_map using n m by linarith
qed

end

locale grid_word_ram = local_grid_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm TY H m
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm and TY :: "'l::len2 itself" and H m +
  assumes scale_words: "32*D \<le> d"
begin
sublocale grid_csr V mass L N st to eid cst E c D d arrange b
  by (rule grid_csr.intro[OF band_csr_axioms], standard, rule scale_words)
end

end
