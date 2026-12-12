section \<open>Stopping a residual division\<close>
theory Deep_Route
  imports Deep_Branch "Mikan_Deep.Deep_Slots"
begin

text \<open>Scan the child once. The first bit says whether its volume
  exceeds the cutoff. The second says whether the child carries the
  center. For an oversized child the second bit distinguishes a restart
  from a recursive split. The product in the mathematical stopping rule
  is never computed by the program.\<close>

definition rroute :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (bool \<times> bool) tick" where
  "rroute mass vs M fuel d e fk = do {
    total \<leftarrow> Tick.tsum 2 ((!) mass) vs 0;
    cap \<leftarrow> step 1 (M div fuel);
    big \<leftarrow> step 1 (cap < total);
    smallD \<leftarrow> step 1 (e < d);
    heavy \<leftarrow> step 1 (fk = 2);
    tagged \<leftarrow> step 1 (smallD \<and> heavy);
    tret (big,tagged) }"

lemma rroute_time: "ttime (rroute mass vs M fuel d e fk) = 2 * length vs + 6"
  by (simp add: rroute_def tsum_eq)

lemma rroute_mag:
  assumes "sum_list (map ((!) mass) vs) \<le> B" "M \<le> B"
  shows "tmag (rroute mass vs M fuel d e fk) \<le> B"
  using assms order_trans[OF div_le_dividend assms(2), of fuel]
  by (simp add: rroute_def tsum_eq max.bounded_iff)

definition child_tag :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "child_tag d e fk sc = (if e < d \<and> fk = 2 then Some sc else None)"

context band_ram
begin

lemma rroute_value:
  assumes vs: "sorted_wrt (<) vs" "set vs = A" and tag: "q = child_tag d e fk sc"
  shows "tval (rroute mass vs M (2^depth_bits) d e fk) = (M < 2^depth_bits * G.vol A, q \<noteq> None)"
proof -
  have dis: "distinct vs" using vs(1) by (simp add: strict_sorted_iff)
  have vol: "sum_list (map ((!) mass) vs) = G.vol A"
    by (simp only: sum_list_distinct_conv_sum_set[OF dis] vs(2) G.vol_def)
  have cut: "M div 2^depth_bits < G.vol A \<longleftrightarrow> M < 2^depth_bits * G.vol A"
  proof -
    have "G.vol A \<le> M div 2^depth_bits \<longleftrightarrow> 2^depth_bits * G.vol A \<le> M"
      by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
    then show ?thesis by (metis not_le)
  qed
  show ?thesis by (simp add: rroute_def tsum_eq vol cut tag child_tag_def)
qed

text \<open>The depth occurs only in the proof. At a recursive call
  reached after j untagged edges, shrinkage gives the budget below.
  At depth zero this budget rules out another split.\<close>

theorem rroute_tree:
  assumes vs: "sorted_wrt (<) vs" "set vs = A" and tag: "q = child_tag d e fk sc"
    and X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and level: "remaining_depth+j = 8*depth_bits" and shrink: "q=None \<Longrightarrow> 8^j * G.vol A \<le> 7^j * G.vol X"
  defines "kid_list \<equiv> B.division_children budget_trial"
    and "ans \<equiv> tval (rroute mass vs (G.vol X) (2^depth_bits) d e fk)"
  shows "divide_to_cutoff X G.vol depth_bits kid_list remaining_depth A q =
    (if fst ans \<and> \<not>snd ans then Residual_Split A
       (map (\<lambda>(B,t). divide_to_cutoff X G.vol depth_bits kid_list (remaining_depth-1) B t) (kid_list A))
     else Residual_Leaf A q)"
    "fst ans \<and> \<not>snd ans \<Longrightarrow> 0 < remaining_depth"
    "fst ans \<and> snd ans \<Longrightarrow> q = Some sc \<and> G.vol X < 2^depth_bits * G.vol A"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (use X in \<open>auto intro: budget_trial_ok\<close>)
  have v: "ans = (G.vol X < 2^depth_bits * G.vol A,q \<noteq> None)"
    unfolding ans_def by (rule rroute_value[OF vs tag])
  have fin: "2^depth_bits * G.vol A \<le> G.vol X" if "remaining_depth=0" "q=None"
    by (rule C.depth_cutoff) (use level shrink[OF that(2)] that(1) in simp)
  show more: "fst ans \<and> \<not>snd ans \<Longrightarrow> 0 < remaining_depth" using fin v by (cases remaining_depth) auto
  show "divide_to_cutoff X G.vol depth_bits kid_list remaining_depth A q =
    (if fst ans \<and> \<not>snd ans then Residual_Split A
       (map (\<lambda>(B,t). divide_to_cutoff X G.vol depth_bits kid_list (remaining_depth-1) B t) (kid_list A))
     else Residual_Leaf A q)"
    using more v by (cases remaining_depth; cases q) auto
  show "fst ans \<and> snd ans \<Longrightarrow> q = Some sc \<and> G.vol X < 2^depth_bits * G.vol A"
    using v tag by (auto simp: child_tag_def split: if_splits)
qed

end

subsection \<open>The aggregate charge for the tests\<close>

text \<open>The bound allows a test even at the root and at every empty
  leaf. An internal node has positive volume, so its fixed cost can be
  absorbed in the charge for its vertices. For the leaves use the
  separate slot bound, which includes empty siblings of a heavy child.\<close>

fun route_units where
  "route_units vol (Residual_Leaf A q) = 2 * vol A + (6::nat)"
| "route_units vol (Residual_Split A cs) =
    2 * vol A + 6 + sum_list (map (route_units vol) cs)"

lemma route_units_tree:
  fixes kids :: "'a set \<Rightarrow> ('a set \<times> 'a option) list"
    and vol :: "'a set \<Rightarrow> nat" and X :: "'a set" and depth_bits :: nat
  defines "tr \<equiv> divide_to_cutoff X vol depth_bits kids"
  shows "route_units vol (tr k A q) \<le> 8 * expanded_work vol (tr k A q)
    + 2 * frontier_mass vol (tr k A q) + 6 * length (frontier (tr k A q))"
proof (induction k arbitrary: A q)
  case 0 show ?case by (simp add: tr_def frontier_mass_def)
next
  case (Suc k)
  show ?case
  proof (cases "q \<noteq> None \<or> 2^depth_bits * vol A \<le> vol X")
    case True then show ?thesis by (simp add: tr_def frontier_mass_def)
  next
    case False
    have pos: "0 < vol A" using False by (cases "vol A") auto
    let ?t = "\<lambda>p. tr k (fst p) (snd p)"
    have eq: "tr (Suc k) A q = Residual_Split A (map ?t (kids A))"
      using False by (simp add: tr_def case_prod_unfold)
    have sum: "(\<Sum>p\<leftarrow>kids A. route_units vol (?t p)) \<le>
       (\<Sum>p\<leftarrow>kids A. 8 * expanded_work vol (?t p) + 2 * frontier_mass vol (?t p)
                           + 6 * length (frontier (?t p)))"
      by (rule sum_list_mono) (rule Suc.IH)
    have len: "length (concat ys) = sum_list (map length ys)" for ys :: "'z list list"
      by (induction ys) simp_all
    have combine: "u \<le> 8*a + 2*b + 6*n \<Longrightarrow> 0 < m \<Longrightarrow>
      2 * m + 6 + u \<le> 8 * (m+a) + 2*b + 6*n" for u a b n m :: nat by presburger
    show ?thesis unfolding eq using sum pos
      apply (simp only: route_units.simps expanded_work.simps mass_split frontier.simps len
            map_map comp_def sum_list_addf sum_list_const_mult)
      by (rule combine)
  qed
qed

context band_ram
begin

lemma rroute_volume:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
  shows "ttime (rroute mass Ps M fuel d e fk) \<le> 2 * G.vol P + 6"
proof -
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have "length Ps \<le> G.vol P" using card_le_vol[OF subset_trans[OF P region]] distinct_card[OF dis] Ps(2) by simp
  then show ?thesis by (simp add: rroute_time)
qed

theorem residual_route_units:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "route_units G.vol (residual_tree X depth_bits R) \<le>
    (72 * depth_bits + 23) * G.vol R + 6"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
       (meson subset_trans X budget_trial_ok)
  let ?t = "residual_tree X depth_bits R"
  let ?m = "frontier_mass G.vol ?t"
  have slots: "length (frontier ?t) \<le> 3 * ?m + 1"
    using residual_slot_balance[where depth_bits=depth_bits and k="8*depth_bits" and s=None, OF X inv R]
    by (simp add: C.divide_residual_def reserved_def vacant_def; split if_splits; linarith)
  have mass: "128 * ?m \<le> 143 * G.vol R"
    using band_residual_mass[where depth_bits=depth_bits, OF X inv R] by linarith
  have work: "expanded_work G.vol ?t \<le> 8 * depth_bits * ?m"
    using C.residual_work[where k="8*depth_bits" and s=None, OF R] by blast
  have sum: "route_units G.vol ?t \<le> 8 * expanded_work G.vol ?t + 2 * ?m + 6 * length (frontier ?t)"
    unfolding C.divide_residual_def by (rule route_units_tree)
  show ?thesis using slots mass work sum mult_le_mono2[OF mass, of depth_bits]
    by (simp only: algebra_simps; linarith)
qed

text \<open>Only an oversized node calls the splitter. Its volume is
  positive, so the additive term in the layout bound costs at most
  one more unit per unit of volume.\<close>

abbreviation "branch_factor \<equiv> SH * (26 * Suc B.bG + 10)"

lemma rbranch_volume:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and xw: "rws_ok xw"
  shows "ttime (rbranch Ps xw) \<le> branch_factor * G.vol P"
proof -
  have order: "sorted_list_of_set P = Ps" using Ps sorted_set_list by blast
  have inner: "band_allowance P Ps P P + G.vol P + 1 \<le> (26 * Suc B.bG + 10) * G.vol P"
    using constructor_allowance[OF P(1), unfolded order] G.vol_pos[OF P]
    by (simp only: distrib_right; linarith)
  show ?thesis unfolding branch_projection mult.assoc
    by (rule order_trans[OF rshape_spec(4)[OF P(1) Ps xw] mult_le_mono2[OF inner]])
qed

theorem residual_branch_units:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and R: "R \<subseteq> X"
  shows "expanded_work (\<lambda>A. branch_factor * G.vol A) (residual_tree X depth_bits R)
     \<le> branch_factor * (9 * depth_bits * G.vol R)"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
       (meson subset_trans X budget_trial_ok)
  let ?t = "residual_tree X depth_bits R"
  have mass: "8 * frontier_mass G.vol ?t \<le> 9 * G.vol R"
    using band_residual_mass[where depth_bits=depth_bits, OF X inv R] by linarith
  have work: "expanded_work G.vol ?t \<le> 8 * depth_bits * frontier_mass G.vol ?t"
    using C.residual_work[where k="8*depth_bits" and s=None, OF R] by blast
  have bound: "expanded_work G.vol ?t \<le> 9 * depth_bits * G.vol R"
    using work mult_le_mono2[OF mass, of depth_bits] by (simp only: mult_ac; linarith)
  show ?thesis
    by (rule order_trans[OF C.charge_expanded_work[OF R] mult_le_mono2[OF bound]])
       (rule order_refl)
qed

end

ML_val \<open>Deep_Audit.check @{context} @{const_name rroute}\<close>

end
