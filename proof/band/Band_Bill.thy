section \<open>The bill of one band correction\<close>
theory Band_Bill
  imports Band_Rows Band_Merge_Work "HOL-Library.Discrete_Functions"
begin

text \<open>
  A merge round scans each piece once. The block test keeps the bands thin
  enough to pay for the inner merge. Every child loses at least an eighth
  of the mass or halves the diameter, so the children's credit pays for
  the parent. The resulting bound covers the whole fallback subtree.
\<close>

text \<open>A merge with round limit \<open>k\<close> runs at most \<open>k+1\<close> rounds, and each round scans every piece.\<close>

definition merge_bill :: "(nat set \<Rightarrow> nat) \<Rightarrow> band_node \<Rightarrow> nat" where
  "merge_bill vol nd = (case nd of Band_Node P ks t bi outs w bo \<Rightarrow>
     Suc bi * (vol (band_union outs) + sum_list (map (\<lambda>(K,e). vol (K \<inter> band_union outs)) ks)) +
     Suc bo * (vol P + sum_list (map (vol \<circ> snd) outs)))"

abbreviation node_credit :: "nat \<Rightarrow> nat \<Rightarrow> (nat set \<Rightarrow> nat) \<Rightarrow> (nat set \<times> nat) list \<Rightarrow> real" where
  "node_credit M d vol ks \<equiv> (\<Sum>(B,e)\<leftarrow>ks. size_diameter_credit (real M) (real d) (real (vol B)) (real e))"

lemma real_sum_list: "real (sum_list (map f xs)) = sum_list (map (\<lambda>x. real (f x)) xs)"
  by (induction xs) simp_all

subsection \<open>Credits\<close>

lemma log_ratio_ge:
  fixes M y :: real
  assumes "0 < y" "y \<le> M"
  shows "1 - y/M \<le> log 2 M - log 2 y"
proof -
  have M: "0 < M" using assms by simp
  have "ln (y/M) \<le> y/M - 1" by (rule ln_le_minus_one) (use assms M in simp)
  then have a: "1 - y/M \<le> ln M - ln y" using assms M by (simp add: ln_div)
  have b: "0 \<le> ln M - ln y" using assms by simp
  have "(ln M - ln y) * ln 2 \<le> (ln M - ln y) * 1"
    by (rule mult_left_mono) (use b ln_2_less_1 in simp_all)
  then have "ln M - ln y \<le> (ln M - ln y) / ln 2" by (simp add: le_divide_eq)
  also have "\<dots> = log 2 M - log 2 y" by (simp add: log_def diff_divide_distrib)
  finally show ?thesis using a by linarith
qed

text \<open>A child that is an eighth lighter or has half the diameter earns an eighth of its mass.\<close>
lemma kid_credit_eighth:
  fixes M d y e :: real
  assumes y: "0 \<le> y" "y \<le> M" and e: "1 \<le> e" "e \<le> d" and small: "8*y \<le> 7*M \<or> 2*e \<le> d"
  shows "y/8 \<le> size_diameter_credit M d y e"
proof (cases "y = 0")
  case True then show ?thesis by (simp add: size_diameter_credit_def)
next
  case False
  then have yp: "0 < y" using y by simp
  have de: "0 \<le> (log 2 d - log 2 e)/8" using e by simp
  have ym: "0 \<le> log 2 M - log 2 y" using y yp by simp
  show ?thesis
  proof (cases "8*y \<le> 7*M")
    case True
    have "1/8 \<le> 1 - y/M" using True yp y by (simp add: field_simps)
    then have "1/8 \<le> log 2 M - log 2 y" using log_ratio_ge[OF yp y(2)] by linarith
    then have h: "1/8 \<le> (log 2 M - log 2 y) + (log 2 d - log 2 e)/8" using de by linarith
    have "y*(1/8) \<le> y*((log 2 M - log 2 y) + (log 2 d - log 2 e)/8)"
      by (rule mult_left_mono[OF h]) (use yp in simp)
    then show ?thesis by (simp add: size_diameter_credit_def)
  next
    case False
    then have half: "2*e \<le> d" using small by simp
    have "log 2 (2*e) \<le> log 2 d" using half e by simp
    then have "1 \<le> log 2 d - log 2 e" using e by (simp add: log_mult)
    then have "1/8 \<le> (log 2 d - log 2 e)/8" by simp
    then have h: "1/8 \<le> (log 2 M - log 2 y) + (log 2 d - log 2 e)/8" using ym by linarith
    have "y*(1/8) \<le> y*((log 2 M - log 2 y) + (log 2 d - log 2 e)/8)"
      by (rule mult_left_mono[OF h]) (use yp in simp)
    then show ?thesis by (simp add: size_diameter_credit_def)
  qed
qed

subsection \<open>Thin bands\<close>

context settled_balls
begin

lemma prefix_band_vol:
  assumes "lo + w \<le> r" "r + w \<le> hi" "hi \<le> 2*D"
  shows "vol (prefix_band pts r w) \<le> vol (ball hi) - vol (ball lo)"
proof -
  have w: "w \<le> r" using assms(1) by simp
  have eq: "prefix_band pts r w = ball (r+w) - ball (r-w)"
    using prefix_facts(1)[of "r+w"] prefix_facts(1)[of "r-w"] assms w by (simp add: prefix_band_def)
  have lo: "lo \<le> r - w" using assms(1) by simp
  have sub: "ball (r+w) - ball (r-w) \<subseteq> ball hi - ball lo"
    using ball_mono[of "r+w" hi] ball_mono[OF lo] assms(2) by auto
  have fin: "finite (ball hi)" using finite_subset[OF ball_sub finite] .
  have "vol (ball (r+w) - ball (r-w)) \<le> vol (ball hi - ball lo)"
    by (rule sum_mono2[OF finite_Diff[OF fin] sub]) simp
  also have "\<dots> = vol (ball hi) - vol (ball lo)"
  proof -
    have lohi: "lo \<le> hi" using assms by linarith
    show ?thesis by (rule sum_diff_nat[OF finite_subset[OF ball_mono[OF lohi] fin] ball_mono[OF lohi]])
  qed
  finally show ?thesis unfolding eq .
qed

end

context band_divider
begin

subsection \<open>The merge bill of a node\<close>

lemma bill_params: "b * bN \<le> 87*L" "bG^2 \<le> 256*L" "b * bG \<le> 16*L" "bG \<le> L" "b \<le> bG" "b \<le> L"
  "b * bH \<le> 385*L" "b * bG * floor_sqrt L \<le> 16*L" "b * floor_sqrt L \<le> 16*L"
proof -
  let ?x = "(2::nat)^b"
  note pb = band_parameter_bounds[OF refl L_band bG_def refl]
  show "b * bN \<le> 87*L" using pb(2) by (simp add: bN_def)
  show "bG^2 \<le> 256*L" by (rule pb(3))
  have x4: "16 \<le> ?x^4"
  proof -
    have "(2::nat)^4 \<le> (2^b)^4" by (rule power_mono) (use b_pos in \<open>simp_all add: self_le_power\<close>)
    then show ?thesis by simp
  qed
  have "b*bG*1 \<le> b*bG*?x^4" by (rule mult_le_mono2) (use x4 in simp)
  then have "b*bG \<le> b*bG*?x^4" by (simp only: mult_1_right)
  then show bg: "b * bG \<le> 16*L" using pb(4) by (rule le_trans)
  have "16*bG \<le> ?x^4 * bG" using x4 by simp
  also have "\<dots> \<le> b*bG*?x^4" using mult_le_mono1[OF b_pos, of "bG*?x^4"] by (simp add: mult_ac)
  finally have "16*bG \<le> b*bG*?x^4" .
  then have "16*bG \<le> 16*L" using pb(4) by (rule le_trans)
  then show gl: "bG \<le> L" by simp
  have "b < 2^b" by (rule less_exp)
  also have "\<dots> \<le> bG" unfolding bG_def by (simp add: power2_eq_square)
  finally show bb: "b \<le> bG" by simp
  show bl: "b \<le> L" using bb gl by simp
  have "bH * bG \<le> 384*L + bG - 1" unfolding bH_def by (rule div_times_less_eq_dividend)
  then have div: "bH * bG \<le> 384*L + bG" by simp
  have "bG * (b * bH) = b * (bH * bG)" by (simp add: mult_ac)
  also have "\<dots> \<le> b * (384*L + bG)" by (rule mult_le_mono2[OF div])
  also have "\<dots> = (b*384)*L + b*bG" by (simp add: algebra_simps)
  also have "\<dots> \<le> (bG*384)*L + bG*L" by (intro add_le_mono mult_le_mono1) (use bb bl in simp_all)
  also have "\<dots> = bG * (385*L)" by (simp add: algebra_simps)
  finally show "b * bH \<le> 385*L" using params_pos(1) by simp
  have l2: "L = (?x^4)^2" unfolding L_band by (simp flip: power_mult)
  have sq: "floor_sqrt L = ?x^4" unfolding l2 by (rule floor_sqrt_inverse_power2)
  show q: "b * bG * floor_sqrt L \<le> 16*L" using pb(4) unfolding sq .
  have "b * floor_sqrt L * 1 \<le> b * floor_sqrt L * bG" by (rule mult_le_mono2) (use params_pos(1) in simp)
  then have "b * floor_sqrt L \<le> b * bG * floor_sqrt L" by (simp add: mult_ac)
  then show "b * floor_sqrt L \<le> 16*L" using q by (rule le_trans)
qed

text \<open>The children of a node cover it and each earns an eighth of its mass.\<close>
lemma kids_credit:
  assumes P: "P\<subseteq>V" and "kids_ok P ks"
  shows "real (G.vol P) \<le> 8 * node_credit (G.vol P) d G.vol ks"
proof -
  have each: "real (G.vol B) / 8 \<le> size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real e)"
    if "(B,e)\<in>set ks" for B e
  proof (rule kid_credit_eighth)
    have k: "B \<subseteq> P" "1 \<le> e" "e \<le> d" "8*G.vol B \<le> 7*G.vol P \<or> 2*e \<le> d" using assms that by blast+
    show "0 \<le> real (G.vol B)" by simp
    show "real (G.vol B) \<le> real (G.vol P)" using G.vol_mono[OF k(1) P] by simp
    show "1 \<le> real e" "real e \<le> real d" using k by simp_all
    show "8 * real (G.vol B) \<le> 7 * real (G.vol P) \<or> 2 * real e \<le> real d" using k(4) by linarith
  qed
  have cov: "G.vol P \<le> (\<Sum>(B,e)\<leftarrow>ks. G.vol B)" using assms by blast
  have "real (G.vol P) \<le> real (\<Sum>(B,e)\<leftarrow>ks. G.vol B)" using cov by (simp only: of_nat_le_iff)
  also have "\<dots> = (\<Sum>(B,e)\<leftarrow>ks. real (G.vol B))" unfolding case_prod_unfold by (rule real_sum_list)
  finally have "real (G.vol P) \<le> (\<Sum>(B,e)\<leftarrow>ks. real (G.vol B))" .
  also have "\<dots> = 8 * (\<Sum>(B,e)\<leftarrow>ks. real (G.vol B) / 8)" by (simp add: sum_list_const_mult[symmetric] case_prod_unfold)
  also have "\<dots> \<le> 8 * node_credit (G.vol P) d G.vol ks"
    by (intro mult_left_mono sum_list_mono) (use each in auto)
  finally show ?thesis .
qed

lemma vol_Un_le: "finite X \<Longrightarrow> finite Y \<Longrightarrow> G.vol (X \<union> Y) \<le> G.vol X + G.vol Y"
  using sum.union_inter[of X Y "(!) mass"] unfolding G.vol_def by linarith

lemma vol_Union_le:
  "\<forall>x\<in>set xs. finite (f x) \<Longrightarrow> G.vol (\<Union>(set (map f xs))) \<le> sum_list (map (G.vol \<circ> f) xs)"
proof (induction xs)
  case Nil then show ?case by (simp add: G.vol_def)
next
  case (Cons x xs)
  have "finite (\<Union>(set (map f xs)))" using Cons.prems by auto
  then show ?case using vol_Un_le[of "f x" "\<Union>(set (map f xs))"] Cons by auto
qed

lemma credit_nonneg:
  assumes "B \<subseteq> P" "P \<subseteq> V"
  shows "0 \<le> size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d)"
proof (cases "G.vol B = 0")
  case False
  have "G.vol B \<le> G.vol P" by (rule G.vol_mono[OF assms])
  then have "log 2 (real (G.vol B)) \<le> log 2 (real (G.vol P))" using False by simp
  then show ?thesis by (simp add: size_diameter_credit_def)
qed (simp add: size_diameter_credit_def)

end

subsection \<open>The bill of one scale\<close>

lemma credit_anti:
  "0 \<le> y \<Longrightarrow> 1 \<le> e' \<Longrightarrow> e' \<le> e \<Longrightarrow> size_diameter_credit M d y e \<le> size_diameter_credit M d y e'"
  unfolding size_diameter_credit_def by (intro mult_left_mono) simp_all

lemma call_inv_clip: "call_inv E c P d \<Longrightarrow> call_inv E c P (min d (4 * card P))"
  unfolding call_inv_def min_def by auto

lemma sum_list_filter_zero:
  "(\<And>x. x \<in> set xs \<Longrightarrow> \<not> p x \<Longrightarrow> f x = 0) \<Longrightarrow> sum_list (map f (filter p xs)) = (sum_list (map f xs) :: 'a::comm_monoid_add)"
  by (induction xs) auto

lemma refinement_union: "padded_refinement E c t P ls \<Longrightarrow> \<Union>(set ls) = P"
  by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)

text \<open>The calls that the solver makes. \<open>band_traced\<close> evaluates \<open>band_regions\<close> and records
  each call with its region, its clipped diameter and the calls that it makes in turn. Its
  answer is the solver's answer, so the recorded tree is the solver's own.\<close>

primrec band_traced where
  "band_traced order trial shape join 0 = (\<lambda>X inc. (NegCycle, Call X (min inc (4*length (order X))) []))"
| "band_traced order trial shape join (Suc k) = (\<lambda>X incoming.
    let vs=order X; d=min incoming (4*length vs) in
    if vs=[] then (Return [], Call X d []) else case trial vs of potential_ops.GNeg \<Rightarrow> (NegCycle, Call X d [])
      | potential_ops.GDone ys \<Rightarrow> (Return ys, Call X d []) | potential_ops.GMore \<Rightarrow>
        (if length vs\<le>16 \<or> d<2 then (NegCycle, Call X d [])
         else (execute_band order join (\<lambda>K e. fst (band_traced order trial shape join k K e)) (shape X d),
           Call X d (map (\<lambda>(K,e). snd (band_traced order trial shape join k K e)) (node_kids (shape X d))))))"

context word_rows
begin

text \<open>The call tree follows \<open>band_regions\<close>. A trial that asks for more leads to
  a split only for regions with over sixteen vertices and \<open>d \<ge> 2\<close>.
  Empty children return at once and are omitted.\<close>

fun region_calls :: "(nat set \<Rightarrow> nat \<Rightarrow> band_node) \<Rightarrow> (nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat call" where
  "region_calls layout c 0 X inc = Call X (min inc (4*card X)) []"
| "region_calls layout c (Suc k) X inc = (let d = min inc (4*card X) in
     if X = {} \<or> trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
       \<or> card X \<le> 16 \<or> d < 2 then Call X d []
     else Call X d (map (\<lambda>(K,e). region_calls layout c k K e) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (layout X d)))))"

definition region_work :: "(nat set \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> nat call \<Rightarrow> real" where
  "region_work account s = 17 * real (sum ((!) masses) (piece s)) +
     (if children s = [] then 0 else real (account (piece s) (dpar s)))"

lemma region_calls_top: "piece (region_calls layout c k X inc) = X" "dpar (region_calls layout c k X inc) = min inc (4*card X)"
  by (cases k; simp add: Let_def)+

abbreviation "region_trace layout c k \<equiv> band_traced sorted_list_of_set (trial_region N (st True) (to True) (eid True) (costs c))
   layout (signed_rows.combine N (st True) (to True) (eid True) (costs c)) k"

lemma empty_region_call: "tsum (region_work account) (region_calls layout c k {} e) = 0"
  by (cases k) (simp_all add: tsum.simps region_work_def Let_def)

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
    and layout :: "nat set \<Rightarrow> nat \<Rightarrow> band_node"
    and account :: "nat set \<Rightarrow> nat \<Rightarrow> nat"
    and unit_price :: nat
  assumes factor: "1 \<le> unit_price" "unit_price \<le> bandL"
    and layout_ok: "\<And>X d. X \<subseteq> V \<Longrightarrow> X \<noteq> {} \<Longrightarrow> call_inv edges c X d \<Longrightarrow>
      2 \<le> d \<Longrightarrow> d \<le> 4*card X \<Longrightarrow>
      node_domain (layout X d) = X \<and> band_lawful edges c d (layout X d) \<and>
      (\<forall>(B,e)\<in>set(node_kids(layout X d)). call_inv edges c B e \<and> B\<subseteq>X \<and> 1\<le>e \<and>
        sum ((!) masses) B+e < sum ((!) masses) X+d)"
    and price_ok: "\<And>X d. X \<subseteq> V \<Longrightarrow> X \<noteq> {} \<Longrightarrow> call_inv edges c X d \<Longrightarrow>
      2 \<le> d \<Longrightarrow> d \<le> 4*card X \<Longrightarrow>
      real unit_price * (real (account X d) + 17 * real (sum ((!) masses) X))
        \<le> 2^25 * real bandL * node_credit (sum ((!) masses) X) d (sum ((!) masses)) (node_kids (layout X d))"
    and shape_ok: "\<And>X d. X \<subseteq> V \<Longrightarrow> X \<noteq> {} \<Longrightarrow> call_inv edges c X d \<Longrightarrow>
      2 \<le> d \<Longrightarrow> d \<le> 4*card X \<Longrightarrow>
      (\<forall>(B,e)\<in>set (node_kids (layout X d)). B \<subseteq> X \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv edges c B e) \<and>
      sum ((!) masses) X \<le> (\<Sum>(B,e)\<leftarrow>node_kids (layout X d). sum ((!) masses) B) \<and>
      (\<Sum>(B,e)\<leftarrow>node_kids (layout X d). Phi (real bandL) (real (sum ((!) masses) B)) (real e))
        \<le> Phi (real bandL) (real (sum ((!) masses) X)) (real d)"
begin

lemma region_calls_ok:
  assumes "X \<subseteq> V" "1 \<le> inc" "call_inv edges c X inc" "X \<noteq> {}" "s \<in> subtrees (region_calls layout c k X inc)"
  shows "piece s \<subseteq> V \<and> piece s \<noteq> {} \<and> 1 \<le> dpar s \<and> dpar s \<le> 4*card (piece s) \<and> call_inv edges c (piece s) (dpar s) \<and>
    (children s \<noteq> [] \<longrightarrow> 2 \<le> dpar s \<and>
      map (\<lambda>i. (piece i, dpar i)) (children s) =
        map (\<lambda>(K,e). (K, min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (layout (piece s) (dpar s)))))"
using assms proof (induction k arbitrary: X inc s)
  case 0
  have f: "finite X" using 0(1) by (rule finite_subset) simp
  have "1 \<le> card X" using f 0(4) by (simp add: Suc_le_eq card_gt_0_iff)
  then show ?case using 0 call_inv_clip[OF 0(3)] by (simp add: subtrees.simps)
next
  case (Suc k)
  let ?d = "min inc (4*card X)"
  let ?ks = "filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (layout X ?d))"
  have f: "finite X" using Suc.prems(1) by (rule finite_subset) simp
  have c1: "1 \<le> card X" using f Suc.prems(4) by (simp add: Suc_le_eq card_gt_0_iff)
  have inv: "call_inv edges c X ?d" by (rule call_inv_clip[OF Suc.prems(3)])
  have top: "1 \<le> ?d" "?d \<le> 4*card X" using c1 Suc.prems(2) by simp_all
  show ?case
  proof (cases "X = {} \<or> trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
       \<or> card X \<le> 16 \<or> ?d < 2")
    case True
    then have t: "region_calls layout c (Suc k) X inc = Call X ?d []" by (simp add: Let_def)
    show ?thesis using Suc.prems(5) Suc.prems(1,4) top inv unfolding t by (simp add: subtrees.simps)
  next
    case False
    have "\<not> ?d < 2" using False by blast
    then have two: "2 \<le> ?d" by linarith
    have t: "region_calls layout c (Suc k) X inc = Call X ?d (map (\<lambda>(K,e). region_calls layout c k K e) ?ks)"
      using False by (simp add: Let_def)
    note nf = shape_ok[OF Suc.prems(1,4) inv two top(2)]
    have kid: "K \<subseteq> V \<and> 1 \<le> e \<and> call_inv edges c K e \<and> K \<noteq> {}" if m: "(K,e) \<in> set ?ks" for K e
    proof -
      have m': "(K,e) \<in> set (node_kids (layout X ?d))" "K \<noteq> {}" using m by auto
      have "K \<subseteq> X \<and> 1 \<le> e \<and> call_inv edges c K e" using nf m'(1) by blast
      then show ?thesis using Suc.prems(1) m'(2) by blast
    qed
    have mp: "map (\<lambda>i. (piece i, dpar i)) (map (\<lambda>(K,e). region_calls layout c k K e) ?ks) = map (\<lambda>(K,e). (K, min e (4*card K))) ?ks"
      by (simp add: region_calls_top case_prod_unfold)
    from Suc.prems(5) consider "s = Call X ?d (map (\<lambda>(K,e). region_calls layout c k K e) ?ks)"
      | K e where "(K,e) \<in> set ?ks" "s \<in> subtrees (region_calls layout c k K e)"
      unfolding t by (auto simp: subtrees.simps)
    then show ?thesis
    proof cases
      case 1
      have ch: "children s \<noteq> [] \<longrightarrow> 2 \<le> dpar s \<and> map (\<lambda>i. (piece i, dpar i)) (children s) =
          map (\<lambda>(K,e). (K, min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (layout (piece s) (dpar s))))"
        unfolding 1 call.sel using two mp by simp
      show ?thesis using ch Suc.prems(1,4) top inv unfolding 1 call.sel by simp
    next
      case 2
      show ?thesis using Suc.IH[of K e s] kid[OF 2(1)] 2(2) by blast
    qed
  qed
qed

text \<open>The recorded calls have the bill of \<open>region_calls\<close>. They add only the calls on empty
  children, which cost nothing; a node always has a nonempty child, because its children
  cover its region.\<close>

lemma region_trace_bill:
  assumes "X \<subseteq> V" "1 \<le> inc" "call_inv edges c X inc"
  shows "tsum (region_work account) (snd (region_trace layout c k X inc)) = tsum (region_work account) (region_calls layout c k X inc)"
using assms proof (induction k arbitrary: X inc)
  case 0 then show ?case by (simp add: tsum.simps region_work_def)
next
  case (Suc k)
  let ?d = "min inc (4*card X)"
  let ?ks = "node_kids (layout X ?d)"
  let ?ne = "filter (\<lambda>(K,e). K \<noteq> {}) ?ks"
  have f: "finite X" using Suc.prems(1) by (rule finite_subset) simp
  show ?case
  proof (cases "X = {} \<or> trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
       \<or> card X \<le> 16 \<or> ?d < 2")
    case True
    have tr: "snd (region_trace layout c (Suc k) X inc) = Call X ?d []"
      using True f by (cases "trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X)" rule: potential_ops.gres.exhaust)
        (auto simp: Let_def potential_ops.gres.case)
    have bc: "region_calls layout c (Suc k) X inc = Call X ?d []" using True by (simp add: Let_def)
    show ?thesis unfolding tr bc ..
  next
    case False
    have ne: "X \<noteq> {}" and gm: "trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) = potential_ops.GMore"
      and big: "\<not> card X \<le> 16" using False by blast+
    have "\<not> ?d < 2" using False by blast
    then have two: "2 \<le> ?d" by linarith
    have vs: "sorted_list_of_set X \<noteq> []" using f ne by simp
    let ?A = "map (\<lambda>(K,e). snd (region_trace layout c k K e)) ?ks"
    let ?B = "map (\<lambda>(K,e). region_calls layout c k K e) ?ne"
    have tr: "snd (region_trace layout c (Suc k) X inc) = Call X ?d ?A"
      by (simp add: vs gm big not_less[THEN iffD2, OF two] Let_def potential_ops.gres.case)
    have bc: "region_calls layout c (Suc k) X inc = Call X ?d ?B" using False by (simp add: Let_def)
    have inv: "call_inv edges c X ?d" by (rule call_inv_clip[OF Suc.prems(3)])
    note lay = layout_ok[OF Suc.prems(1) ne inv two min.cobounded2]
    have kid: "K \<subseteq> V \<and> 1 \<le> e \<and> call_inv edges c K e" if m: "(K,e) \<in> set ?ks" for K e
    proof -
      have "K \<subseteq> X \<and> 1 \<le> e \<and> call_inv edges c K e" using lay m by blast
      then show ?thesis using Suc.prems(1) by blast
    qed
    have cover: "\<Union>(set (map fst ?ks)) = X"
    proof -
      obtain P ks t bi outs w bo where nd: "layout X ?d = Band_Node P ks t bi outs w bo"
        by (cases "layout X ?d")
      have r: "padded_refinement edges c t P (map fst ks)" and p: "P = X" using lay unfolding nd band_lawful_def by auto
      have "\<Union>(set (map fst ks)) = P" by (rule refinement_union[OF r])
      then show ?thesis using p nd by simp
    qed
    have some: "?ne \<noteq> []"
    proof
      assume "?ne = []"
      then have "\<forall>z\<in>set ?ks. fst z = {}" by (auto simp: filter_empty_conv)
      then have "\<Union>(set (map fst ?ks)) = {}" by auto
      then show False using cover ne by simp
    qed
    then have ks: "?ks \<noteq> []" by auto
    have w: "region_work account (Call X ?d ?A) = region_work account (Call X ?d ?B)"
      using some ks by (simp add: region_work_def)
    have each: "tsum (region_work account) (snd (region_trace layout c k K e)) = tsum (region_work account) (region_calls layout c k K e)"
      if "(K,e) \<in> set ?ks" for K e
      using kid[OF that] Suc.IH by blast
    have "sum_list (map (tsum (region_work account)) ?A) = sum_list (map (\<lambda>(K,e). tsum (region_work account) (region_calls layout c k K e)) ?ks)"
      by (simp only: map_map comp_def case_prod_unfold) (rule arg_cong[where f=sum_list], rule map_cong, rule refl, use each in auto)
    also have "\<dots> = sum_list (map (\<lambda>(K,e). tsum (region_work account) (region_calls layout c k K e)) ?ne)"
      by (rule sum_list_filter_zero[symmetric]) (auto simp: empty_region_call)
    also have "\<dots> = sum_list (map (tsum (region_work account)) ?B)"
      by (simp only: map_map comp_def case_prod_unfold)
    finally have kids_eq: "sum_list (map (tsum (region_work account)) ?A) = sum_list (map (tsum (region_work account)) ?B)" .
    show ?thesis unfolding tr bc tsum.simps w kids_eq ..
  qed
qed

text \<open>The reconstruction potential at the root pays for the band subtree, including its
  trials, the merges and the budgeted searches.\<close>
theorem region_subtree_bill:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and inc: "call_inv edges c X inc" "1 \<le> inc"
  defines "m \<equiv> real (sum ((!) masses) X)" and "d \<equiv> real (min inc (4*card X))"
  shows "tsum (region_work account) (region_calls layout c k X inc) \<le>
    (2^25*real bandL/real unit_price)*((143/128)*reconstruction_price (real bandL) m d + Phi (real bandL) m d)"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  let ?tree = "region_calls layout c k X inc"
  let ?mass = "\<lambda>s. real (sum ((!) masses) (piece s))" and ?diam = "\<lambda>s. real (dpar s)"
  let ?L = "real bandL" and ?b = "real unit_price"
  have vol: "R.vol = sum ((!) masses)" by (simp add: R.vol_def[abs_def])
  note ok = region_calls_ok[OF X(1) inc(2,1) X(2)]
  have hyp: "piece s \<subseteq> V" "piece s \<noteq> {}" "call_inv edges c (piece s) (dpar s)" "2 \<le> dpar s" "dpar s \<le> 4*card (piece s)"
    if "s \<in> subtrees (region_calls layout c k X inc)" "children s \<noteq> []" for s
    using ok[OF that(1)] that(2) by blast+
  have L1: "1 \<le> ?L" by (simp add: band_levels_def)
  have b1: "1 \<le> ?b" using factor(1) by simp
  have bL: "?b \<le> ?L" using factor(2) by simp
  \<comment> \<open>Sums over the children are sums over the nonempty kids.\<close>
  have kidsum: "sum_list (map f (children s)) = sum_list (map (\<lambda>(K,e). g K (min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (layout (piece s) (dpar s)))))"
    if s: "s \<in> subtrees ?tree" "children s \<noteq> []" and fg: "\<And>i. f i = g (piece i) (dpar i)" for s and f :: "nat call \<Rightarrow> real" and g
  proof -
    have "map f (children s) = map (\<lambda>(K,e). g K e) (map (\<lambda>i. (piece i, dpar i)) (children s))"
      by (simp add: fg comp_def)
    also have "\<dots> = map (\<lambda>(K,e). g K e) (map (\<lambda>(K,e). (K, min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (layout (piece s) (dpar s)))))"
      using ok[OF s(1)] s(2) by simp
    finally show ?thesis by (simp add: comp_def case_prod_unfold)
  qed
  let ?rate = "2^25/?b"
  let ?price = "\<lambda>s. (143/128)*reconstruction_price ?L (?mass s) (?diam s) + Phi ?L (?mass s) (?diam s)"
  have rate: "0 \<le> ?rate" using b1 by simp
  have tw: "tsum (region_work account) ?tree \<le> (?rate*?L) * ?price ?tree"
  proof (rule product_tree_price[where L="?L" and K="?rate" and mass="?mass" and diam="?diam", OF L1 rate])
    fix s assume s: "s \<in> subtrees ?tree"
    note o = ok[OF s]
    have pos: "1 \<le> R.vol (piece s)" by (rule R.vol_pos) (use o in blast)+
    have lv: "log 2 (real (R.vol (piece s))) \<le> ?L" by (rule R.log_vol_le) (use o in blast)+
    have cv: "card (piece s) \<le> R.vol (piece s)" by (rule R.card_le_vol) (use o in blast)
    have ld: "log 2 (?diam s) \<le> 3*?L"
    proof -
      have "?diam s \<le> 4 * real (R.vol (piece s))" using o cv by simp
      then have "log 2 (?diam s) \<le> log 2 (4 * real (R.vol (piece s)))" using o by simp
      also have "\<dots> = 2 + log 2 (real (R.vol (piece s)))"
      proof -
        have l4: "log 2 (4::real) = 2" using log_pow_cancel[of "2::real" 2] by simp
        show ?thesis using pos by (simp add: log_mult l4)
      qed
      finally show ?thesis using lv L1 by linarith
    qed
    show "1 \<le> ?mass s \<and> log 2 (?mass s) \<le> ?L \<and> 1 \<le> ?diam s \<and> log 2 (?diam s) \<le> 3*?L"
    proof (intro conjI)
      show "1 \<le> ?mass s" using pos unfolding vol by (simp del: of_nat_sum)
      show "log 2 (?mass s) \<le> ?L" using lv unfolding vol .
      show "1 \<le> ?diam s" using o by simp
    qed (rule ld)
  next
    fix s i assume s: "s \<in> subtrees ?tree" and i: "i \<in> set (children s)"
    note o = ok[OF s]
    have ne: "children s \<noteq> []" using i by auto
    have "(piece i, dpar i) \<in> set (map (\<lambda>i. (piece i, dpar i)) (children s))" using i by simp
    then obtain K e where k: "(K,e) \<in> set (node_kids (layout (piece s) (dpar s)))" "piece i = K" "dpar i = min e (4*card K)"
      using o ne by auto
    have kf: "K \<subseteq> piece s" "e \<le> dpar s"
      using shape_ok[OF hyp[OF s ne]] k(1) by blast+
    have "R.vol K \<le> R.vol (piece s)" by (rule R.vol_mono[OF kf(1)]) (use o in blast)
    then show "?mass i \<le> ?mass s \<and> ?diam i \<le> ?diam s" using k kf unfolding vol by (simp del: of_nat_sum)
  next
    fix s assume s: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    note o = ok[OF s]
    note nf = shape_ok[OF hyp[OF s ne]]
    let ?ks = "node_kids (layout (piece s) (dpar s))"
    have zero: "\<And>x. x \<in> set ?ks \<Longrightarrow> \<not> (\<lambda>(K,e). K \<noteq> {}) x \<Longrightarrow> (\<lambda>(K,e). real (sum ((!) masses) K)) x = 0" by auto
    have "?mass s \<le> (\<Sum>(B,e)\<leftarrow>?ks. real (sum ((!) masses) B))"
    proof -
      have "sum ((!) masses) (piece s) \<le> (\<Sum>(B,e)\<leftarrow>?ks. sum ((!) masses) B)" using nf o ne by blast
      then have "real (sum ((!) masses) (piece s)) \<le> real (\<Sum>(B,e)\<leftarrow>?ks. sum ((!) masses) B)"
        by (simp only: of_nat_le_iff)
      also have "\<dots> = (\<Sum>(B,e)\<leftarrow>?ks. real (sum ((!) masses) B))"
        unfolding case_prod_unfold by (rule real_sum_list)
      finally show ?thesis .
    qed
    also have "\<dots> = sum_list (map (\<lambda>(K,e). real (sum ((!) masses) K)) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
      by (rule sum_list_filter_zero[symmetric]) (rule zero)
    also have "\<dots> = sum_list (map ?mass (children s))"
      by (rule kidsum[OF s ne, symmetric]) simp
    finally show "?mass s \<le> sum_list (map ?mass (children s))" .
  next
    fix s assume s: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    note o = ok[OF s]
    note nf = shape_ok[OF hyp[OF s ne]]
    let ?ks = "node_kids (layout (piece s) (dpar s))"
    let ?ph = "\<lambda>K e. Phi ?L (real (sum ((!) masses) K)) (real e)"
    have kk: "K \<subseteq> piece s \<and> 1 \<le> e" if "(K,e) \<in> set ?ks" for K e using nf o ne that by blast
    have "sum_list (map (\<lambda>i. Phi ?L (?mass i) (?diam i)) (children s)) = sum_list (map (\<lambda>(K,e). ?ph K (min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
      by (rule kidsum[OF s ne]) simp
    also have "\<dots> \<le> sum_list (map (\<lambda>(K,e). ?ph K e) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
    proof (rule sum_list_mono, clarify)
      fix K e assume m: "(K,e) \<in> set (filter (\<lambda>(K,e). K \<noteq> {}) ?ks)"
      have k: "K \<subseteq> piece s" "1 \<le> e" "K \<noteq> {}" using kk m by auto
      have fK: "finite K" using finite_subset[OF k(1)] o by (meson finite_lessThan finite_subset)
      have "1 \<le> card K" using fK k(3) by (simp add: Suc_le_eq card_gt_0_iff)
      then have m1: "1 \<le> real (min e (4*card K))" using k(2) by simp
      have v1: "1 \<le> R.vol K" by (rule R.vol_pos) (use k o in blast)+
      have g: "real (sum ((!) masses) K) = 0 \<or> 1 \<le> real (sum ((!) masses) K)"
        using v1 unfolding vol by (simp del: of_nat_sum)
      show "?ph K (min e (4*card K)) \<le> ?ph K e"
        using Phi_le[OF _ g order_refl m1, of ?L "real e"] L1 by (simp add: Phi_def)
    qed
    also have "\<dots> = sum_list (map (\<lambda>(K,e). ?ph K e) ?ks)"
      by (rule sum_list_filter_zero) (auto simp: Phi_def)
    also have "\<dots> \<le> Phi ?L (?mass s) (?diam s)" using nf o ne by blast
    finally show "(\<Sum>i\<leftarrow>children s. Phi ?L (?mass i) (?diam i)) \<le> Phi ?L (?mass s) (?diam s)" .
  next
    fix s assume s: "s \<in> subtrees ?tree" and leaf: "children s = []"
    have "17 \<le> (?rate*?L)" using b1 bL by (simp add: le_divide_eq)
    then have "17 * ?mass s \<le> (?rate*?L) * ?mass s" by (rule mult_right_mono) (simp del: of_nat_sum)
    then show "region_work account s \<le> (?rate*?L) * ?mass s" using leaf by (simp add: region_work_def del: of_nat_sum)
  next
    fix s assume s: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    note o = ok[OF s]
    let ?ks = "node_kids (layout (piece s) (dpar s))"
    let ?cr = "\<lambda>K e. size_diameter_credit (?mass s) (?diam s) (real (sum ((!) masses) K)) (real e)"
    have nb: "?b * (real (account (piece s) (dpar s)) + 17 * ?mass s)
        \<le> 2^25 * ?L * node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks"
      by (rule price_ok[OF hyp[OF s ne]])
    have kk: "1 \<le> e" if "(K,e) \<in> set ?ks" for K e using shape_ok[OF hyp[OF s ne]] that by blast
    have "node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks
        = sum_list (map (\<lambda>(K,e). ?cr K e) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
      by (rule sum_list_filter_zero[symmetric]) (auto simp: size_diameter_credit_def)
    also have "\<dots> \<le> sum_list (map (\<lambda>(K,e). ?cr K (min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
    proof (rule sum_list_mono, clarify)
      fix K e assume m: "(K,e) \<in> set (filter (\<lambda>(K,e). K \<noteq> {}) ?ks)"
      have m': "(K,e) \<in> set ?ks" "K \<noteq> {}" using m by auto
      have "K \<subseteq> piece s \<and> 1 \<le> e" using shape_ok[OF hyp[OF s ne]] m'(1) by blast
      then have k: "1 \<le> e" "K \<noteq> {}" "K \<subseteq> V" using m'(2) hyp(1)[OF s ne] by auto
      have fK: "finite K" using k(3) by (meson finite_lessThan finite_subset)
      have "1 \<le> card K" using fK k(2) by (simp add: Suc_le_eq card_gt_0_iff)
      then show "?cr K e \<le> ?cr K (min e (4*card K))" by (intro credit_anti) (use k in \<open>simp_all del: of_nat_sum\<close>)
    qed
    also have "\<dots> = sum_list (map (\<lambda>i. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i)) (children s))"
      by (rule kidsum[OF s ne, symmetric]) simp
    finally have cr: "node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks
        \<le> sum_list (map (\<lambda>i. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i)) (children s))" .
    let ?S = "sum_list (map (\<lambda>i. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i)) (children s))"
    have step: "2^25 * ?L * node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks \<le> 2^25 * ?L * ?S"
      by (rule mult_left_mono[OF cr]) (use L1 in simp)
    have cw: "region_work account s = real (account (piece s) (dpar s)) + 17 * ?mass s"
      using ne by (simp add: region_work_def del: of_nat_sum)
    have "?b * region_work account s \<le> 2^25 * ?L * ?S" unfolding cw by (rule order_trans[OF nb step])
    then have "region_work account s \<le> 2^25 * ?L * ?S / ?b" using b1 by (simp add: le_divide_eq mult.commute del: of_nat_sum)
    also have "\<dots> = (?rate*?L) * ?S" by (simp del: of_nat_sum)
    finally show "region_work account s \<le> (?rate*?L) * ?S" .
  qed
  show ?thesis using tw unfolding region_calls_top m_def d_def by (simp only: mult_ac divide_inverse)
qed

end

subsection \<open>Application to the band grid\<close>

text \<open>A call scans its region at most seventeen times in its trial. A call that builds a node
  also pays the two merges, the budgeted searches at \<open>\<surd>L+1\<close> per unit, and one unit per vertex
  for its centers.\<close>

definition band_bill_at :: "(nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat" where
  "band_bill_at c X d = merge_bill (sum ((!) masses)) (band_shape_at c X d) +
     band_csr.band_allowance masses bandL N st to eid (costs c) (d div 64) (\<lambda>_ h. h) bandb X (sorted_list_of_set X) X X
       * Suc (floor_sqrt bandL) + sum ((!) masses) X"

abbreviation "call_work c \<equiv> region_work (band_bill_at c)"

end

end
