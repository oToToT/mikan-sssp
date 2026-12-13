section \<open>Dyadic arrival times\<close>
theory Aligned_Arrival
  imports "Mikan_Spec.SSSP_Spec"
begin

fun grain :: "nat \<Rightarrow> nat" where
  "grain w = (if w < 4 then 1 else 2 * grain (w div 2))"

declare grain.simps[simp del]

lemma grain_small: "w < 4 \<Longrightarrow> grain w = 1" by (subst grain.simps) simp
lemma grain_double: "4 \<le> w \<Longrightarrow> grain w = 2 * grain (w div 2)" by (subst grain.simps) simp

lemma grain_shape:
  "(\<exists>i. grain w = 2^i) \<and> w < 4 * grain w \<and> (2 \<le> w \<longrightarrow> 2 * grain w \<le> w)"
proof (induction w rule: less_induct)
  case (less w)
  show ?case
  proof (cases "w < 4")
    case True
    then show ?thesis by (simp add: grain_small; intro exI[of _ 0]; simp)
  next
    case False
    obtain i where eq: "grain (w div 2) = 2^i" and a: "w div 2 < 4 * grain (w div 2)"
      and b: "2 * grain (w div 2) \<le> w div 2"
      using less.IH[of "w div 2"] False by (auto; presburger)
    have eq': "grain w = 2 * grain (w div 2)" by (rule grain_double) (use False in simp)
    show ?thesis unfolding eq' by (intro conjI impI exI[of _ "Suc i"]) (use eq a b in \<open>simp; presburger\<close>)+
  qed
qed

lemma grain_pos[simp]: "0 < grain w" using grain_shape[of w] by auto
lemma grain_four: "w < 4 * grain w" using grain_shape by blast
lemma grain_half: "2 \<le> w \<Longrightarrow> 2 * grain w \<le> w" using grain_shape by blast

definition arrival :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "arrival t w = (t+w) div grain w * grain w"

lemma arrival_upper: "arrival t w \<le> t+w" by (simp add: arrival_def)

lemma arrival_lower: "2*t+w \<le> 2*arrival t w"
proof (cases "w < 2")
  case True
  have "grain w = 1" by (rule grain_small) (use True in arith)
  then show ?thesis by (simp add: arrival_def)
next
  case False
  have m: "(t+w) mod grain w < grain w" by simp
  have eq: "arrival t w + (t+w) mod grain w = t+w" by (simp add: arrival_def)
  show ?thesis using m eq grain_half[of w] False by arith
qed

lemma arrival_mono: "s \<le> t \<Longrightarrow> arrival s w \<le> arrival t w"
  unfolding arrival_def by (intro mult_le_mono1 div_le_mono add_right_mono)

lemma arrival_zero[simp]: "arrival t 0 = t"
  by (simp add: arrival_def grain_small)

lemma arrival_cutoff:
  assumes "t \<le> R" "2*(R-t) < w"
  shows "R < arrival t w"
  using assms arrival_lower[of t w] by arith

definition clock_step :: "int \<Rightarrow> int \<Rightarrow> int" where
  "clock_step t w = int (arrival (nat t) (nat w))"

lemma clock_step_mono: "s \<le> t \<Longrightarrow> clock_step s w \<le> clock_step t w"
  by (simp add: clock_step_def arrival_mono nat_mono)
lemma clock_step_inc: "t \<le> clock_step t w"
  using arrival_lower[of "nat t" "nat w"] by (simp add: clock_step_def; linarith)
lemma clock_step_upper: "0 \<le> t \<Longrightarrow> 0 \<le> w \<Longrightarrow> clock_step t w \<le> t+w"
  using arrival_upper[of "nat t" "nat w"] by (simp add: clock_step_def; linarith)
lemma clock_step_lower: "2*t+w \<le> 2*clock_step t w"
  using arrival_lower[of "nat t" "nat w"] by (simp add: clock_step_def; linarith)

definition arc_clock :: "arc list \<Rightarrow> int" where
  "arc_clock p = fold (\<lambda>(_,_,w) t. clock_step t w) p 0"

lemma arc_clock_empty[simp]: "arc_clock [] = 0" by (simp add: arc_clock_def)
lemma arc_clock_snoc: "arc_clock (p @ [(x,y,w)]) = clock_step (arc_clock p) w"
  by (simp add: arc_clock_def)
lemma arc_clock_seed[simp]: "arc_clock ((x,y,0)#p) = arc_clock p"
  by (simp add: arc_clock_def clock_step_def)
lemma arc_clock_nonneg: "0 \<le> arc_clock p"
  by (cases p rule: rev_cases) (auto simp: arc_clock_snoc clock_step_def split: prod.splits)

end
