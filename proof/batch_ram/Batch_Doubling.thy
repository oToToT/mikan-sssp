section \<open>Two seeded directions with a common budget\<close>
theory Batch_Doubling
  imports Batch_Probe
begin

text \<open>None at the outer level means retry. At the inner level it
  means that both directions are heavy. A Boolean answer selects the
  stored records of a light direction. Ties go to the out-search.\<close>

fun light_block :: "band_choice \<Rightarrow> bool" where
  "light_block (Heavy_Block _) = False"
| "light_block (Light_Cut _ _) = True"

fun batch_vote :: "batch_indicator \<Rightarrow> batch_indicator \<Rightarrow> bool option option" where
  "batch_vote None None = None"
| "batch_vote (Some (x,p)) None = (if light_block x then Some (Some True) else None)"
| "batch_vote None (Some (y,q)) = (if light_block y then Some (Some False) else None)"
| "batch_vote (Some (x,p)) (Some (y,q)) =
    Some (if light_block x \<and> (\<not>light_block y \<or> p \<le> q) then Some True
      else if light_block y then Some False else None)"

definition needed :: "band_choice \<Rightarrow> nat \<Rightarrow> band_choice \<Rightarrow> nat \<Rightarrow> nat" where
  "needed x p y q = (if light_block x then if light_block y then min p q else p
                     else if light_block y then q else max p q)"

definition selected :: "band_choice \<Rightarrow> nat \<Rightarrow> band_choice \<Rightarrow> nat \<Rightarrow> bool option" where
  "selected x p y q = (if light_block x \<and> (\<not>light_block y \<or> p \<le> q) then Some True
                       else if light_block y then Some False else None)"

lemma batch_vote_at:
  "batch_vote (if p \<le> b then Some (x,p) else None) (if q \<le> b then Some (y,q) else None)
   = (if needed x p y q \<le> b then Some (selected x p y q) else None)"
  unfolding needed_def selected_def by (auto split: if_splits)

lemma needed_between:
  assumes "a \<le> p" "a \<le> q" "p \<le> T" "q \<le> T"
  shows "a \<le> needed x p y q" "needed x p y q \<le> T"
  using assms unfolding needed_def by (auto simp: min_def max_def)

lemma selected_cost:
  "selected x p y q = Some True \<Longrightarrow> light_block x \<and> needed x p y q = p"
  "selected x p y q = Some False \<Longrightarrow> light_block y \<and> needed x p y q = q"
  "selected x p y q = None \<Longrightarrow> \<not> light_block x \<and> \<not> light_block y"
  unfolding selected_def needed_def by (auto simp: min_def split: if_splits)

text \<open>For threshold q the sum of the failed budgets is less than
  twice q. The last trial uses at most twice q, even when the final
  doubling is clipped at the remaining mass. Pay both directions.\<close>

lemma double_threshold:
  fixes T q a :: nat
  assumes attempt: "\<And>b. trial b = (if q \<le> b then Some z else None)"
    and bound: "0 < a" "a \<le> T" "q \<le> T" "T \<le> a*2^k"
  shows "\<exists>last spent. double_until T trial (Suc k) a = (Some z,last,spent) \<and>
    q \<le> last \<and> last \<le> T \<and> last \<le> max a (2*q) \<and>
    spent + 2*a \<le> 4 * max a (2*q)"
  using bound
proof (induction k arbitrary: a)
  case 0
  then have "a = T" by simp
  then show ?case using "0.prems" by (intro exI[of _ a] exI[of _ "2*a"]) (simp add: attempt; arith)
next
  case (Suc k)
  show ?case
  proof (cases "q \<le> a")
    case True then show ?thesis using Suc.prems by (intro exI[of _ a] exI[of _ "2*a"]) (simp add: attempt; arith)
  next
    case False
    let ?b = "min (2*a) T"
    have n: "0 < ?b" "?b \<le> T" using Suc.prems by simp_all
    have fuel: "T \<le> ?b * 2^k" using Suc.prems(4)
      by (cases "2*a \<le> T") (simp_all add: min_absorb1 min_absorb2 algebra_simps)
    obtain last spent where rec: "double_until T trial (Suc k) ?b = (Some z,last,spent)"
      and info: "q \<le> last" "last \<le> T" "last \<le> max ?b (2*q)" "spent+2*?b \<le> 4 * max ?b (2*q)"
      using Suc.IH[OF n Suc.prems(3) fuel] by blast
    have step_eq: "double_until T trial (Suc (Suc k)) a = (Some z,last,2*a+spent)"
      by (subst double_until.simps(2)) (simp only: attempt if_not_P[OF False] option.case rec prod.case)
    have total: "(2*a+spent) + 2*a \<le> 4 * max a (2*q)"
    proof (cases "2*a \<le> T")
      case True then show ?thesis using info(4) False by (simp only: min_absorb1; arith)
    next
      case small: False
      have "spent = 2*T" using rec Suc.prems(3) small by (simp add: min_absorb2 attempt)
      then show ?thesis using small False by arith
    qed
    show ?thesis by (intro exI[of _ last] exI[of _ "2*a+spent"] conjI step_eq info(1,2) total) (use info(3) False in arith)
  qed
qed


locale seed_pair =
  O: seed_grid E c U seeds True D m M L G n e +
  I: seed_grid E c U seeds False D m M L G n e
  for E c U seeds D m M L G n e
begin

abbreviation "win \<equiv> selected O.choice O.end_mass I.choice I.end_mass"
abbreviation "charge \<equiv> needed O.choice O.end_mass I.choice I.end_mass"
abbreviation "attempt b \<equiv> batch_vote (if O.end_mass \<le> b then Some O.answer else None)
                                          (if I.end_mass \<le> b then Some I.answer else None)"
abbreviation "paired_run \<equiv> double_until (sum m U) attempt (Suc (bits (sum m U))) (sum m seeds)"

theorem paired_search:
  "\<exists>last spent. paired_run = (Some win,last,spent) \<and> charge \<le> last \<and> last \<le> sum m U \<and>
    last \<le> 2*charge \<and> spent \<le> 8*charge"
proof -
  let ?a = "sum m seeds" and ?T = "sum m U"
  have pos: "0 < ?a" using O.lo by (cases ?a) auto
  note m = needed_between[where x=O.choice and y=I.choice, OF O.mass_bounds(1) I.mass_bounds(1) O.mass_bounds(2) I.mass_bounds(2)]
  have fuel: "?T \<le> ?a * 2^bits ?T"
    by (rule order_trans[OF less_imp_le[OF less_two_power_bits]])
      (use mult_le_mono1[of 1 ?a "2^bits ?T"] pos in simp)
  obtain last spent where h: "paired_run = (Some win,last,spent)" "charge \<le> last" "last \<le> ?T"
    "last \<le> max ?a (2*charge)" "spent + 2*?a \<le> 4 * max ?a (2*charge)"
    using double_threshold[where trial=attempt, OF batch_vote_at pos order_trans[OF m] m(2) fuel] by blast
  show ?thesis by (intro exI[of _ last] exI[of _ spent] conjI h(1-3)) (use h(4,5) m(1) in arith)+
qed

end

lemma selected_first:
  fixes f g :: "nat \<Rightarrow> 'a"
  assumes a: "a = (case x of Heavy_Block k \<Rightarrow> None | Light_Cut k i \<Rightarrow> Some (f i,p))"
    and b: "b = (case y of Heavy_Block k \<Rightarrow> None | Light_Cut k i \<Rightarrow> Some (g i,q))"
  shows "case selected x p y q of None \<Rightarrow> first_light a b = None
       | Some out \<Rightarrow> (\<exists>z. first_light a b = Some z \<and> (if out then a else b) = Some (z,needed x p y q))"
  unfolding a b selected_def needed_def by (cases x; cases y; auto simp: min_def)

context seed_pair
begin

abbreviation "full \<equiv> seed_search E c D (sum m) M L G n seeds U"
abbreviation "side out \<equiv> seeded_balls.direction E c U seeds out D (sum m) M L G n"

lemma winner:
  "case win of None \<Rightarrow> full = None
    | Some out \<Rightarrow> (\<exists>z. full = Some z \<and> side out = Some (z,charge))"
proof -
  let ?f = "\<lambda>i. O.A.as_cut (O.radius i) (O.radius (Suc i))"
  let ?g = "\<lambda>i. I.A.as_cut (I.radius i) (I.radius (Suc i))"
  note h = selected_first[where f="?f" and g="?g", OF O.decision I.decision]
  show ?thesis unfolding seed_search_def using h by (cases win; simp only: option.case; auto split: if_splits)
qed

lemma end_mass_paid:
  assumes hit: "full = Some z"
  shows "charge \<le> 2 * sum m (U - after_wide_cut U (Some z))"
proof -
  obtain out where s: "side out = Some (z,charge)" using winner hit by (cases win) auto
  have L: "0 < L" using O.budget O.G by (cases "L=0") auto
  have "wide_receipt E c U seeds (sum m) M D G n L z charge"
    by (rule seeded_balls.direction_receipt[OF O.fin refl O.sub L O.G O.M O.lo O.room s])
  then show ?thesis unfolding wide_receipt_def Let_def by blast
qed

theorem paired_charge:
  "\<exists>last spent. paired_run = (Some win,last,spent) \<and> last \<le> sum m U \<and>
    spent \<le> 8 * sum m U \<and>
    (\<forall>z. full = Some z \<longrightarrow> spent \<le> 16 * sum m (U - after_wide_cut U (Some z)))"
proof -
  obtain last spent where r: "paired_run = (Some win,last,spent)" "last \<le> sum m U" "spent \<le> 8*charge"
    using paired_search by blast
  have bound: "charge \<le> sum m U"
    by (rule needed_between(2)[OF O.mass_bounds(1) I.mass_bounds(1) O.mass_bounds(2) I.mass_bounds(2)])
  have spent: "spent \<le> 16 * sum m (U - after_wide_cut U (Some z))" if "full = Some z" for z
    using end_mass_paid[OF that] r(3) by arith
  show ?thesis by (intro exI[of _ last] exI[of _ spent] conjI r(1,2) allI impI spent) (use r(3) bound in arith)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms seed_pair.winner seed_pair.paired_charge})
  then () else error "Unexpected oracle in the two-direction budget"
\<close>
end
