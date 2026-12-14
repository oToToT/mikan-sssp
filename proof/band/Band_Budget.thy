section \<open>Budgeted band searches\<close>
theory Band_Budget
  imports Band_Split
begin

lemma integer_light_pad:
  fixes T L core pad :: nat
  assumes fit: "T\<le>2^L" "1\<le>L"
    and gain: "pad-core \<le> fraction core (bits (T div core)-1) (24*L)"
  shows "24*pad\<le>25*core"
proof -
  let ?q="T div core"
  have exp: "bits ?q-1\<le>L"
  proof (cases "?q=0")
    case True then show ?thesis by simp
  next
    case False
    have "(2::nat)^(bits ?q-1)\<le>?q" by (rule two_power_bits_le) (use False in simp)
    also have "\<dots>\<le>T" by simp
    also have "\<dots>\<le>2^L" by (rule fit)
    finally show ?thesis by simp
  qed
  have num: "core*(bits ?q-1)\<le>core*L" by (rule mult_left_mono[OF exp]) simp
  have "(pad-core)*(24*L)\<le>(core*(bits ?q-1) div (24*L))*(24*L)"
    by (rule mult_right_mono[OF gain[unfolded fraction_eq]]) simp
  also have "\<dots>\<le>core*(bits ?q-1)" by (rule div_times_less_eq_dividend)
  also have "\<dots>\<le>core*L" by (rule num)
  finally have "(24*(pad-core))*L\<le>core*L" by (simp add: mult_ac)
  then have "24*(pad-core)\<le>core" using fit(2) by simp
  then show ?thesis by arith
qed

text \<open>
  Each trial doubles the budget for its two directed searches until it can decide.
  When a search stops inside a distance layer, every
  smaller radius is complete. The block test has decided once the block end of its choice lies
  below the stopping layer. Its choice and its sets then agree with the complete search. A
  retry is needed only while the budget is below the mass of the ball at the block end, which
  is at most \<open>1 + G\<close> times the pad. So a light trial costs \<open>O(G)\<close> times its pad, a heavy
  one \<open>O(T)\<close>, and the cuts of one side have disjoint cores.
\<close>

subsection \<open>The block choice reads a prefix\<close>

lemma find_upt_local:
  assumes f: "List.find p [a..<b] = Some k" and same: "\<And>j. a \<le> j \<Longrightarrow> j \<le> k \<Longrightarrow> q j = p j"
  shows "List.find q [a..<b] = Some k"
proof -
  obtain i where i: "i < b - a" "p ([a..<b] ! i)" "k = [a..<b] ! i" "\<forall>j<i. \<not> p ([a..<b] ! j)"
    using f unfolding find_Some_iff by auto
  have nth: "[a..<b] ! j = a + j" if "j \<le> i" for j by (rule nth_upt) (use that i(1) in arith)
  have ki: "k = a + i" using i(3) nth[of i] by simp
  have yes: "q ([a..<b] ! i)" using same[of "a+i"] i(2) nth[of i] ki by simp
  have no: "\<not> q ([a..<b] ! j)" if "j < i" for j
  proof -
    have e: "[a..<b] ! j = a + j" by (rule nth) (use that in simp)
    have "q (a+j) = p (a+j)" by (rule same) (use that ki in simp_all)
    then show ?thesis using i(4)[rule_format, OF that] e by simp
  qed
  show ?thesis unfolding find_Some_iff using i(1,3) yes no by auto
qed

definition block_of :: "band_choice \<Rightarrow> nat" where
  "block_of z = (case z of Heavy_Block k \<Rightarrow> k | Light_Cut k i \<Rightarrow> k)"

lemma choose_band_parts:
  assumes ch: "choose_band L T G s n = Some z"
  obtains k where "List.find (\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k) [0..<n] = Some k"
    "block_of z = k" "k < n"
    "(T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> z = Heavy_Block k"
    "\<not> (T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> (\<exists>i. List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i \<and>
       z = Light_Cut k i)"
proof -
  let ?p = "\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k"
  obtain k where fk: "List.find ?p [0..<n] = Some k"
    and rest: "(if (T+7) div 8 \<le> s (4*G*Suc k) then Some (Heavy_Block k)
      else map_option (Light_Cut k) (List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G])) = Some z"
    using ch unfolding choose_band_def by (cases "List.find ?p [0..<n]") auto
  have kn: "k < n" using fk by (auto simp: find_Some_iff)
  have bk: "block_of z = k" using rest by (auto simp: block_of_def split: if_splits)
  show ?thesis by (rule that[OF fk bk kn]) (use rest in \<open>auto split: if_splits\<close>)
qed

lemma choose_band_local:
  assumes ch: "choose_band L T G s n = Some z"
    and same: "\<And>j. j \<le> 4*G*Suc (block_of z) \<Longrightarrow> s' j = s j"
  shows "choose_band L T G s' n = Some z"
proof -
  let ?p = "\<lambda>s k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k"
  obtain k where fk: "List.find (?p s) [0..<n] = Some k" and bk: "block_of z = k" and "k < n"
    and hv: "(T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> z = Heavy_Block k"
    and lt: "\<not> (T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> (\<exists>i. List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i \<and>
       z = Light_Cut k i)"
    by (rule choose_band_parts[OF ch])
  have eq: "s' j = s j" if "j \<le> 4*G*Suc k" for j using same that bk by simp
  have blk: "?p s' j = ?p s j" if "0 \<le> j" "j \<le> k" for j
  proof -
    have "4*G*Suc j \<le> 4*G*Suc k" "4*G*j \<le> 4*G*Suc k"
      using that(2) mult_le_mono2[of "Suc j" "Suc k" "4*G"] mult_le_mono2[of j "Suc k" "4*G"] by simp_all
    then show ?thesis using eq by (simp add: dy_block_def)
  qed
  have fk': "List.find (?p s') [0..<n] = Some k" by (rule find_upt_local[OF fk blk])
  have top: "s' (4*G*Suc k) = s (4*G*Suc k)" by (rule eq) simp
  show ?thesis
  proof (cases "(T+7) div 8 \<le> s (4*G*Suc k)")
    case True then show ?thesis using fk' top hv unfolding choose_band_def by simp
  next
    case False
    obtain i where fi: "List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i" and z: "z = Light_Cut k i"
      using lt False by blast
    have i: "i < 4*G*k+3*G" using fi by (auto simp: find_Some_iff)
    have tst: "band_cut_test L T G s' j = band_cut_test L T G s j" if "4*G*k+G \<le> j" "j \<le> i" for j
    proof -
      have "j + G \<le> 4*G*Suc k" "Suc j \<le> 4*G*Suc k" "j - G \<le> 4*G*Suc k" "j \<le> 4*G*Suc k" using that i by auto
      then show ?thesis using eq by (simp add: band_cut_test_def dy_shell_def)
    qed
    have fi': "List.find (band_cut_test L T G s') [4*G*k+G..<4*G*k+3*G] = Some i" by (rule find_upt_local[OF fi tst])
    show ?thesis using fk' fi' False top z unfolding choose_band_def by simp
  qed
qed

lemma deficit_le:
  assumes T: "T \<le> 2^L" shows "deficit T x \<le> L"
proof (cases "T div x = 0")
  case True then show ?thesis by (simp add: deficit_def)
next
  case False
  have "(2::nat)^(bits (T div x)-1) \<le> T div x" by (rule two_power_bits_le) (use False in simp)
  also have "\<dots> \<le> T" by simp
  also have "\<dots> \<le> 2^L" by (rule T)
  finally show ?thesis by (simp add: deficit_def)
qed

subsection \<open>Doubling budgets over two directions\<close>

datatype 'v band_side = Side_More | Side_Heavy | Side_Light "'v set" "'v set" "'v set"

fun band_early :: "'v band_side \<Rightarrow> 'v band_side \<Rightarrow> 'v band_trial option" where
  "band_early (Side_Light A B N) z = Some (Band_Cut True A B N)"
| "band_early Side_Heavy Side_Heavy = Some Band_Heavy"
| "band_early Side_Heavy (Side_Light A B N) = Some (Band_Cut False A B N)"
| "band_early Side_More (Side_Light A B N) = Some (Band_Cut False A B N)"
| "band_early _ _ = None"

text \<open>The final budget pays for both directions and all earlier attempts.\<close>

locale band_doubling =
  fixes T :: nat and g :: "bool\<Rightarrow>nat\<Rightarrow>'v band_side" and vol :: "'v set\<Rightarrow>'v set\<Rightarrow>nat"
  assumes positive: "0<T" and at_cap: "\<And>out. g out T\<noteq>Side_More"
    and stable: "\<And>out b z. g out b=z \<Longrightarrow> z\<noteq>Side_More \<Longrightarrow> g out T=z"
    and insufficient: "\<And>out b A B N. g out b=Side_More \<Longrightarrow> g out T=Side_Light A B N \<Longrightarrow> b<vol A B"
    and pad: "\<And>out A B N. g out T=Side_Light A B N \<Longrightarrow> 1\<le>vol A B"
begin

abbreviation "result b \<equiv> band_early (g True b) (g False b)"

definition run where "run = double_until T result"

lemma run_eqs[simp]:
  "run 0 b=(None,b,0)"
  "run (Suc k) b=(case result b of Some r \<Rightarrow> (Some r,b,2*b)
    | None \<Rightarrow> (case run k (min (2*b) T) of (a,last_budget,spent) \<Rightarrow> (a,last_budget,2*b+spent)))"
  by (simp_all only: run_def double_until.simps)

lemma capped: "result T\<noteq>None" using at_cap[of True] at_cap[of False] by (cases "g True T"; cases "g False T") auto

lemma valid_answer:
  "result b=Some Band_Heavy \<Longrightarrow> g True T=Side_Heavy \<and> g False T=Side_Heavy"
  "result b=Some(Band_Cut out A B N) \<Longrightarrow> g out T=Side_Light A B N"
  using stable[where b=b] by (cases "g True b"; cases "g False b"; auto)+

lemma earlier_budget:
  assumes miss: "result b=None" and win: "g out T=Side_Light A B N"
  shows "b<vol A B"
proof -
  have "g out b=Side_More" using stable[where b=b] miss win by (cases out; cases "g True b"; cases "g False b"; auto)
  then show ?thesis by (rule insufficient[OF _ win])
qed

lemma run_post:
  assumes b: "1\<le>b" "b\<le>T" "T\<le>b*2^k"
  shows "\<exists>r last_budget spent. run (Suc k) b=(Some r,last_budget,spent) \<and> result last_budget=Some r \<and> last_budget\<le>T \<and>
    spent+2*b\<le>6*last_budget \<and> (\<forall>out A B N. r=Band_Cut out A B N \<longrightarrow> last_budget\<le>max b (2*vol A B))"
  using b
proof (induction k arbitrary: b)
  case 0
  have eq: "b=T" using "0.prems" by simp
  obtain r where r: "result b=Some r" using capped eq by (cases "result b") auto
  show ?case by (intro exI[of _ r] exI[of _ b] exI[of _ "2*b"]) (use r eq in auto)
next
  case (Suc k)
  show ?case
  proof (cases "result b")
    case (Some r) then show ?thesis by (intro exI[of _ r] exI[of _ b] exI[of _ "2*b"]) (use Suc.prems in auto)
  next
    case None
    have lt: "b<T" using None capped Suc.prems(2) by (cases "b=T") auto
    let ?b="min (2*b) T"
    have budget: "T\<le>?b*2^k" using Suc.prems(3) by (cases "T\<le>2*b") (simp_all add: min_absorb1 min_absorb2 algebra_simps)
    obtain r last_budget spent where rec: "run (Suc k) ?b=(Some r,last_budget,spent)" and hit: "result last_budget=Some r" "last_budget\<le>T"
      and bound: "spent+2*?b\<le>6*last_budget"
      and max: "\<forall>out A B N. r=Band_Cut out A B N \<longrightarrow> last_budget\<le>max ?b (2*vol A B)"
      using Suc.IH[OF _ _ budget] Suc.prems(1) positive by auto
    have shrink: "last_budget\<le>2*vol A B" if r: "r=Band_Cut out A B N" for out A B N
    proof -
      have w: "g out T=Side_Light A B N" using valid_answer(2)[of last_budget out A B N] hit(1) r by simp
      have p: "b<vol A B" by (rule earlier_budget[OF None w])
      show ?thesis using max[rule_format, OF r] p by simp
    qed
    have total: "(2*b+spent)+2*b\<le>6*last_budget"
    proof (cases "2*b\<le>T")
      case True then show ?thesis using bound by (simp add: min_absorb1 algebra_simps)
    next
      case False
      have at: "?b=T" using False by simp
      obtain u where rt: "result T=Some u" using capped by (cases "result T") auto
      have last_budget: "last_budget=T" "spent=2*T" using rec by (simp_all add: at rt)
      show ?thesis using lt last_budget by arith
    qed
    show ?thesis by (intro exI[of _ r] exI[of _ last_budget] exI[of _ "2*b+spent"])
      (use rec None hit total shrink in auto)
  qed
qed

end

subsection \<open>Reading one direction\<close>

definition block_end :: "nat \<Rightarrow> band_choice \<Rightarrow> nat" where "block_end G z = 4*G*Suc (block_of z)"

text \<open>The answer of one direction from a trace prefix that stops at \<open>inc\<close>. It is \<open>Side_More\<close>
  until the block end of the choice lies below the stopping layer.\<close>

definition read_band :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    helem list \<Rightarrow> int option \<Rightarrow> nat band_side" where
  "read_band mass L G n rad w T ps inc = (case choose_band L T G (\<lambda>i. prefix_weight mass ps (rad i)) n of
      None \<Rightarrow> Side_More
    | Some z \<Rightarrow> if inc_le inc (int (rad (block_end G z))) then Side_More else
        (case z of Heavy_Block k \<Rightarrow> Side_Heavy
         | Light_Cut k i \<Rightarrow> Side_Light (prefix_ball ps (rad i)) (prefix_ball ps (rad (Suc i)))
             (prefix_band ps (rad i) w)))"

lemma inc_le_mono: "inc_le inc r \<Longrightarrow> r \<le> r' \<Longrightarrow> inc_le inc r'"
  unfolding inc_le_def by auto

locale band_csr = csr_regions V mass L N st to eid cst E c D d arrange
  for V mass L N st to eid cst E c D d arrange +
  fixes b :: nat
  assumes b_pos: "1 \<le> b" and L_band: "L = (2^b)^8"
    and D_lower: "d div 64 \<le> D" and D_upper: "16*D \<le> d"
begin

sublocale B: band_divider V mass L E c D d points b
  by (rule band_divider.intro[OF divider.trace_divider_axioms],
      rule band_divider_axioms.intro[OF b_pos L_band D_lower D_upper])

abbreviation "qrec out U s bud \<equiv> fst(snd(snd(snd(queue_view.settled N (st out) (to out) (eid out) cst U mass s D arrange bud))))"
abbreviation "qcut out U s bud \<equiv> snd(snd(snd(snd(snd(queue_view.settled N (st out) (to out) (eid out) cst U mass s D arrange bud)))))"
abbreviation "read_at T ps inc \<equiv> read_band mass L B.bG B.bN B.lrad B.lw T ps inc"

definition side_at :: "nat set \<Rightarrow> bool \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat band_side" where
  "side_at P out U s bud = read_at (G.vol P) (qrec out U s bud) (qcut out U s bud)"

lemma trace_agree:
  assumes UV: "U\<subseteq>V" and s: "s\<in>U" and r: "r\<le>2*D" and ok: "\<not> inc_le (qcut out U s bud) (int r)"
  shows "prefix_ball (qrec out U s bud) r = prefix_ball (points out U s) r"
    "prefix_weight mass (qrec out U s bud) r = prefix_weight mass (points out U s) r"
proof -
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF UV s])
  interpret F: settled_balls E c U s out D mass "points out U s" by (rule Q.points_correct(1))
  have p: "set (map snd (upto (int r) (qrec out U s bud))) = F.ball r"
    by (rule Q.completed_prefix[OF Q.budget_post(2) r ok])
  have dis: "distinct (map snd (qrec out U s bud))" using Q.budget_post(2)[of bud] unfolding Q.Q.ball_post_def by blast
  show "prefix_ball (qrec out U s bud) r = prefix_ball (points out U s) r"
    unfolding prefix_ball_def using p F.prefix[OF r] by simp
  show "prefix_weight mass (qrec out U s bud) r = prefix_weight mass (points out U s) r"
    unfolding prefix_weight_def
    using complete_prefix_count(2)[OF dis p, of mass] complete_prefix_count(2)[OF F.distinct F.prefix[OF r], of mass]
    by simp
qed

text \<open>The complete search always decides, and its choice ends within the \<open>S\<close> shells.\<close>

definition band_run :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial option \<times> nat \<times> nat" where
  "band_run P U W s = double_until (G.vol P) (\<lambda>bud. band_early (side_at P True U s bud) (side_at P False W s bud))
     (Suc (bits (G.vol P))) 1"

definition budget_trial :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial" where
  "budget_trial P U W s = (case fst (band_run P U W s) of Some r \<Rightarrow> r | None \<Rightarrow> Band_Heavy)"

abbreviation "band_spent P U W s \<equiv> snd (snd (band_run P U W s))"

subsection \<open>The searches of one constructor\<close>

text \<open>Both grids try the same ordered centres and remove the core of
  each successful cut on just one side. Charge each removed core once.
  A heavy ending needs at most six parent volumes for the last search
  and two more for the full records.\<close>

fun trial_allowance where
  "trial_allowance P trial spent cs U W =
    (if 4*G.vol U \<le> 3*G.vol P \<or> 4*G.vol W \<le> 3*G.vol P then 0
     else case cs of [] \<Rightarrow> 0 | s#ss \<Rightarrow>
       if s \<notin> U \<inter> W then trial_allowance P trial spent ss U W
       else spent U W s + (case trial U W s of Band_Heavy \<Rightarrow> 2*G.vol P
         | Band_Cut out A B Z \<Rightarrow> (if out then trial_allowance P trial spent ss (U-A) W
                                    else trial_allowance P trial spent ss U (W-A))))"

declare trial_allowance.simps[simp del]

definition band_allowance where
  "band_allowance P = trial_allowance P (budget_trial P) (\<lambda>U W s. band_spent P U W s)"

end

end
