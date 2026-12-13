section \<open>The heavy node, step by step\<close>
theory Heavy_RAM
  imports Trial_RAM
begin

text \<open>When a center has large balls on both sides, the node is cut around it by the two full
  searches of the piece. \<open>heavy_pick\<close> picks the shell of each search: first a block of
  shells whose mass is at most \<open>T / H\<close>, then a thin shell inside it. Both are scans for the
  first index where the mass between two radii stays below a threshold. A cursor walks the
  records once per scan; a failed test means the mass grew, so the cursor passed a record.
  Each scan takes \<open>O(q + 1)\<close> steps on \<open>q\<close> records, however many indices it scans.\<close>

subsection \<open>Nodes with sorted vertex lists\<close>

text \<open>A node of \<open>Band_Execution\<close> with every set given as a strictly increasing list, which
  is how the solver orders a set.\<close>

datatype rnode = RNode "nat list" "(nat list \<times> nat) list" nat nat "(nat option \<times> nat list) list" nat nat

instantiation rnode :: mag begin
fun mag_rnode :: "rnode \<Rightarrow> nat" where
  "mag_rnode (RNode P ks t bi outs w bo) = max (max (mag P) (mag ks)) (max (max t bi) (max (mag outs) (max w bo)))"
instance ..
end

definition nabs :: "rnode \<Rightarrow> band_node" where
  "nabs x = (case x of RNode P ks t bi outs w bo \<Rightarrow>
     Band_Node (set P) (map (\<lambda>(l, e). (set l, e)) ks) t bi (map (\<lambda>(q, l). (q, set l)) outs) w bo)"

definition nsorted :: "rnode \<Rightarrow> bool" where
  "nsorted x = (case x of RNode P ks t bi outs w bo \<Rightarrow> sorted_wrt (<) P \<and>
     (\<forall>z \<in> set ks. sorted_wrt (<) (fst z)) \<and> (\<forall>z \<in> set outs. sorted_wrt (<) (snd z)))"

subsection \<open>Scanning for a small step of mass\<close>

lemma cnt_grows:
  assumes "rr \<le> rr'" "prefix_weight mass ps rr < prefix_weight mass ps rr'"
  shows "cnt ps rr < cnt ps rr'"
  using cnt_mono[OF assms(1), of ps] weight_grows_count[of ps rr rr' mass] assms(2)
  by (cases "cnt ps rr = cnt ps rr'") simp_all

definition gbody :: "nat list \<Rightarrow> helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow>
    nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "gbody mass ps \<rho> \<theta> x = (case x of (i, p, s, res) \<Rightarrow> do {
     rr \<leftarrow> step 8 (\<rho> (Suc i));
     cu \<leftarrow> adv mass ps rr (p, s);
     hit \<leftarrow> step 4 (snd cu - s \<le> \<theta>);
     if hit then step 1 (i, fst cu, snd cu, Some i) else step 1 (Suc i, fst cu, snd cu, None) })"

definition gpass :: "nat list \<Rightarrow> helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "gpass mass ps \<rho> \<theta> e = twhile 3 (\<lambda>(i, p, s, res). res = None \<and> i < e) (gbody mass ps \<rho> \<theta>)"

definition GI :: "nat list \<Rightarrow> helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> bool" where
  "GI mass ps \<rho> \<theta> a e x = (case x of (i, p, s, res) \<Rightarrow> p \<le> length ps \<and> a \<le> i \<and>
     (\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> prefix_weight mass ps (\<rho> (Suc j)) - prefix_weight mass ps (\<rho> j) \<le> \<theta>) \<and>
     (res = None \<longrightarrow> i \<le> e \<and> p = cnt ps (\<rho> i) \<and> s = prefix_weight mass ps (\<rho> i)) \<and>
     (\<forall>j. res = Some j \<longrightarrow> j = i \<and> i < e \<and> prefix_weight mass ps (\<rho> (Suc i)) - prefix_weight mass ps (\<rho> i) \<le> \<theta>))"

lemma gpass_spec:
  fixes mass :: "nat list" and ps :: "helem list"
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and ae: "a \<le> e"
    and p0: "p0 = cnt ps (\<rho> a)" and s0: "s0 = prefix_weight mass ps (\<rho> a)"
  shows "snd (snd (snd (tval (gpass mass ps \<rho> \<theta> e (a, p0, s0, None))))) =
      List.find (\<lambda>i. prefix_weight mass ps (\<rho> (Suc i)) - prefix_weight mass ps (\<rho> i) \<le> \<theta>) [a..<e]"
    "ttime (gpass mass ps \<rho> \<theta> e (a, p0, s0, None)) \<le> 40 * length ps + 43"
proof -
  let ?x0 = "(a, p0, s0, None :: nat option)"
  let ?q = "length ps"
  let ?wt = "\<lambda>i. prefix_weight mass ps (\<rho> i)" and ?ct = "\<lambda>i. cnt ps (\<rho> i)"
  let ?t = "\<lambda>i. ?wt (Suc i) - ?wt i \<le> \<theta>"
  define \<Phi> where "\<Phi> = (\<lambda>x::nat \<times> nat \<times> nat \<times> nat option. case x of (i, p, s, res) \<Rightarrow>
    40 * int ?q - 40 * int p + (if res = None then 40 else 0))"
  define \<mu> where "\<mu> = (\<lambda>x::nat \<times> nat \<times> nat \<times> nat option. case x of (i, p, s, res) \<Rightarrow> (e - i) + (if res = None then 1 else 0))"
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  let ?I = "GI mass ps \<rho> \<theta> a e"
  have body: "?I (tval (gbody mass ps \<rho> \<theta> x)) \<and> \<mu> (tval (gbody mass ps \<rho> \<theta> x)) < \<mu> x \<and>
      int (ttime (gbody mass ps \<rho> \<theta> x)) + int 3 + \<Phi> (tval (gbody mass ps \<rho> \<theta> x)) \<le> \<Phi> x" if I: "?I x" and live: "?b x" for x
  proof -
    obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
    have rn: "res = None" "i < e" using live by (simp_all add: x)
    have pk: "p = ?ct i" "s = ?wt i" "a \<le> i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j"
      using I rn by (simp_all add: x GI_def)
    have pc: "p \<le> cnt ps (\<rho> (Suc i))" using pk(1) cnt_mono[OF mono[of i]] by simp
    have sc: "s = vol_pts mass (take p ps)" using pk(1,2) prefix_weight_cnt by simp
    note A = adv_spec[OF pc sc]
    have cu: "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (?ct (Suc i), ?wt (Suc i))" using A(1) by simp
    have tm: "ttime (gbody mass ps \<rho> \<theta> x) = 13 + ttime (adv mass ps (\<rho> (Suc i)) (p, s))"
      by (simp add: gbody_def x cu)
    have tmb: "ttime (adv mass ps (\<rho> (Suc i)) (p, s)) \<le> 6 * (?ct (Suc i) - p) + 3" using A(2) by simp
    have ql: "?ct (Suc i) \<le> ?q" by (rule cnt_le)
    have t1: "int (ttime (gbody mass ps \<rho> \<theta> x)) = 13 + int (ttime (adv mass ps (\<rho> (Suc i)) (p, s)))" using tm by simp
    have t2: "int (ttime (adv mass ps (\<rho> (Suc i)) (p, s))) \<le> 6 * int (?ct (Suc i)) - 6 * int p + 3"
      using tmb pc by (simp add: of_nat_diff)
    have P0: "\<Phi> x = 40 * int ?q - 40 * int p + 40" by (simp add: x \<Phi>_def rn(1))
    have M0: "\<mu> x = e - i + 1" by (simp add: x \<mu>_def rn(1))
    have i3: "int (3::nat) = 3" by simp
    show ?thesis
    proof (cases "?t i")
      case True
      have v: "tval (gbody mass ps \<rho> \<theta> x) = (i, ?ct (Suc i), ?wt (Suc i), Some i)"
      proof -
        have h: "?wt (Suc i) - s \<le> \<theta>" using True pk(2) by simp
        show ?thesis by (simp add: gbody_def x cu h)
      qed
      have "?I (tval (gbody mass ps \<rho> \<theta> x))" unfolding v GI_def using pk(3,4) rn(2) True ql by simp
      moreover have "\<Phi> (tval (gbody mass ps \<rho> \<theta> x)) = 40 * int ?q - 40 * int (?ct (Suc i))" by (simp add: v \<Phi>_def)
      then have "int (ttime (gbody mass ps \<rho> \<theta> x)) + int 3 + \<Phi> (tval (gbody mass ps \<rho> \<theta> x)) \<le> \<Phi> x"
        using t1 t2 P0 pc i3 by linarith
      moreover have "\<mu> (tval (gbody mass ps \<rho> \<theta> x)) = e - i" by (simp add: v \<mu>_def)
      ultimately show ?thesis using M0 by simp
    next
      case False
      have v: "tval (gbody mass ps \<rho> \<theta> x) = (Suc i, ?ct (Suc i), ?wt (Suc i), None)"
      proof -
        have h: "\<not> ?wt (Suc i) - s \<le> \<theta>" using False pk(2) by simp
        show ?thesis by (simp add: gbody_def x cu h)
      qed
      have grow: "?wt i < ?wt (Suc i)" using False by simp
      have adv1: "p < ?ct (Suc i)" using cnt_grows[OF mono[of i] grow] pk(1) by simp
      have "?I (tval (gbody mass ps \<rho> \<theta> x))" unfolding v GI_def using pk(3,4) rn(2) False ql
        by (simp add: less_Suc_eq)
      moreover have "\<Phi> (tval (gbody mass ps \<rho> \<theta> x)) = 40 * int ?q - 40 * int (?ct (Suc i)) + 40" by (simp add: v \<Phi>_def)
      then have "int (ttime (gbody mass ps \<rho> \<theta> x)) + int 3 + \<Phi> (tval (gbody mass ps \<rho> \<theta> x)) \<le> \<Phi> x"
        using t1 t2 P0 adv1 i3 by linarith
      moreover have "\<mu> (tval (gbody mass ps \<rho> \<theta> x)) = e - Suc i + 1" by (simp add: v \<mu>_def)
      ultimately show ?thesis using M0 rn(2) by simp
    qed
  qed
  have I0: "?I ?x0" using ae by (simp add: GI_def cnt_le p0 s0)
  note W = twhile_rule[where P = ?I and b = ?b and f = "gbody mass ps \<rho> \<theta>" and \<mu> = \<mu> and c = 3 and \<Phi> = \<Phi>, OF I0 body]
  obtain i p s res where ex: "tval (gpass mass ps \<rho> \<theta> e ?x0) = (i, p, s, res)" by (metis prod.exhaust)
  have Ie: "?I (i, p, s, res)" and stop: "\<not> (res = None \<and> i < e)" using W(1,2) ex by (simp_all add: gpass_def)
  show "snd (snd (snd (tval (gpass mass ps \<rho> \<theta> e (a, p0, s0, None))))) = List.find ?t [a..<e]"
  proof (cases res)
    case None
    then have "i = e" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j" using Ie stop by (simp_all add: GI_def)
    then show ?thesis using ex None by (simp add: find_upt_none)
  next
    case (Some j)
    have "j = i" "a \<le> i" "i < e" "?t i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j"
      using Ie Some by (simp_all add: GI_def)
    then show ?thesis using ex Some by (simp add: find_upt_first)
  qed
  have "int (ttime (gpass mass ps \<rho> \<theta> e ?x0)) + \<Phi> (tval (gpass mass ps \<rho> \<theta> e ?x0)) \<le> \<Phi> ?x0 + 3"
    using W(3) by (simp add: gpass_def)
  moreover have "0 \<le> \<Phi> (tval (gpass mass ps \<rho> \<theta> e ?x0))" using Ie ex by (simp add: \<Phi>_def GI_def)
  moreover have "\<Phi> ?x0 \<le> 40 * int ?q + 40" by (simp add: \<Phi>_def)
  ultimately show "ttime (gpass mass ps \<rho> \<theta> e (a, p0, s0, None)) \<le> 40 * length ps + 43" by linarith
qed

subsection \<open>Positions of records\<close>

text \<open>A zeroed array of length \<open>N\<close> records the position of each vertex of a search, plus one.
  A vertex lies in the first \<open>n\<close> records iff its entry is in \<open>1..n\<close>. Writing and clearing
  the positions take a few steps per record.\<close>

definition posw :: "helem list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "posw ps n pa = fold (\<lambda>i a. a[snd (ps ! i) := Suc i]) [0..<n] pa"

definition posc :: "helem list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "posc ps n pa = fold (\<lambda>i a. a[snd (ps ! i) := 0]) [0..<n] pa"

definition inpos :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "inpos pa n v \<longleftrightarrow> 0 < pa ! v \<and> pa ! v \<le> n"

lemma posw_facts:
  assumes dis: "distinct (map snd ps)" and inN: "\<forall>x \<in> set (map snd ps). x < length pa" and n: "n \<le> length ps"
  shows "length (posw ps n pa) = length pa \<and> (\<forall>i<n. posw ps n pa ! snd (ps ! i) = Suc i) \<and>
    (\<forall>v. v \<notin> set (map snd (take n ps)) \<longrightarrow> posw ps n pa ! v = pa ! v)"
  using n
proof (induction n)
  case 0 then show ?case by (simp add: posw_def)
next
  case (Suc n)
  have n: "n < length ps" using Suc.prems by simp
  note IH = Suc.IH[OF Suc_leD[OF Suc.prems]]
  let ?x = "snd (ps ! n)"
  have e: "posw ps (Suc n) pa = (posw ps n pa)[?x := Suc n]" by (simp add: posw_def)
  have xm: "?x \<in> set (map snd ps)" using nth_mem[OF n] by auto
  have xl: "?x < length (posw ps n pa)" using bspec[OF inN xm] IH by simp
  have ne: "snd (ps ! i) \<noteq> ?x" if "i < n" for i
  proof
    assume "snd (ps ! i) = ?x"
    then have "map snd ps ! i = map snd ps ! n" using that n by simp
    moreover have "i < length (map snd ps)" "n < length (map snd ps)" using that n by simp_all
    ultimately have "i = n" using nth_eq_iff_index_eq[OF dis] by blast
    then show False using that by simp
  qed
  have tk: "set (map snd (take (Suc n) ps)) = Set.insert ?x (set (map snd (take n ps)))"
    using n by (simp add: take_Suc_conv_app_nth)
  have p1: "length ((posw ps n pa)[?x := Suc n]) = length pa" using IH by simp
  have p2: "(posw ps n pa)[?x := Suc n] ! snd (ps ! i) = Suc i" if i: "i < Suc n" for i
  proof (cases "i = n")
    case True then show ?thesis using xl by simp
  next
    case False
    then have "i < n" using i by simp
    then show ?thesis using ne[of i] IH by simp
  qed
  have p3: "(posw ps n pa)[?x := Suc n] ! v = pa ! v" if v: "v \<notin> set (map snd (take (Suc n) ps))" for v
  proof -
    have "v \<noteq> ?x" "v \<notin> set (map snd (take n ps))" using v tk by auto
    then show ?thesis using IH by simp
  qed
  show ?case unfolding e using p1 p2 p3 by blast
qed

lemma posw_full:
  assumes dis: "distinct (map snd ps)" and inN: "\<forall>x \<in> set (map snd ps). x < length pa" and z: "\<forall>v < length pa. pa ! v = 0"
  shows "length (posw ps (length ps) pa) = length pa"
    "\<And>v m. v < length pa \<Longrightarrow> inpos (posw ps (length ps) pa) m v \<longleftrightarrow> v \<in> set (map snd (take m ps))"
proof -
  note F = posw_facts[OF dis inN order_refl]
  show "length (posw ps (length ps) pa) = length pa" using F by blast
  fix v m assume v: "v < length pa"
  show "inpos (posw ps (length ps) pa) m v \<longleftrightarrow> v \<in> set (map snd (take m ps))"
  proof (cases "v \<in> set (map snd ps)")
    case True
    then obtain i where i: "i < length ps" "v = snd (ps ! i)" by (auto simp: in_set_conv_nth)
    have at: "posw ps (length ps) pa ! v = Suc i" using F i by blast
    have "v \<in> set (map snd (take m ps)) \<longleftrightarrow> i < m"
    proof
      assume "v \<in> set (map snd (take m ps))"
      then obtain i' where i': "i' < length (take m ps)" "v = snd (take m ps ! i')" by (auto simp: in_set_conv_nth)
      have "map snd ps ! i' = map snd ps ! i" using i i' by simp
      moreover have "i' < length (map snd ps)" "i < length (map snd ps)" using i i' by simp_all
      ultimately have "i' = i" using nth_eq_iff_index_eq[OF dis] by blast
      then show "i < m" using i' by simp
    next
      assume im: "i < m"
      have "take m ps ! i = ps ! i" "i < length (take m ps)" using im i by simp_all
      then have "ps ! i \<in> set (take m ps)" by (metis nth_mem)
      then show "v \<in> set (map snd (take m ps))" using i by simp
    qed
    then show ?thesis using at by (simp add: inpos_def Suc_le_eq)
  next
    case False
    have "posw ps (length ps) pa ! v = 0" using F z v False by simp
    moreover have "v \<notin> set (map snd (take m ps))" using False in_set_takeD by (metis take_map)
    ultimately show ?thesis by (simp add: inpos_def)
  qed
qed

lemma posc_facts:
  assumes "\<forall>x \<in> set (map snd ps). x < length pa" "n \<le> length ps"
  shows "length (posc ps n pa) = length pa \<and> (\<forall>v. posc ps n pa ! v = (if v \<in> set (map snd (take n ps)) then 0 else pa ! v))"
  using assms(2)
proof (induction n)
  case 0 then show ?case by (simp add: posc_def)
next
  case (Suc n)
  have n: "n < length ps" using Suc.prems by simp
  note IH = Suc.IH[OF Suc_leD[OF Suc.prems]]
  let ?x = "snd (ps ! n)"
  have e: "posc ps (Suc n) pa = (posc ps n pa)[?x := 0]" by (simp add: posc_def)
  have xm: "?x \<in> set (map snd ps)" using nth_mem[OF n] by auto
  have xl: "?x < length (posc ps n pa)" using bspec[OF assms(1) xm] IH by simp
  have tk: "set (map snd (take (Suc n) ps)) = Set.insert ?x (set (map snd (take n ps)))"
    using n by (simp add: take_Suc_conv_app_nth)
  have p1: "length ((posc ps n pa)[?x := 0]) = length pa" using IH by simp
  have p2: "(posc ps n pa)[?x := 0] ! v = (if v \<in> set (map snd (take (Suc n) ps)) then 0 else pa ! v)" for v
  proof (cases "v = ?x")
    case True then show ?thesis using xl tk by simp
  next
    case False then show ?thesis using IH tk by simp
  qed
  show ?case unfolding e using p1 p2 by blast
qed

lemma posc_clears:
  assumes dis: "distinct (map snd ps)" and inN: "\<forall>x \<in> set (map snd ps). x < length pa" and z: "\<forall>v < length pa. pa ! v = 0"
  shows "length (posc ps (length ps) (posw ps (length ps) pa)) = length pa"
    "\<forall>v < length pa. posc ps (length ps) (posw ps (length ps) pa) ! v = 0"
proof -
  note F = posw_facts[OF dis inN order_refl]
  have inN': "\<forall>x \<in> set (map snd ps). x < length (posw ps (length ps) pa)" using inN F by simp
  note C = posc_facts[OF inN' order_refl]
  show "length (posc ps (length ps) (posw ps (length ps) pa)) = length pa" using C F by simp
  show "\<forall>v < length pa. posc ps (length ps) (posw ps (length ps) pa) ! v = 0"
    using C F z by simp
qed

text \<open>Both passes walk the records with a counter, four steps per record. The intermediate
  arrays hold the old entries and numbers up to the count, so each pass first observes those
  with a free step.\<close>

function twrite :: "helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "twrite ps f i n a = (if i < n then do { b \<leftarrow> step 4 (a[snd (ps ! i) := f i]); twrite ps f (Suc i) n b }
     else step 1 a)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(ps, f, i, n, a). n - i)") auto

declare twrite.simps [simp del]

lemma twrite_fold: "twrite ps f i n a = tfoldl 4 (\<lambda>j a. a[snd (ps ! j) := f j]) [i..<n] a"
proof (induction "n - i" arbitrary: i a)
  case 0 then show ?case by (simp add: twrite.simps)
next
  case (Suc k)
  then have i: "i < n" and k: "k = n - Suc i" by simp_all
  have IH: "twrite ps f (Suc i) n = tfoldl 4 (\<lambda>j a. a[snd (ps ! j) := f j]) [Suc i..<n]"
    by (intro ext) (rule Suc.hyps(1)[OF k])
  show ?case using i by (subst twrite.simps) (simp add: upt_conv_Cons IH)
qed

definition rposw :: "helem list \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "rposw ps pa = do { _ \<leftarrow> step 0 (pa, length ps); twrite ps Suc 0 (length ps) pa }"

definition rposc :: "helem list \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "rposc ps pa = do { _ \<leftarrow> step 0 pa; twrite ps (\<lambda>_. 0) 0 (length ps) pa }"

lemma rposw_eq [simp]: "rposw ps pa = do { _ \<leftarrow> step 0 (pa, length ps); step (4 * length ps + 1) (posw ps (length ps) pa) }"
proof -
  let ?f = "\<lambda>j a. a[snd (ps ! j) := Suc j]"
  have m: "fmid ?f [0..<length ps] pa \<le> max (mag pa) (length ps)"
  proof (rule fmid_inv[where P = "\<lambda>a. mag a \<le> max (mag pa) (length ps)"])
    fix x and a :: "nat list" assume "x \<in> set [0..<length ps]" "mag a \<le> max (mag pa) (length ps)"
    then show "mag (a[snd (ps ! x) := Suc x]) \<le> max (mag pa) (length ps)" by (intro mag_update_le) auto
  qed simp_all
  have e: "max X (max F R) = max X R" if "F \<le> X" for X F R :: nat using that by (simp add: max_def)
  show ?thesis unfolding rposw_def twrite_fold
    by (rule tick_eqI) (simp_all add: tfoldl_parts posw_def e[OF m])
qed

lemma rposc_eq [simp]: "rposc ps pa = do { _ \<leftarrow> step 0 pa; step (4 * length ps + 1) (posc ps (length ps) pa) }"
proof -
  let ?f = "\<lambda>j a. a[snd (ps ! j) := 0::nat]"
  have m: "fmid ?f [0..<length ps] pa \<le> mag pa"
    by (rule fmid_inv[where P = "\<lambda>a. mag a \<le> mag pa"]) simp_all
  then have o: "fmid ?f [0..<length ps] pa \<le> max (mag pa) (mag (fold ?f [0..<length ps] pa))" by simp
  show ?thesis unfolding rposc_def twrite_fold tfoldl_obs[OF o] by (simp add: posc_def)
qed

end
