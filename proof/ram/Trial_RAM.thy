section \<open>Deciding a trial and bounding the machine parameters\<close>
theory Trial_RAM
  imports Reader_RAM
begin

datatype rtrial = RTHeavy | RTCut bool "helem list" nat nat nat nat

instantiation rtrial :: mag begin
fun mag_rtrial :: "rtrial \<Rightarrow> nat" where
  "mag_rtrial RTHeavy = 0"
| "mag_rtrial (RTCut out ps a b c1 c2) = max (mag ps) (max (max a b) (max c1 c2))"
instance ..
end

definition rslice :: "helem list \<Rightarrow> nat \<Rightarrow> nat set" where "rslice ps a = set (map snd (take a ps))"

definition rtabs :: "rtrial \<Rightarrow> nat band_trial" where
  "rtabs z = (case z of RTHeavy \<Rightarrow> Band_Heavy
     | RTCut out ps a b c1 c2 \<Rightarrow> Band_Cut out (rslice ps a) (rslice ps b) (rslice ps c2 - rslice ps c1))"

definition rearly :: "helem list \<Rightarrow> rside \<Rightarrow> helem list \<Rightarrow> rside \<Rightarrow> rtrial option" where
  "rearly ps1 z1 ps2 z2 = (case z1 of RLight a b c1 c2 \<Rightarrow> Some (RTCut True ps1 a b c1 c2)
     | RHeavy \<Rightarrow> (case z2 of RHeavy \<Rightarrow> Some RTHeavy | RLight a b c1 c2 \<Rightarrow> Some (RTCut False ps2 a b c1 c2)
         | RMore \<Rightarrow> None)
     | RMore \<Rightarrow> (case z2 of RLight a b c1 c2 \<Rightarrow> Some (RTCut False ps2 a b c1 c2) | _ \<Rightarrow> None))"

fun rsize :: "rtrial \<Rightarrow> nat" where
  "rsize RTHeavy = 0"
| "rsize (RTCut out ps a b c1 c2) = length ps"

lemma rearly_size:
  "rearly ps1 z1 ps2 z2 = Some z \<Longrightarrow> length ps1 \<le> bud \<Longrightarrow> length ps2 \<le> bud \<Longrightarrow> rsize z \<le> bud"
  by (cases z1; cases z2) (auto simp: rearly_def)

definition rgood :: "nat set \<Rightarrow> rtrial \<Rightarrow> bool" where
  "rgood P z = (case z of RTCut out ps a b c1 c2 \<Rightarrow> distinct (map snd ps) \<and> set (map snd ps) \<subseteq> P
     | RTHeavy \<Rightarrow> False)"

lemma rearly_good:
  "rearly ps1 z1 ps2 z2 = Some z \<Longrightarrow> z \<noteq> RTHeavy \<Longrightarrow> distinct (map snd ps1) \<Longrightarrow> set (map snd ps1) \<subseteq> P \<Longrightarrow>
    distinct (map snd ps2) \<Longrightarrow> set (map snd ps2) \<subseteq> P \<Longrightarrow> rgood P z"
  by (cases z1; cases z2) (auto simp: rearly_def rgood_def)

lemma rearly_abs: "map_option rtabs (rearly ps1 z1 ps2 z2) = band_early (rabs ps1 z1) (rabs ps2 z2)"
  by (cases z1; cases z2) (simp_all add: rearly_def rtabs_def rabs_def rslice_def)

context bsearch
begin

lemma post_ok:
  assumes p: "ball_post b ps inc" and c: "ok c"
  shows "set (map snd ps) \<subseteq> {x. ok x}"
proof
  fix x assume "x \<in> set (map snd ps)"
  then obtain kk where kx: "(kk, x) \<in> set ps" by auto
  have all: "\<forall>(k, x) \<in> set ps. x < N \<and> 0 \<le> k \<and> k \<le> cap \<and> \<delta> x = enat (nat k)"
    by (rule conjunct1[OF conjunct2[OF conjunct2[OF p[unfolded ball_post_def]]]])
  have "\<delta> x = enat (nat kk)" using bspec[OF all kx] by simp
  then have "\<exists>q. is_arc_walk A c q x \<and> nat (walk_weight q) = nat kk" by (rule \<delta>_attained)
  then obtain q where q: "is_arc_walk A c q x" by (elim exE conjE)
  show "x \<in> {x. ok x}"
  proof (cases q)
    case Nil then show ?thesis using q c by simp
  next
    case (Cons _ _) then show ?thesis using A_walk_ok[OF q] by simp
  qed
qed

lemma ball_post_length:
  assumes p: "ball_post b ps inc" and m: "\<And>x. x < N \<Longrightarrow> 1 \<le> mass ! x"
  shows "length ps \<le> b"
proof -
  have dis: "distinct (map snd ps)" and tot: "sum_list (map (\<lambda>(k, x). mass ! x) ps) \<le> b"
    and inN: "\<forall>(k, x) \<in> set ps. x < N" using p unfolding ball_post_def by auto
  have "length ps = sum_list (map (\<lambda>_. 1::nat) ps)" by (induction ps) simp_all
  also have "\<dots> \<le> sum_list (map (\<lambda>(k, x). mass ! x) ps)"
    by (rule sum_list_mono) (use inN m in auto)
  finally show ?thesis using tot by linarith
qed

end

definition hvr :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "hvr D h i = D * (h + i) div h"

fun level_table where
  "level_table r 0=[]"
| "level_table r (Suc n)=(let a=level_table r n in
     a@[if n=0 \<or> r=0 then 0 else Suc (a!drop_bit r n)])"

locale nat_keys =
  fixes r k w :: nat and lt :: "nat list"
  assumes r_pos: "0 < r" and w: "w \<le> r * k" and lt: "lt = level_table r (2^w)"
begin
abbreviation "K \<equiv> k*2^r"
end

locale band_ram = band_csr V mass L N st to eid cst E c D d arrange b + RK: nat_keys r k w ltb
  for V mass L N st to eid cst E c D d arrange b r k w ltb +
  fixes btab :: "nat list" and Tm :: nat
  assumes cap_w: "2 * D < 2^w" and btab: "\<And>x. x \<le> Tm \<Longrightarrow> btab ! x = bits x" and Tm: "G.vol V \<le> Tm"
begin

definition marked :: "bool list \<Rightarrow> nat set" where "marked ua = {v. v < N \<and> ua ! v}"

lemma mass_pos: "x < N \<Longrightarrow> 1 \<le> mass ! x" using degree[of x True] by simp

lemma card_le_vol: "P \<subseteq> {..<N} \<Longrightarrow> card P \<le> G.vol P"
proof -
  assume PN: "P \<subseteq> {..<N}"
  have f: "finite P" using PN finite_subset by blast
  have "card P = (\<Sum>x\<in>P. 1::nat)" by simp
  also have "\<dots> \<le> (\<Sum>x\<in>P. mass ! x)" by (rule sum_mono) (use PN mass_pos in auto)
  finally show ?thesis by (simp add: G.vol_def)
qed

definition bconst :: "nat \<Rightarrow> bool" where
  "bconst B \<longleftrightarrow> Suc RK.K \<le> B \<and> 2^w \<le> B \<and> N \<le> B \<and> (\<forall>out. length (to out) \<le> B) \<and> 2*D + mag cst \<le> B \<and>
     4*B.bG*Suc B.bN \<le> B \<and> D * (4*B.bG*Suc B.bN) + B.lw \<le> B \<and> 4 * (Tm + 1) * (Tm + 1) \<le> B \<and>
     d + 128 * B.hS + 512 * B.bH + 128 * B.bS + 512 * B.bN + Suc (2 * D) \<le> B"

lemma bconst_T: "bconst B \<Longrightarrow> T \<le> Tm \<Longrightarrow> 4 * (T + 1) * (T + 1) \<le> B"
proof -
  assume C: "bconst B" and T: "T \<le> Tm"
  have "4 * (T + 1) * (T + 1) \<le> 4 * (Tm + 1) * (Tm + 1)" using T by (intro mult_le_mono) simp_all
  then show ?thesis using C unfolding bconst_def by linarith
qed

lemma Suc_le_sq: "Suc T \<le> 4 * (T + 1) * (T + 1)"
proof -
  have "4 * (T + 1) * 1 \<le> 4 * (T + 1) * (T + 1)" by (rule mult_le_mono2) simp
  then show ?thesis by simp
qed

lemma bconst_TB: "bconst B \<Longrightarrow> T \<le> Tm \<Longrightarrow> Suc T \<le> B"
  by (rule le_trans[OF Suc_le_sq bconst_T])

lemma bconst_T1: "bconst B \<Longrightarrow> T \<le> Tm \<Longrightarrow> T \<le> B"
  using bconst_TB[of B T] by simp

lemma bconst_facts:
  assumes "bconst B"
  shows "2 * D \<le> B" "B.hS \<le> B" "N \<le> B" "d \<le> B" "Suc (D div B.hS) \<le> B" "128 * B.hS \<le> B" "B.hw \<le> B"
    "512 * B.bH \<le> B" "Suc (D div B.bS) \<le> B" "128 * B.bS \<le> B" "B.lw \<le> B" "512 * B.bN \<le> B" "Tm \<le> B" "4 \<le> B"
proof -
  have a: "d + 128 * B.hS + 512 * B.bH + 128 * B.bS + 512 * B.bN + Suc (2 * D) \<le> B" "N \<le> B"
    "4 * (Tm + 1) * (Tm + 1) \<le> B" using assms by (simp_all add: bconst_def)
  have hw: "B.hw \<le> D" "B.lw \<le> D" by (simp_all add: B.hw_def B.lw_def)
  have dd: "D div B.hS \<le> D" "D div B.bS \<le> D" by simp_all
  have q: "Suc Tm \<le> 4 * (Tm + 1) * (Tm + 1)" by (rule Suc_le_sq)
  have q4: "4 * 1 * 1 \<le> 4 * (Tm + 1) * (Tm + 1)" by (intro mult_le_mono) simp_all
  show "2 * D \<le> B" "B.hS \<le> B" "N \<le> B" "d \<le> B" "Suc (D div B.hS) \<le> B" "128 * B.hS \<le> B" "B.hw \<le> B"
    "512 * B.bH \<le> B" "Suc (D div B.bS) \<le> B" "128 * B.bS \<le> B" "B.lw \<le> B" "512 * B.bN \<le> B" "Tm \<le> B" "4 \<le> B"
    using a hw dd q q4 by linarith+
qed

definition zeroed :: "nat list \<Rightarrow> bool" where "zeroed a \<longleftrightarrow> length a = N \<and> (\<forall>v<N. a ! v = 0)"

end

subsection \<open>Collecting the cuts of one call, step by step\<close>

text \<open>The loop of \<open>band_collect\<close>: centers in increasing order, each tried only while it lies in
  both remaining regions \<open>U\<close> and \<open>W\<close>, until one of them has lost a quarter of the volume.
  \<open>U\<close> and \<open>W\<close> are mark arrays with their volumes kept alongside, so the stopping test and
  the membership test are a few steps each. A cut removes its core from one side: every
  record before the cut position is unmarked, at most the number of records of the
  successful search, which the trial has already paid for.

  The result keeps each cut as the trial returned it (records and positions). The side that
  ends the loop is read off its mark array afterwards.

  Cost: \<open>16\<close> per center plus \<open>RC + 10\<close> per unit of \<open>band_allowance\<close>, the measure of
  \<open>Band_Budget\<close> that counts every attempted trial and the heavy node.\<close>

datatype rcover = RCenter nat | RSide bool "rtrial list"

instantiation rcover :: mag begin
fun mag_rcover :: "rcover \<Rightarrow> nat" where
  "mag_rcover (RCenter s) = s"
| "mag_rcover (RSide sd zs) = mag zs"
instance ..
end

fun rjoin :: "bool \<Rightarrow> rtrial \<Rightarrow> rcover \<Rightarrow> rcover" where
  "rjoin out x (RSide side xs) = RSide side (if out = side then x # xs else xs)"
| "rjoin out x (RCenter s) = RCenter s"

fun rcut :: "rtrial \<Rightarrow> nat set \<times> nat set \<times> nat set" where
  "rcut RTHeavy = ({}, {}, {})"
| "rcut (RTCut out ps a b c1 c2) = (rslice ps a, rslice ps b, rslice ps c2 - rslice ps c1)"

lemma rtabs_cut: "rtabs (RTCut out ps a b c1 c2) = Band_Cut out (fst (rcut (RTCut out ps a b c1 c2)))
    (fst (snd (rcut (RTCut out ps a b c1 c2)))) (snd (snd (rcut (RTCut out ps a b c1 c2))))"
  by (simp add: rtabs_def)

context band_ram
begin

definition rcabs :: "bool list \<Rightarrow> bool list \<Rightarrow> rcover \<Rightarrow> nat band_cover" where
  "rcabs ua wa x = (case x of RCenter s \<Rightarrow> Band_Center s
     | RSide sd xs \<Rightarrow> Band_Side sd (map rcut xs) (marked (if sd then ua else wa)))"

lemma rcabs_join: "rcabs ua wa (rjoin out x y) = join_cut out (rcut x) (rcabs ua wa y)"
  by (cases y) (simp_all add: rcabs_def)

lemma rcabs_join_opt:
  "map_option (rcabs ua wa) (map_option (rjoin out x) y) = map_option (join_cut out (rcut x)) (map_option (rcabs ua wa) y)"
  by (cases y) (simp_all add: rcabs_join)

lemma marked_upd: "length ua = N \<Longrightarrow> marked (ua[x := False]) = marked ua - {x}"
proof -
  assume "length ua = N"
  then have "\<And>y. y < N \<Longrightarrow> ua[x := False] ! y = (ua ! y \<and> y \<noteq> x)"
    by (case_tac "x < N") (auto simp: nth_list_update list_update_beyond)
  then show ?thesis unfolding marked_def by blast
qed

lemma marked_fin: "finite (marked ua)" by (simp add: marked_def)

text \<open>Unmark the vertices of the first \<open>a\<close> records and take their mass off the volume.\<close>

fun unmark :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> helem list \<Rightarrow> (bool list \<times> nat) tick" where
  "unmark ua v 0 ps = step 1 (ua, v)"
| "unmark ua v (Suc a) [] = step 1 (ua, v)"
| "unmark ua v (Suc a) (p # ps) = do {
     g \<leftarrow> step 4 (snd p < N \<and> ua ! snd p);
     if g then do { ub \<leftarrow> step 3 (ua[snd p := False]); u \<leftarrow> step 3 (v - mass ! snd p); unmark ub u a ps }
     else unmark ua v a ps }"

lemma unmark_spec:
  "length ua = N \<Longrightarrow> v = G.vol (marked ua) \<Longrightarrow>
    length (fst (tval (unmark ua v a ps))) = N \<and>
    marked (fst (tval (unmark ua v a ps))) = marked ua - set (map snd (take a ps)) \<and>
    snd (tval (unmark ua v a ps)) = G.vol (marked (fst (tval (unmark ua v a ps)))) \<and>
    ttime (unmark ua v a ps) \<le> 10 * length ps + 1"
proof (induction ps arbitrary: ua v a)
  case Nil then show ?case by (cases a) simp_all
next
  case (Cons p ps)
  show ?case
  proof (cases a)
    case 0 then show ?thesis using Cons.prems by simp
  next
    case (Suc a')
    show ?thesis
    proof (cases "snd p < N \<and> ua ! snd p")
      case True
      let ?ub = "ua[snd p := False]"
      have m: "marked ?ub = marked ua - {snd p}" by (rule marked_upd[OF Cons.prems(1)])
      have x: "snd p \<in> marked ua" using True by (simp add: marked_def)
      have vol: "v - mass ! snd p = G.vol (marked ?ub)"
        unfolding m Cons.prems(2) G.vol_def using sum_diff1_nat[of "(!) mass" "marked ua" "snd p"] x by simp
      have l: "length ?ub = N" using Cons.prems(1) by simp
      note I = Cons.IH[OF l vol, of a']
      have v: "tval (unmark ua v a (p # ps)) = tval (unmark ?ub (v - mass ! snd p) a' ps)"
        and t: "ttime (unmark ua v a (p # ps)) = 10 + ttime (unmark ?ub (v - mass ! snd p) a' ps)"
        using True by (simp_all add: Suc)
      have "marked ?ub - set (map snd (take a' ps)) = marked ua - set (map snd (take a (p # ps)))"
        unfolding m Suc by auto
      then show ?thesis unfolding v t using I by simp
    next
      case False
      have x: "snd p \<notin> marked ua" using False by (auto simp: marked_def)
      note I = Cons.IH[OF Cons.prems, of a']
      have v: "tval (unmark ua v a (p # ps)) = tval (unmark ua v a' ps)"
        and t: "ttime (unmark ua v a (p # ps)) = 4 + ttime (unmark ua v a' ps)"
        using False by (simp_all add: Suc del: de_Morgan_conj)
      have "marked ua - set (map snd (take a' ps)) = marked ua - set (map snd (take a (p # ps)))"
        using x unfolding Suc by auto
      then show ?thesis unfolding v t using I by simp
    qed
  qed
qed

text \<open>What the later stages need from the result: the kept cuts come from good searches and
  their records, two per unit, fit in the allowance; a heavy center lies in both regions and
  the allowance covers twice the volume, which pays for the heavy node.\<close>

definition collect_more :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> rcover option \<Rightarrow> bool" where
  "collect_more P al nc U W y \<longleftrightarrow>
     (\<forall>sd zs. y = Some (RSide sd zs) \<longrightarrow> (\<forall>z \<in> set zs. rgood P z) \<and> 2 * sum_list (map rsize zs) \<le> al \<and>
        length zs \<le> nc) \<and>
     (\<forall>s'. y = Some (RCenter s') \<longrightarrow> s' \<in> U \<inter> W \<and> 2 * G.vol P \<le> al)"

end

end
