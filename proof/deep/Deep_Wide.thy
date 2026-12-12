section \<open>Wide cuts and restart termination\<close>
theory Deep_Wide
  imports "Mikan_Band.Band_Split"
begin

definition wide_blocks :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "wide_blocks L G e = Suc (2^e + Suc e * (12*L div G))"

definition choose_wide where
  "choose_wide L T G s e =
    Option.bind (List.find (dy_block L T G s) [0..<wide_blocks L G e])
      (\<lambda>k. List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G])"

text \<open>A block test reads its two endpoints. The last possible shell
  test in the block can also read the right endpoint, but no test
  consults the record sequence beyond the last block.\<close>

lemma choose_wide_cong:
  assumes eq: "\<And>i. i \<le> 4*G*wide_blocks L G e \<Longrightarrow> s i = t i"
  shows "choose_wide L T G s e = choose_wide L T G t e"
proof -
  let ?n = "wide_blocks L G e"
  have first: "List.find (dy_block L T G s) [0..<?n] = List.find (dy_block L T G t) [0..<?n]"
  proof (rule find_cong)
    fix k assume "k \<in> set [0..<?n]"
    then have k: "k \<le> ?n" "Suc k \<le> ?n" by simp_all
    show "dy_block L T G s k = dy_block L T G t k"
      unfolding dy_block_def by (simp only: eq[OF mult_le_mono2[OF k(1)]] eq[OF mult_le_mono2[OF k(2)]])
  qed simp
  show ?thesis
  proof (cases "List.find (dy_block L T G t) [0..<?n]")
    case None then show ?thesis by (simp add: choose_wide_def first)
  next
    case (Some k)
    have kn: "Suc k \<le> ?n" using Some by (auto simp: find_Some_iff)
    have last: "4*G*Suc k \<le> 4*G*?n" by (rule mult_le_mono2[OF kn])
    have cut: "band_cut_test L T G s i = band_cut_test L T G t i"
      if i: "i \<in> set [4*G*k+G..<4*G*k+3*G]" for i
    proof -
      have lt: "i < 4*G*k+3*G" using i by simp
      have bounds: "i \<le> 4*G*?n" "Suc i \<le> 4*G*?n" "i+G \<le> 4*G*?n" "i-G \<le> 4*G*?n"
        using last lt unfolding mult_Suc_right by linarith+
      show ?thesis unfolding band_cut_test_def dy_shell_def
        by (simp only: eq[OF bounds(1)] eq[OF bounds(2)] eq[OF bounds(3)] eq[OF bounds(4)])
    qed
    have "List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] =
        List.find (band_cut_test L T G t) [4*G*k+G..<4*G*k+3*G]"
      by (rule find_cong) (rule refl, rule cut, assumption)
    then show ?thesis using Some by (simp add: choose_wide_def first)
  qed
qed

theorem choose_wide_total:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and T: "0 < T"
    and mono: "\<And>i. s i \<le> s (Suc i)"
    and start: "T < 2^(2^e)*s 0"
    and end_mass: "4*s (4*G*wide_blocks L G e) \<le> T"
  shows "\<exists>k i. choose_wide L T G s e = Some i \<and> k < wide_blocks L G e \<and>
         4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L T G s i \<and>
         T < 2^(2^e)*s i \<and> 4*s i \<le> T"
proof -
  let ?q = "2^e - 1 + e*(12*L div G)"
  let ?n = "wide_blocks L G e"
  have q: "?q \<le> ?n" unfolding wide_blocks_def by (simp add: mult_Suc; arith)
  have pos: "0 < s 0" using start by (cases "s 0") auto
  have blk: "\<exists>k<?n. dy_block L T G s k"
  proof (rule ccontr)
    assume no: "\<not> (\<exists>k<?n. dy_block L T G s k)"
    have fail: "\<not> dy_block L T G s k" if "k < 0 + ?q" for k
      using no q that by auto
    have init: "T \<le> s (4*G*0) * 2^(2^e)" using start by (simp add: mult.commute)
    have "T \<le> 2*s (4*G*?q)"
      using band_tail[where j=0, OF L G mono _ init _] fail pos by simp
    moreover have "s (4*G*?q) \<le> s (4*G*?n)"
      by (rule seq_mono[where s=s, OF mono], rule mult_le_mono2[OF q])
    ultimately show False using T end_mass by linarith
  qed
  obtain k where k: "List.find (dy_block L T G s) [0..<?n] = Some k"
    using blk by (cases "List.find (dy_block L T G s) [0..<?n]") (auto simp: find_None_iff)
  have hit: "k<?n" "dy_block L T G s k"
    using k by (auto dest: find_Some_iff[THEN iffD1])
  let ?xs = "[4*G*k+G..<4*G*k+3*G]"
  have "\<exists>i\<in>set ?xs. band_cut_test L T G s i"
    using dy_block_shell[OF G L pos mono hit(2)] by (auto simp: band_cut_test_def)
  then obtain i where i: "List.find (band_cut_test L T G s) ?xs = Some i"
    by (cases "List.find (band_cut_test L T G s) ?xs") (auto simp: find_None_iff)
  have shell: "4*G*k+G \<le> i" "i < 4*G*k+3*G" "band_cut_test L T G s i"
    using i by (auto dest: find_Some_iff[THEN iffD1])
  have first: "s 0 \<le> s i" by (rule seq_mono[where s=s, OF mono]) simp
  have "i < 4*G*Suc k" using shell(2) G by simp
  then have "i \<le> 4*G*?n" using hit(1) mult_le_mono2[of "Suc k" ?n "4*G"] by simp
  then have last: "s i \<le> s (4*G*?n)" by (rule seq_mono[where s=s, OF mono])
  have above: "T < 2^(2^e) * s i" using start mult_le_mono2[OF first, of "2^(2^e)"] by linarith
  show ?thesis using hit(1) shell above last end_mass k i by (auto simp: choose_wide_def)
qed

definition wide_radius :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "wide_radius gap S i = 6*gap + gap*i div S"

lemma wide_radius_mono:
  "i \<le> j \<Longrightarrow> wide_radius gap S i \<le> wide_radius gap S j"
  unfolding wide_radius_def by (intro add_left_mono div_le_mono mult_le_mono2)

lemma wide_radius_step:
  "wide_radius gap S i + gap*j div S \<le> wide_radius gap S (i+j)"
  unfolding wide_radius_def using div_sum_le[of "gap*i" S "gap*j"]
  by (simp add: distrib_left add.assoc)

context settled_balls
begin

lemma restricted_band_volume:
  assumes A: "A \<subseteq> U" and radii: "lo+w \<le> r" "r+w \<le> hi" "hi \<le> 2*D"
  shows "vol (band w height (level r) A) \<le> vol (A \<inter> ball hi) - vol (A \<inter> ball lo)"
proof -
  have w: "w \<le> r" and lo: "lo \<le> r-w" and top: "r+w \<le> 2*D" using radii by linarith+
  have UA: "U \<inter> A = A" using A by blast
  have band: "band w height (level r) A = (A \<inter> ball (r+w)) - (A \<inter> ball (r-w))"
    using band_level[OF top] band_Int[of w height "level r" U A] UA w by auto
  have sub: "band w height (level r) A \<subseteq> (A \<inter> ball hi) - (A \<inter> ball lo)"
    using band ball_mono[OF radii(2)] ball_mono[OF lo] by blast
  have fin_A: "finite A" by (rule finite_subset[OF A finite])
  have fin: "finite (A \<inter> ball lo)" "finite ((A \<inter> ball hi) - (A \<inter> ball lo))" using fin_A by simp_all
  have incl: "A \<inter> ball lo \<subseteq> A \<inter> ball hi" using ball_mono[of lo hi] radii by fastforce
  have "vol (band w height (level r) A) \<le> vol ((A \<inter> ball hi) - (A \<inter> ball lo))"
    by (rule sum_mono2[OF fin(2) sub]) simp
  also have "\<dots> = vol (A \<inter> ball hi) - vol (A \<inter> ball lo)"
    by (rule sum_diff_nat[OF fin(1) incl])
  finally show ?thesis .
qed

theorem wide_cut_geometry:
  fixes gap L G e S j :: nat and rad sz :: "nat \<Rightarrow> nat" and K C :: "nat set"
  assumes gap: "D = 4*gap" and A: "A \<subseteq> U" and pos: "0 < vol U" "0 < L" "0 < G"
    and starts: "vol U < 2^(2^e)*vol (A \<inter> ball (6*gap))"
    and cap: "4*vol (ball (7*gap)) \<le> vol U"
  defines "S \<equiv> 4*G*wide_blocks L G e"
    and "rad \<equiv> wide_radius gap S"
    and "sz \<equiv> \<lambda>i. vol (A \<inter> ball (rad i))"
    and "j \<equiv> the (choose_wide L (vol U) G sz e)"
    and "K \<equiv> A \<inter> ball (rad (Suc j))"
    and "C \<equiv> A \<inter> ball (rad j)"
  shows "C \<subseteq> K" "K \<subseteq> A" "4*vol C \<le> vol U" "A \<inter> ball (6*gap) \<subseteq> C"
    "vol K - vol C \<le> vol C * deficit (vol U) (vol C) div (24*L)"
    "if outward then padded_split E c (Suc (gap div S)) A K (A-C)
      else padded_split E c (Suc (gap div S)) A (A-C) K"
    "rises E c A height"
    "vol (band (gap*G div S) height (level (rad j)) A)
      \<le> vol C * (deficit (vol U) (vol C) * G) div (12*L)"
    "rad j \<le> rad (Suc j)" "rad (Suc j) \<le> 7*gap"
proof -
  have pS: "0 < S" unfolding S_def wide_blocks_def using pos by simp
  have rad: "rad 0 = 6*gap" "rad S = 7*gap" unfolding rad_def wide_radius_def using pS by simp_all
  have finA: "finite A" by (rule finite_subset[OF A finite])
  have mono: "sz i \<le> sz (Suc i)" for i
  proof -
    have "rad i \<le> rad (Suc i)" unfolding rad_def by (rule wide_radius_mono) simp
    then have "ball (rad i) \<subseteq> ball (rad (Suc i))" by (rule ball_mono)
    then have inc: "A \<inter> ball (rad i) \<subseteq> A \<inter> ball (rad (Suc i))" by blast
    have fin: "finite (A \<inter> ball (rad (Suc i)))" using finA by simp
    show ?thesis unfolding sz_def by (rule sum_mono2[OF fin inc]) simp
  qed
  have "vol (A \<inter> ball (7*gap)) \<le> vol (ball (7*gap))"
    using finite ball_sub by (intro sum_mono2) (auto intro: finite_subset)
  then have end_mass: "4*sz S \<le> vol U" using cap by (simp only: sz_def rad; linarith)
  have begin_mass: "vol U < 2^(2^e)*sz 0" using starts by (simp only: sz_def rad)
  obtain k i where selected: "choose_wide L (vol U) G sz e = Some i" and i:
    "k < wide_blocks L G e" "i < 4*G*k+3*G" "band_cut_test L (vol U) G sz i" "4*sz i \<le> vol U"
    "4*G*k+G \<le> i"
    using choose_wide_total[OF pos(2,3,1) mono begin_mass end_mass[unfolded S_def]] by blast
  have j: "j = i" by (simp add: j_def selected)
  have step_width: "rad j + gap div S \<le> rad (Suc j)"
    using wide_radius_step[of gap S j 1] by (simp add: rad_def)
  show "C \<subseteq> K" unfolding C_def K_def by (intro Int_mono ball_mono) (use step_width in auto)
  show "K \<subseteq> A" unfolding K_def by blast
  show "4*vol C \<le> vol U" using i(4) by (simp only: C_def j sz_def)
  show "A \<inter> ball (6*gap) \<subseteq> C" unfolding C_def rad(1)[symmetric]
    by (intro Int_mono ball_mono) (auto simp: rad_def intro: wide_radius_mono)
  show "vol K - vol C \<le> vol C * deficit (vol U) (vol C) div (24*L)"
    using i(3) by (simp add: C_def K_def j band_cut_test_def dy_shell_def sz_def)
  show "if outward then padded_split E c (Suc (gap div S)) A K (A-C)
      else padded_split E c (Suc (gap div S)) A (A-C) K"
    unfolding C_def K_def by (rule oriented_split[OF A]) (use step_width in simp_all)
  show "rises E c A height" by (rule rises_mono[OF height_rises A])
  let ?w = "gap*G div S"
  have jG: "G \<le> j" using j i(5) by arith
  have end_index: "4*G*Suc k \<le> S" unfolding S_def by (rule mult_le_mono2) (use i(1) in simp)
  have hi: "j+G \<le> S" using j i(2) end_index by simp
  show "rad j \<le> rad (Suc j)" using step_width by simp
  have "Suc j \<le> S" using hi pos(3) by simp
  then show "rad (Suc j) \<le> 7*gap" unfolding rad(2)[symmetric] rad_def by (rule wide_radius_mono)
  have low: "rad (j-G)+?w \<le> rad j"
    using wide_radius_step[of gap S "j-G" G] jG by (simp add: rad_def)
  have high: "rad j+?w \<le> rad (j+G)"
    unfolding rad_def by (rule wide_radius_step)
  have "rad (j+G) \<le> rad S" unfolding rad_def by (rule wide_radius_mono[OF hi])
  then have limit: "rad (j+G) \<le> 2*D" using rad(2) gap by linarith
  have "vol (band ?w height (level (rad j)) A) \<le> sz (j+G) - sz (j-G)"
    unfolding sz_def by (rule restricted_band_volume[OF A low high limit])
  also have "\<dots> \<le> vol C * (deficit (vol U) (vol C) * G) div (12*L)"
    using i(3) by (simp add: band_cut_test_def C_def j sz_def)
  finally show "vol (band ?w height (level (rad j)) A) \<le> vol C * (deficit (vol U) (vol C) * G) div (12*L)" .
qed

end

text \<open>
  Every attempt starts over with the stored centers. The final remainder avoids
  a removed radius-six ball and still satisfies the mass cap of a skipped ball.
  The order of processing the centers is immaterial to this invariant.
\<close>

fun wide_remainder :: "('a \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow> 'a list \<Rightarrow> 'b \<Rightarrow> 'b" where
  "wide_remainder carve_one [] A = A"
| "wide_remainder carve_one (p#ps) A = wide_remainder carve_one ps (carve_one p A)"

fun deep_attempts :: "nat \<Rightarrow> ('a list \<Rightarrow> 'a + 'b) \<Rightarrow> 'a list \<Rightarrow> 'b option" where
  "deep_attempts 0 attempt cs = None"
| "deep_attempts (Suc k) attempt cs =
    (case attempt cs of Inl z \<Rightarrow> deep_attempts k attempt (z#cs) | Inr result \<Rightarrow> Some result)"

locale wide_restarts =
  fixes P :: "'v set" and mass :: "'v \<Rightarrow> nat" and tau D :: nat
    and reaches :: "'v \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool"
  assumes finite_P: "finite P" and positive: "0 < sum mass P"
    and balls: "directed_balls reaches"
begin

interpretation B: directed_balls reaches by (rule balls)

abbreviation "M \<equiv> sum mass P"

definition stored_ok where
  "stored_ok cs \<longleftrightarrow> disjoint_cores (map fst cs) \<and>
    (\<forall>(Z,u,out)\<in>set cs. Z \<subseteq> P \<and> B.compact_at D u Z \<and> M < 2^tau*sum mass Z)"

definition remainder_ok where
  "remainder_ok cs A \<longleftrightarrow> A \<subseteq> P \<and>
    (\<forall>(Z,u,out)\<in>set cs.
      2^tau*sum mass (A \<inter> {v. if out then reaches u (6*D) v else reaches v (6*D) u}) \<le> M)"

lemma store:
  assumes stored: "stored_ok cs" and rem: "remainder_ok cs A"
    and new: "Z \<subseteq> A" "B.compact_at D u Z" "M < 2^tau*sum mass Z"
  shows "stored_ok ((Z,u,out)#cs)"
proof -
  have finite: "finite A" using rem finite_P unfolding remainder_ok_def by (blast intro: finite_subset)
  have fresh: "Y \<inter> Z = {}" if old: "(Y,v,dir)\<in>set cs" for Y v dir
  proof -
    have prior: "B.compact_at D v Y" using stored old by (auto simp: stored_ok_def)
    have caps: "\<forall>(Z,u,out)\<in>set cs. 2^tau*sum mass
        (A \<inter> {x. if out then reaches u (6*D) x else reaches x (6*D) u}) \<le> M"
      using rem unfolding remainder_ok_def by (rule conjunct2)
    have cap: "2^tau*sum mass (A \<inter> {x. if dir then reaches v (6*D) x else reaches x (6*D) v}) \<le> M"
      using bspec[OF caps old] by (simp only: prod.case)
    show ?thesis by (rule B.residual_disjoint[OF prior new(2,1) finite new(3) cap])
  qed
  have "Z \<inter> \<Union>(fst ` set cs) = {}" using fresh by (auto; metis IntI empty_iff)
  then show ?thesis using stored rem new by (auto simp: stored_ok_def remainder_ok_def)
qed

lemma stored_count:
  assumes good: "stored_ok cs"
  shows "length cs < 2^tau"
proof -
  have sub: "\<Union>(set (map fst cs)) \<subseteq> P" and disj: "disjoint_cores (map fst cs)"
    using good unfolding stored_ok_def by (force split: prod.splits)+
  have large: "M < 2^tau*sum mass Z" if "Z\<in>set (map fst cs)" for Z
    using good that unfolding stored_ok_def by (force split: prod.splits)
  have "length (map fst cs) < 2^tau"
    by (rule restart_count[OF finite_P refl positive sub disj large])
  then show ?thesis by simp
qed

lemma wide_remainder_cap:
  assumes "A \<subseteq> P"
    and carve_one: "\<And>Z u out R. (Z,u,out) \<in> set cs \<Longrightarrow> R \<subseteq> P \<Longrightarrow>
      carve_one (Z,u,out) R \<subseteq> R \<and> 2^tau * sum mass (carve_one (Z,u,out) R \<inter>
        {v. if out then reaches u (6*D) v else reaches v (6*D) u}) \<le> M"
  shows "remainder_ok cs (wide_remainder carve_one cs A)"
proof -
  have sub: "wide_remainder carve_one ps R \<subseteq> R" if "set ps \<subseteq> set cs" "R \<subseteq> P" for ps R
    using that
  proof (induction ps arbitrary: R)
    case Nil
    then show ?case by simp
  next
    case (Cons p ps)
    obtain Z u out where p: "p = (Z,u,out)" by (cases p) auto
    have head: "(Z,u,out) \<in> set cs" using Cons.prems by (simp add: p)
    have step: "carve_one p R \<subseteq> R" using carve_one[OF head Cons.prems(2)] by (simp add: p)
    have later: "wide_remainder carve_one ps (carve_one p R) \<subseteq> carve_one p R"
      by (rule Cons.IH) (use Cons.prems step in auto)
    show ?case using subset_trans[OF later step] by simp
  qed
  have rem: "wide_remainder carve_one ps R \<subseteq> P \<and>
    (\<forall>(Z,u,out)\<in>set ps. 2^tau*sum mass (wide_remainder carve_one ps R \<inter>
       {v. if out then reaches u (6*D) v else reaches v (6*D) u}) \<le> M)"
    if "set ps \<subseteq> set cs" "R \<subseteq> P" for ps R
    using that
  proof (induction ps arbitrary: R)
    case Nil
    then show ?case by simp
  next
    case (Cons p ps)
    obtain Z u out where p: "p = (Z,u,out)" by (cases p) auto
    have hd: "p \<in> set cs" using Cons.prems by simp
    have cut_cap: "carve_one p R \<subseteq> R" "2^tau * sum mass (carve_one p R \<inter>
       {v. if out then reaches u (6*D) v else reaches v (6*D) u}) \<le> M"
      using carve_one[OF hd[unfolded p] Cons.prems(2)] by (simp_all only: p)
    have ps: "set ps \<subseteq> set cs" and R: "carve_one p R \<subseteq> P" using Cons.prems cut_cap by auto
    have later: "wide_remainder carve_one ps (carve_one p R) \<subseteq> carve_one p R" by (rule sub[OF ps R])
    have vols: "sum mass (wide_remainder carve_one ps (carve_one p R) \<inter>
       {v. if out then reaches u (6*D) v else reaches v (6*D) u}) \<le>
       sum mass (carve_one p R \<inter> {v. if out then reaches u (6*D) v else reaches v (6*D) u})"
      by (rule sum_mono2) (use later finite_P R in \<open>auto intro: finite_subset\<close>)
    have "2^tau*sum mass (wide_remainder carve_one ps (carve_one p R) \<inter>
      {v. if out then reaches u (6*D) v else reaches v (6*D) u}) \<le> M"
      by (rule order_trans[OF mult_le_mono2[OF vols] cut_cap(2)])
    then show ?case using Cons.IH[OF ps R] by (simp add: p)
  qed
  show ?thesis using rem[OF subset_refl assms(1)] by (simp add: remainder_ok_def)
qed

theorem deep_attempts_correct:
  assumes valid: "\<And>cs. state_ok cs \<Longrightarrow> stored_ok cs"
    and initial: "state_ok []"
    and step: "\<And>cs z. state_ok cs \<Longrightarrow> attempt cs = Inl z \<Longrightarrow> state_ok (z#cs)"
    and finish: "\<And>cs result. state_ok cs \<Longrightarrow> attempt cs = Inr result \<Longrightarrow> result_ok result"
  shows "\<exists>result. deep_attempts (2^tau) attempt [] = Some result \<and> result_ok result"
proof -
  have by_fuel: "\<exists>result. deep_attempts k attempt cs = Some result \<and> result_ok result"
    if "state_ok cs" "2^tau \<le> k + length cs" for k cs
    using that
  proof (induction k arbitrary: cs)
    case 0
    have stored: "stored_ok cs" by (rule valid[OF "0.prems"(1)])
    have "length cs < 2^tau" by (rule stored_count[OF stored])
    moreover have "2^tau \<le> length cs" using "0.prems"(2) by simp
    ultimately show ?case by (meson not_le)
  next
    case (Suc k)
    show ?case
    proof (cases "attempt cs")
      case (Inl z)
      have good: "state_ok (z#cs)" by (rule step[OF Suc.prems(1) Inl])
      have fuel: "2^tau \<le> k + length (z#cs)" using Suc.prems(2) by simp
      show ?thesis using Suc.IH[OF good fuel] Inl by simp
    next
      case (Inr result)
      then show ?thesis using finish[OF Suc.prems(1) Inr] by simp
    qed
  qed
  show ?thesis by (rule by_fuel[OF initial]) simp
qed

end

end
