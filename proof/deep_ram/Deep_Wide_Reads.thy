section \<open>Paying for failed wide-cut tests with records\<close>
theory Deep_Wide_Reads
  imports "Mikan_Deep.Deep_Stored_Scans" "Mikan_RAM.Reader_RAM"
begin

text \<open>When a test fails the cursor must increase. Up to the first
  successful test this pays for every test except possibly the last.
  Recording the cursor at success lets us continue charging from the
  same position in the second search.\<close>

lemma find_with_progress:
  fixes c :: "nat \<Rightarrow> nat"
  assumes step: "\<And>i. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> \<not> p i \<Longrightarrow> c i < c (Suc i)"
    and ab: "a \<le> b"
  shows "case find_with_count p [a..<b] of
      (None,n) \<Rightarrow> n + c a \<le> c b
    | (Some i,n) \<Rightarrow> a \<le> i \<and> i < b \<and> p i \<and> n + c a \<le> Suc (c i)"
  using ab step
proof (induction a rule: inc_induct)
  case base
  then show ?case by simp
next
  case (step i)
  have ih: "case find_with_count p [Suc i..<b] of
      (None,n) \<Rightarrow> n + c (Suc i) \<le> c b
    | (Some j,n) \<Rightarrow> Suc i \<le> j \<and> j < b \<and> p j \<and> n + c (Suc i) \<le> Suc (c j)"
    by (rule step.IH) (use step.prems in auto)
  have u: "[i..<b] = i # [Suc i..<b]" using step.hyps by (simp add: upt_conv_Cons)
  show ?case
  proof (cases "p i")
    case True
    then show ?thesis using step.hyps by (simp add: u)
  next
    case False
    have lt: "c i < c (Suc i)" by (rule step.prems[OF order_refl step.hyps(2) False])
    obtain x n where x: "find_with_count p [Suc i..<b] = (x,n)" by (metis prod.exhaust)
    show ?thesis using ih lt by (cases x; simp add: x u False; arith)
  qed
qed

lemma wide_test_counts:
  fixes rad :: "nat \<Rightarrow> nat"
  assumes mono: "mono rad"
    and run: "wide_choice_reads L T G (\<lambda>i. prefix_weight mass ps (rad i)) e = (result,n,m)"
  shows "n + m \<le> length ps + 2 \<and> m \<le> length ps + 1"
proof -
  let ?s = "\<lambda>i. prefix_weight mass ps (rad i)"
  let ?c = "\<lambda>i. cnt ps (rad i)"
  let ?h = "\<lambda>k. 4*G*k"
  let ?N = "wide_blocks L G e"
  have mc: "?c i \<le> ?c j" if "i \<le> j" for i j
    by (rule cnt_mono[OF monoD[OF mono that]])
  have ms: "?s i \<le> ?s j" if "i \<le> j" for i j
    by (rule prefix_weight_mono[OF monoD[OF mono that]])
  have grow: "?c i < ?c j" if "i \<le> j" "?s i < ?s j" for i j
    using mc[OF that(1)] that(2) weight_grows_count[of ps "rad i" "rad j" mass] by force
  have jump: "?c (?h k) < ?c (?h (Suc k))" if "\<not> dy_block L T G ?s k" for k
    by (rule grow) (simp, use that in \<open>unfold dy_block_def; linarith\<close>)
  obtain hit b where h: "find_with_count (dy_block L T G ?s) [0..<?N] = (hit,b)" by (metis prod.exhaust)
  have step: "0 \<le> k \<Longrightarrow> k < ?N \<Longrightarrow> \<not> dy_block L T G ?s k \<Longrightarrow> ?c (?h k) < ?c (?h (Suc k))"
    for k by (rule jump)
  note blocks = find_with_progress[where p="dy_block L T G ?s" and a=0 and b="?N"
    and c="\<lambda>k. ?c (?h k)", OF step zero_le, unfolded h]
  show ?thesis
  proof (cases hit)
    case None
    have "b + ?c (?h 0) \<le> ?c (?h ?N)" using blocks None by simp
    moreover have "n = b" "m = 0" using run by (simp_all add: wide_choice_reads_def h None)
    ultimately show ?thesis using cnt_le[of ps "rad (?h ?N)"] by linarith
  next
    case (Some k)
    have found: "dy_block L T G ?s k" "b + ?c (?h 0) \<le> Suc (?c (?h k))"
      using blocks Some by simp_all
    let ?a = "?h k + G" and ?z = "?h k + 3*G"
    let ?test = "band_cut_test L T G ?s"
    have advance: "?c i < ?c (Suc i)" if "?a \<le> i" "i < ?z" "\<not> ?test i" for i
    proof -
      have "\<not> dy_shell L T ?s i" using light_block_cut[OF ms found(1) that(1,2)] that(3) by blast
      then show ?thesis unfolding dy_shell_def by (intro grow; linarith)
    qed
    obtain x t where sec: "find_with_count ?test [?a..<?z] = (x,t)" by (metis prod.exhaust)
    have ae: "?a \<le> ?z" by simp
    have scan: "case find_with_count ?test [?a..<?z] of
         (None,j) \<Rightarrow> j + ?c ?a \<le> ?c ?z
       | (Some i,j) \<Rightarrow> ?a \<le> i \<and> i < ?z \<and> ?test i \<and> j + ?c ?a \<le> Suc (?c i)"
      by (rule find_with_progress[where c="?c", OF _ ae], rule advance; assumption)
    have t: "t + ?c ?a \<le> Suc (length ps)"
    proof (cases x)
      case None
      have "t + ?c ?a \<le> ?c ?z" using scan by (simp only: sec None prod.case option.case)
      then show ?thesis by (rule order.trans) (rule le_SucI[OF cnt_le])
    next
      case (Some i)
      have "t + ?c ?a \<le> Suc (?c i)" using scan by (simp only: sec Some prod.case option.case; blast)
      then show ?thesis by (rule order.trans) (rule Suc_le_mono[THEN iffD2, OF cnt_le])
    qed
    have eq: "n = b" "m = t" using run by (simp_all add: wide_choice_reads_def h Some sec)
    show ?thesis using eq found(2) t mc[OF le_add1, of "?h k" G] by linarith
  qed
qed

context shell_points
begin

corollary wide_scan_by_records:
  assumes run: "wide_choice_reads L T G (\<lambda>i. prefix_weight mass points (rad i)) e = (result,n,m)"
    and mono: "mono rad"
    and ranges: "mono blocks" "mono lower" "mono core" "mono pad" "mono upper"
    and filter: "q \<le> stored"
  shows "stored + 4*q + wide_cursor_pass blocks (Suc n) + wide_cursor_pass lower m +
    wide_cursor_pass core m + wide_cursor_pass pad m + wide_cursor_pass upper m + n + m
    \<le> 99*stored + 44"
proof -
  have reads: "n+m \<le> q+2 \<and> m \<le> q+1" using wide_test_counts[OF mono run] points_length by simp
  have "stored + 4*q + wide_cursor_pass blocks (Suc n) + wide_cursor_pass lower m +
      wide_cursor_pass core m + wide_cursor_pass pad m + wide_cursor_pass upper m + n + m \<le>
      stored + 4*q + (13*q + 7*Suc n) + (13*q + 7 * m) + (13*q + 7 * m) + (13*q + 7 * m) + (13*q + 7 * m) + n + m"
    by (intro add_mono wide_cursor_pass_bound ranges order_refl)
  also have "\<dots> = stored + 69*q + 8*(n+m) + 21 * m + 7" by arith
  also have "\<dots> \<le> stored + 69*stored + 8*(q+2) + 21*(q+1) + 7"
    by (intro add_mono mult_le_mono2 reads[THEN conjunct1] reads[THEN conjunct2] filter order_refl)
  also have "\<dots> \<le> 99*stored + 44" using filter by arith
  finally show ?thesis .
qed

end

text \<open>A restart prepends exactly one center. Counting visits to old
  centers by attempt number gives a triangular sum, including the
  possibility of an earlier exit.\<close>

lemma restart_scan_allowance:
  fixes k :: nat and B :: real
  assumes B: "0 \<le> B"
  shows "2 * attempt_charge k attempt (\<lambda>cs. real (length cs) * B) cs
       \<le> real k * (2 * real (length cs) + real k - 1) * B"
proof (induction k arbitrary: cs)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "attempt cs")
    case (Inl z)
    show ?thesis using Suc.IH[of "z#cs"] by (simp add: Inl algebra_simps)
  next
    case (Inr result)
    have "2 * attempt_charge (Suc k) attempt (\<lambda>cs. real (length cs) * B) cs =
        1 * (2 * real (length cs)) * B" by (simp add: Inr mult.assoc)
    also have "\<dots> \<le> real (Suc k) * (2 * real (length cs) + real (Suc k) - 1) * B"
      by (rule mult_right_mono[OF _ B], rule mult_mono) simp_all
    finally show ?thesis .
  qed
qed

context deep_attempt_context
begin

corollary restart_scan_budget:
  "2 * attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (length cs) * real (99 * G.vol P + 44)) []
    \<le> real ((2::nat)^(2^e)) * (real ((2::nat)^(2^e))-1) * real (99 * G.vol P + 44)"
  using restart_scan_allowance[where k="2^(2^e)" and attempt=deep_attempt and cs="[]"
    and B="real (99 * G.vol P + 44)"] by simp

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wide_test_counts shell_points.wide_scan_by_records
      deep_attempt_context.restart_scan_budget})
  then () else error "Unexpected oracle in the wide scan bound"
\<close>

end
