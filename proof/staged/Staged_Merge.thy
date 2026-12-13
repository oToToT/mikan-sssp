section \<open>Reconstruction with a separate width for each stage\<close>
theory Staged_Merge
  imports "Mikan_Math.Merge_Valid" "Mikan_Math.Recursion_Cost"
begin

subsection \<open>Composing directed padded splits\<close>

text \<open>In the forward order [A,B], a descending segment may start
  in B and finish in A. The walk length counts only positive edge costs.\<close>

definition padded_split where
  "padded_split E c t P A B \<longleftrightarrow> A \<union> B = P \<and>
    (\<forall>Q. Correctness.walk E Q \<and> set Q \<subseteq> P \<and> hd Q \<in> A-B \<and> last Q \<in> B-A
      \<longrightarrow> t \<le> posc c Q)"

lemma prefix_posc: "posc c xs \<le> posc c (xs @ ys)"
proof (induction ys rule: rev_induct)
  case (snoc y ys)
  have one: "posc c Z \<le> posc c (Z@[y])" for Z
  proof (cases "Z=[]")
    case False then show ?thesis by (subst posc_snoc[OF False]) simp
  qed simp
  show ?case using order_trans[OF snoc.IH one] by simp
qed simp

lemma suffix_posc: "posc c ys \<le> posc c (xs @ ys)"
proof (cases ys)
  case (Cons y ts) show ?thesis using posc_append[of c xs y ts] by (simp only: Cons; linarith)
qed simp

lemma split_short_walk:
  assumes split: "padded_split E c t P A B"
    and Q: "Correctness.walk E Q" "set Q \<subseteq> P" "posc c Q < t"
  obtains ys zs where "Q = ys @ zs" "set ys \<subseteq> B" "set zs \<subseteq> A"
proof -
  let ?ys = "takeWhile (\<lambda>x. x \<in> B) Q"
  let ?zs = "dropWhile (\<lambda>x. x \<in> B) Q"
  have eq: "Q = ?ys @ ?zs" by simp
  have ys: "set ?ys \<subseteq> B" by (auto dest: set_takeWhileD)
  have zs: "set ?zs \<subseteq> A"
  proof
    fix v assume "v \<in> set ?zs"
    then obtain pre post where part: "?zs = pre @ v # post" by (meson split_list)
    let ?q = "pre @ [v]"
    have nq: "?zs \<noteq> []" using part by simp
    have first: "hd ?zs \<notin> B" using hd_dropWhile[OF nq] .
    have path: "Q = ?ys @ ?q @ post" using eq part by (metis append.assoc append_Cons append_Nil)
    have suffix: "Correctness.walk E (?q @ post)" proof (rule walk_appendD2[where xs="?ys"])
      show "Correctness.walk E (?ys @ ?q @ post)" by (subst path[symmetric]) (rule Q(1))
      show "?q @ post \<noteq> []" by simp
    qed
    have sub: "Correctness.walk E ?q" by (rule walk_appendD[OF suffix]) simp
    have mem: "set ?q \<subseteq> P" using path Q(2) by (metis set_append Un_subset_iff)
    have small: "posc c ?q < t" using prefix_posc[of c ?q post] suffix_posc[of c "?q @ post" ?ys]
      Q(3) arg_cong[OF path, of "posc c"] by linarith
    have hd: "hd ?q \<in> A-B" using first part mem split
      by (cases pre) (auto simp: padded_split_def)
    have endpt: "last ?q \<notin> B-A"
      using sub mem hd small split unfolding padded_split_def by fastforce
    show "v \<in> A" using endpt mem split by (auto simp: padded_split_def)
  qed
  show thesis by (rule that[OF eq ys zs])
qed

inductive padded_refinement where
  leaf: "padded_refinement E c t P [P]"
| split: "padded_split E c t P A B \<Longrightarrow> padded_refinement E c t A ls \<Longrightarrow>
    padded_refinement E c t B rs \<Longrightarrow> padded_refinement E c t P (ls@rs)"

lemma seg_from_left:
  "seg_from ls k xs \<Longrightarrow> seg_from (ls@rs) k xs"
  by (induction xs arbitrary: k) (auto simp: nth_append)

lemma seg_from_concat:
  assumes "seg_from rs k xs" "seg_from ls (length ls - 1) ys"
  shows "seg_from (ls@rs) (length ls+k) (xs@ys)"
  using assms
proof (induction xs arbitrary: k)
  case Nil then show ?case using seg_from_left[of ls "length ls - 1" ys rs]
    by (auto intro: seg_from_mono)
next
  case (Cons x xs)
  then obtain j where j: "j \<le> k" "j < length rs" "x \<in> rs!j" "seg_from rs j xs" by auto
  have tail: "seg_from (ls@rs) (length ls+j) (xs@ys)" by (rule Cons.IH[OF j(4) Cons.prems(2)])
  show ?case using j tail by (auto simp: nth_append intro!: exI[of _ "length ls+j"])
qed

lemma padded_refinement_nonempty: "padded_refinement E c t P cs \<Longrightarrow> cs \<noteq> []"
  by (induction rule: padded_refinement.induct) auto

theorem padded_refinement_segment:
  assumes "padded_refinement E c t P cs" "Correctness.walk E Q" "set Q \<subseteq> P" "posc c Q < t"
  shows "segment cs Q"
  using assms
proof (induction arbitrary: Q rule: padded_refinement.induct)
  case (leaf E c t P)
  have "seg_from [P] 0 Q" using leaf.prems(2) by (induction Q) auto
  then show ?case using leaf.prems(1) by (auto simp: segment_def walk_def)
next
  case (split E c t P A B ls rs)
  obtain xs ys where eq: "Q = xs@ys" and parts: "set xs \<subseteq> B" "set ys \<subseteq> A"
    by (rule split_short_walk[OF split.hyps(1) split.prems])
  have xs: "seg_from rs (length rs-1) xs"
  proof (cases "xs=[]")
    case False
    have w: "Correctness.walk E xs" using walk_appendD split.prems(1) eq False by blast
    have "posc c xs < t" using prefix_posc[of c xs ys] split.prems(3) eq by simp
    then show ?thesis using split.IH(2)[OF w parts(1)] unfolding segment_def by blast
  qed simp
  have ys: "seg_from ls (length ls-1) ys"
  proof (cases "ys=[]")
    case False
    have w: "Correctness.walk E ys" using walk_appendD2 split.prems(1) eq False by blast
    have "posc c ys < t" using suffix_posc[of c ys xs] split.prems(3) eq by simp
    then show ?thesis using split.IH(1)[OF w parts(2)] unfolding segment_def by blast
  qed simp
  have "rs \<noteq> []" using split.hyps padded_refinement_nonempty by blast
  then have "length (ls@rs)-1 = length ls+(length rs-1)" by (cases rs) simp_all
  then show ?case using seg_from_concat[OF xs ys] eq split.prems(1)
    by (auto simp: segment_def walk_def)
qed

text \<open>
  A stage merges an induced subset of the parent at the parent's distance scale.
  The parent invariant holds on this subset even when a path witnessing weak
  diameter leaves the subset. A short walk that fits one descending segment
  therefore suffices to use the existing ordered merge with a stage-local cap.
\<close>

theorem stage_merge_returns:
  assumes R: "restricted E c" and lower: "\<forall>(u,v)\<in>E. -2 \<le> c u v"
    and P: "finite P" "call_inv E c P d" and A: "A \<subseteq> P" "A \<noteq> {}"
    and d: "1 \<le> d" and width: "1 \<le> t"
    and cov: "covers A cs"
    and padded: "\<And>Q. Correctness.walk E Q \<Longrightarrow> set Q \<subseteq> A \<Longrightarrow> posc c Q < t \<Longrightarrow> segment cs Q"
    and cap: "2*d \<le> B*t"
    and run: "rounds E c A cs (min B (card A)) labels after_closure"
  shows "\<forall>v\<in>A. labels (min B (card A)) v = after_closure (min B (card A) - 1) v"
proof -
  have bc: "breaks_cost E c A cs t" using padded unfolding breaks_cost_def by fastforce
  have fin: "finite A" using P(1) A(1) by (rule finite_subset[rotated])
  have inv: "call_inv E c A d" by (rule call_inv_mono[OF P(2) A(1) P(1) order_refl])
  have B: "1 \<le> B" using cap d by (cases B) auto
  show ?thesis by (rule merge_returns[OF R lower fin A(2) inv d cov bc width cap B run])
qed

text \<open>The scalar accounting applies to the actual recursion tree: repeated
  or overlapping children are separate occurrences in its list. If a constructor
  pays each call from the decrease of its potential, the remaining credits at
  the root bound the whole scale. The constructor must establish this local
  inequality, including its unsuccessful attempts and the work at leaves.\<close>

theorem staged_scale_work:
  fixes work potential :: "'v call \<Rightarrow> real"
  assumes local: "\<And>s. s \<in> subtrees tree \<Longrightarrow>
    work s + (\<Sum>c\<leftarrow>children s. rate * potential c) \<le> rate * potential s"
    and root: "potential tree \<le> M*L" and rate: "rate = K*L" "0 \<le> rate"
  shows "tsum work tree \<le> K*M*L^2"
proof -
  have telescope: "tsum work t \<le> rate * potential t" if "subtrees t \<subseteq> subtrees tree" for t
    using that
  proof (induction t)
    case (Call P d cs)
    have bound: "tsum work c \<le> rate * potential c" if "c\<in>set cs" for c
    proof -
      have "subtrees c \<subseteq> subtrees (Call P d cs)" by (rule subtrees_child) (use that in simp)
      then show ?thesis using Call that by blast
    qed
    have "sum_list (map (tsum work) cs) \<le> (\<Sum>c\<leftarrow>cs. rate * potential c)"
      by (rule sum_list_mono[OF bound])
    moreover have "Call P d cs \<in> subtrees tree" using Call.prems subtrees_self by blast
    ultimately show ?case using local[of "Call P d cs"] by (simp add: tsum.simps)
  qed
  have "tsum work tree \<le> rate * potential tree" by (intro telescope) simp
  also have "\<dots> \<le> rate * (M*L)" by (rule mult_left_mono[OF root rate(2)])
  finally show ?thesis by (simp add: rate power2_eq_square algebra_simps)
qed

end
