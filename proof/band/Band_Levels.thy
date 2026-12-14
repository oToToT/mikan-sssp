section \<open>Two levels of merging\<close>
theory Band_Levels
  imports Band_Cover "Mikan_Scaling_Model.Staged_Merge"
begin

text \<open>
  The children of a call are still the padded pieces of the staged decomposition. They are
  solved recursively, and their pads are narrow. The merge then works in two levels.

  \<^item> The union of the bands is merged from the padded pieces cut down to it. This takes many
    rounds, but only on the mass of the bands.
  \<^item> The whole piece is merged from the exact parts of the padded pieces and from the bands.
    The bands are much wider than the pads, so this takes few rounds.
\<close>

subsection \<open>Height along a walk\<close>

lemma rises_walk:
  assumes r: "rises E c P h" and w: "Correctness.walk E Q" "set Q \<subseteq> P"
  shows "h (last Q) \<le> h (hd Q) + int (posc c Q)"
  using w
proof (induction Q rule: induct_list012)
  case 1 then show ?case by (simp add: walk_def)
next
  case (2 x) then show ?case by simp
next
  case (3 x y rest)
  have tail: "h (last (y # rest)) \<le> h y + int (posc c (y # rest))" using 3 by auto
  have "(x, y) \<in> E" "x \<in> P" "y \<in> P" using "3.prems" by auto
  then have xy: "h y \<le> h x + int (nat (c x y))" by (rule risesD[OF r])
  have eq: "last (x # y # rest) = last (y # rest)" by simp
  show ?case unfolding eq posc_simps list.sel using tail xy by linarith
qed

subsection \<open>Padded covers inside a region\<close>

lemma padded_split_inside:
  assumes "padded_split E c t P A B"
  shows "padded_split E c t (P \<inter> U) (A \<inter> U) (B \<inter> U)"
  unfolding padded_split_def
proof (intro conjI allI impI)
  show "A \<inter> U \<union> B \<inter> U = P \<inter> U" using assms by (auto simp: padded_split_def)
  fix Q assume Q: "Correctness.walk E Q \<and> set Q \<subseteq> P \<inter> U \<and> hd Q \<in> A \<inter> U - B \<inter> U
      \<and> last Q \<in> B \<inter> U - A \<inter> U"
  then have "Correctness.walk E Q \<and> set Q \<subseteq> P \<and> hd Q \<in> A - B \<and> last Q \<in> B - A" by auto
  then show "t \<le> posc c Q" using assms unfolding padded_split_def by blast
qed

lemma padded_refinement_inside:
  assumes "padded_refinement E c t P cs"
  shows "padded_refinement E c t (P \<inter> U) (map (\<lambda>S. S \<inter> U) cs)"
  using assms
proof (induction rule: padded_refinement.induct)
  case (leaf E c t P)
  show ?case using padded_refinement.leaf[of E c t "P \<inter> U"] by simp
next
  case (split E c t P A B ls rs)
  show ?case
    using padded_refinement.split[OF padded_split_inside[OF split.hyps(1)] split.IH] by simp
qed

fun leaves :: "'v cuts \<Rightarrow> 'v set list" where
  "leaves (Leaf S) = [S]"
| "leaves (Cut h r lo hi) = leaves lo @ leaves hi"

subsection \<open>Potentials on a part of a piece\<close>

text \<open>
  A potential of a child, restricted to a part of the child, may spread over a range much
  larger than the part. The merge wants every piece to come with values between \<open>-2 k\<close> and
  \<open>0\<close> for a piece of \<open>k\<close> vertices. We sort the part by potential and shrink every gap
  above \<open>2\<close> to \<open>2\<close>. Differences only shrink, so an edge that goes up in potential stays
  feasible. An edge that goes down needs a drop of at most \<open>2\<close>, because costs are at least
  \<open>-2\<close>, and every drop keeps \<open>min 2\<close> of its size.
\<close>

fun squeeze :: "int list \<Rightarrow> int list" where
  "squeeze [] = []"
| "squeeze [x] = [0]"
| "squeeze (x # y # xs) = (hd (squeeze (y # xs)) - min 2 (y - x)) # squeeze (y # xs)"

lemma squeeze_length [simp]: "length (squeeze xs) = length xs"
  by (induction xs rule: squeeze.induct) auto

lemma squeeze_gaps:
  assumes "sorted xs" "i \<le> j" "j < length xs"
  shows "squeeze xs ! j - squeeze xs ! i \<le> xs ! j - xs ! i
    \<and> min 2 (xs ! j - xs ! i) \<le> squeeze xs ! j - squeeze xs ! i"
  using assms
proof (induction xs arbitrary: i j rule: squeeze.induct)
  case 1 then show ?case by simp
next
  case (2 x) then show ?case by simp
next
  case (3 x y xs)
  let ?r = "squeeze (y # xs)"
  let ?g = "min 2 (y - x)"
  have srt: "sorted (y # xs)" and xy: "x \<le> y" using "3.prems"(1) by auto
  have hd: "hd ?r = ?r ! 0" by (rule hd_conv_nth) (simp flip: length_0_conv)
  show ?case
  proof (cases j)
    case 0 then show ?thesis using "3.prems" by simp
  next
    case (Suc k)
    have k: "k < length (y # xs)" using "3.prems"(3) Suc by simp
    show ?thesis
    proof (cases i)
      case 0
      note ih = "3.IH"[OF srt le0 k]
      have up: "y \<le> (y # xs) ! k" using srt k by (cases k) (auto simp: sorted_iff_nth_mono)
      show ?thesis using ih xy up unfolding Suc 0 by (simp add: hd) linarith
    next
      case (Suc l)
      have "l \<le> k" using "3.prems"(2) \<open>j = Suc k\<close> Suc by simp
      from "3.IH"[OF srt this k] show ?thesis unfolding \<open>j = Suc k\<close> Suc by simp
    qed
  qed
qed

lemma squeeze_range:
  assumes "sorted xs" "i < length xs"
  shows "- 2 * int (length xs - 1 - i) \<le> squeeze xs ! i \<and> squeeze xs ! i \<le> 0"
  using assms
proof (induction xs arbitrary: i rule: squeeze.induct)
  case 1 then show ?case by simp
next
  case (2 x) then show ?case by simp
next
  case (3 x y xs)
  let ?r = "squeeze (y # xs)"
  have srt: "sorted (y # xs)" and xy: "x \<le> y" using "3.prems"(1) by auto
  have hd: "hd ?r = ?r ! 0" by (rule hd_conv_nth) (simp flip: length_0_conv)
  show ?case
  proof (cases i)
    case 0
    have "- 2 * int (length (y # xs) - 1 - 0) \<le> ?r ! 0 \<and> ?r ! 0 \<le> 0" by (rule "3.IH"[OF srt]) simp
    then show ?thesis using xy unfolding 0 by (simp add: hd) linarith
  next
    case (Suc k)
    have k: "k < length (y # xs)" using "3.prems"(2) Suc by simp
    from "3.IH"[OF srt k] show ?thesis unfolding Suc by simp
  qed
qed

theorem squeeze_feasible:
  fixes vs :: "'v list" and phi :: "'v \<Rightarrow> int"
  assumes srt: "sorted (map phi vs)"
    and a: "a < length vs" and b: "b < length vs"
    and low: "-2 \<le> c (vs ! a) (vs ! b)"
    and feas: "phi (vs ! b) \<le> phi (vs ! a) + c (vs ! a) (vs ! b)"
  shows "squeeze (map phi vs) ! b \<le> squeeze (map phi vs) ! a + c (vs ! a) (vs ! b)"
proof (cases "a \<le> b")
  case True
  have "squeeze (map phi vs) ! b - squeeze (map phi vs) ! a \<le> map phi vs ! b - map phi vs ! a"
    using squeeze_gaps[OF srt True] b by simp
  then show ?thesis using feas a b by simp
next
  case False
  then have ba: "b \<le> a" by simp
  have "min 2 (map phi vs ! a - map phi vs ! b) \<le> squeeze (map phi vs) ! a - squeeze (map phi vs) ! b"
    using squeeze_gaps[OF srt ba] a by simp
  then show ?thesis using feas low a b by simp
qed

end
