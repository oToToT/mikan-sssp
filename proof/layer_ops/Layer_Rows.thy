section \<open>Marked targets and clipped source rows\<close>
theory Layer_Rows
  imports "Mikan_Transfer_LLVM.Transfer_Cost"
begin

hide_const (open) Correctness.cost

lemma fold_outs_mark:
  "length a = n \<Longrightarrow> \<forall>z\<in>set outs. set (snd z) \<subseteq> {..<n} \<Longrightarrow>
    length (fold (\<lambda>z a. if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a) outs a) = n \<and>
    (\<forall>u<n. fold (\<lambda>z a. if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a) outs a ! u =
       (if \<exists>z\<in>set outs. fst z = None \<and> u \<in> set (snd z) then x else a ! u))"
proof (induction outs arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  let ?a1 = "if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a"
  have A1: "length ?a1 = n \<and> (\<forall>u<n. ?a1 ! u = (if fst z = None \<and> u \<in> set (snd z) then x else a ! u))"
    using fold_mark[of a n "snd z" x] Cons.prems by auto
  have pr: "\<forall>z\<in>set zs. set (snd z) \<subseteq> {..<n}" using Cons.prems(2) by simp
  note IH = Cons.IH[OF conjunct1[OF A1] pr]
  show ?case using IH A1 by auto
qed

primrec tfilt :: "('a::mag \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list tick" where
  "tfilt P [] = step 1 []"
| "tfilt P (x # xs) = do { ys \<leftarrow> tfilt P xs; step 1 (if P x then x # ys else ys) }"

lemma tfilt_eq: "tfilt P xs = step (length xs + 1) (filter P xs)"
proof (induction xs)
  case Nil show ?case by (rule tick_eqI) simp_all
next
  case (Cons x xs)
  show ?case unfolding tfilt.simps Cons.IH by (rule tick_eqI) (simp_all add: max_def)
qed

definition mark_none :: "bool \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> bool list" where
  "mark_none x outs a = fold (\<lambda>z a. if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a) outs a"

text \<open>Marking passes over every target set and writes the cells of those of the inner merge;
  the targets of the inner merge are filtered one source at a time.\<close>

primrec tmark_none :: "bool \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> bool list tick" where
  "tmark_none x [] a = step 1 a"
| "tmark_none x (z # zs) a = do {
     a1 \<leftarrow> tfoldl 1 (\<lambda>v a. if fst z = None then a[v := x] else a) (snd z) a;
     tmark_none x zs a1 }"

lemma fold_if_none: "fold (\<lambda>v a. if b then g v a else a) xs a = (if b then fold g xs a else a)"
  by (induction xs arbitrary: a) auto

lemma tmark_none_eq:
  "tmark_none x outs a = step (sum_list (map (length \<circ> snd) outs) + length outs + 1) (mark_none x outs a)"
proof (induction outs arbitrary: a)
  case Nil show ?case by (rule tick_eqI) (simp_all add: mark_none_def)
next
  case (Cons z zs)
  show ?case unfolding tmark_none.simps Cons.IH
    by (rule tick_eqI) (simp_all add: tfoldl_parts mark_none_def fold_if_none comp_def)
qed

function ttgi :: "(nat list \<times> int list) list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) list tick" where
  "ttgi srcs mb i = (if i < length srcs then do {
       f \<leftarrow> tfilter 1 (\<lambda>v. mb ! v) (fst (srcs ! i));
       ys \<leftarrow> ttgi srcs mb (Suc i);
       step 3 ((i, f) # ys) }
     else step 1 [])"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(srcs, mb, i). length srcs - i)") auto

declare ttgi.simps [simp del]

lemma ttgi_eq: "ttgi srcs mb i = step (2 * sum_list (map (\<lambda>j. length (fst (srcs ! j))) [i..<length srcs]) + 4 * (length srcs - i) + 1)
    (map (\<lambda>j. (j, filter (\<lambda>v. mb ! v) (fst (srcs ! j)))) [i..<length srcs])"
proof (induction "length srcs - i" arbitrary: i)
  case 0 then show ?case by (subst ttgi.simps) (rule tick_eqI; simp)
next
  case (Suc n)
  then have i: "i < length srcs" and n: "length srcs - Suc i = n" "length srcs - i = Suc n" by simp_all
  have u: "[i..<length srcs] = i # [Suc i..<length srcs]" using i by (rule upt_conv_Cons)
  have IH: "ttgi srcs mb (Suc i) = step (2 * sum_list (map (\<lambda>j. length (fst (srcs ! j))) [Suc i..<length srcs]) + 4 * n + 1)
      (map (\<lambda>j. (j, filter (\<lambda>v. mb ! v) (fst (srcs ! j)))) [Suc i..<length srcs])"
    using Suc.hyps(1)[OF n(1)[symmetric]] unfolding n(1) .
  show ?case unfolding n(2) using i
    by (subst ttgi.simps) (rule tick_eqI; simp add: u IH tfilter_eq max_def)
qed
definition none_union :: "(nat option \<times> nat list) list \<Rightarrow> nat set" where
  "none_union outs = \<Union>(set (map (set \<circ> snd) (filter (\<lambda>z. fst z = None) outs)))"

lemma mark_none_true:
  assumes "length a = N" "\<forall>v<N. \<not> a ! v" "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "length (mark_none True outs a) = N" "\<And>v. v < N \<Longrightarrow> mark_none True outs a ! v = (v \<in> none_union outs)"
proof -
  note F = fold_outs_mark[OF assms(1,3), of True, folded mark_none_def]
  show "length (mark_none True outs a) = N" using F by blast
  fix v assume "v < N"
  then show "mark_none True outs a ! v = (v \<in> none_union outs)" using F assms(2) by (auto simp: none_union_def)
qed

lemma mark_none_false:
  assumes "length a = N" "\<And>v. v < N \<Longrightarrow> a ! v = (v \<in> none_union outs)" "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "mark_none False outs a = replicate N False"
proof -
  note F = fold_outs_mark[OF assms(1,3), of False, folded mark_none_def]
  show ?thesis
  proof (rule nth_equalityI)
    show "length (mark_none False outs a) = length (replicate N False)" using F by simp
    fix v assume "v < length (mark_none False outs a)"
    then have v: "v < N" using F by simp
    show "mark_none False outs a ! v = replicate N False ! v" using F v assms(2)[OF v] by (auto simp: none_union_def)
  qed
qed

end
