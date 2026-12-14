section \<open>Ordering the pieces of a local side\<close>
theory Side_RAM
  imports Local_Output_W Thin_Records_W
    "Mikan_Merge.Bucket_W"
begin

hide_const (open) Correctness.cost

text \<open>Records arrive sorted by distance. To recover vertex order for
  all subsets at once, put the index of each subset into the buckets
  of its vertices. A single pass over the region then distributes the
  vertices to all the subsets that contain them.\<close>

subsection \<open>Sorting many subsets of a sorted list at once\<close>

lemma fold_upd_length: "length (fold (\<lambda>v a. a[v := f v a]) l a) = length a"
  by (induction l arbitrary: a) simp_all

lemma fold_push:
  "distinct l \<Longrightarrow> set l \<subseteq> {..<length a} \<Longrightarrow> length (fold (\<lambda>v a. a[v := x # a ! v]) l a) = length a \<and>
    (\<forall>u<length a. fold (\<lambda>v a. a[v := x # a ! v]) l a ! u = (if u \<in> set l then x # a ! u else a ! u))"
proof (induction l arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons v l)
  have v: "v < length a" "v \<notin> set l" "distinct l" using Cons.prems by auto
  have l: "set l \<subseteq> {..<length (a[v := x # a ! v])}" using Cons.prems by auto
  note IH = Cons.IH[OF v(3) l]
  have "fold (\<lambda>v a. a[v := x # a ! v]) (v # l) a ! u = (if u \<in> set (v # l) then x # a ! u else a ! u)"
    if u: "u < length a" for u
    using IH u v(1,2) by (cases "u = v") simp_all
  then show ?case using IH by simp
qed

fun dist_mk :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "dist_mk j [] bk = bk"
| "dist_mk j (l # Ls) bk = fold (\<lambda>v a. a[v := j # a ! v]) l (dist_mk (Suc j) Ls bk)"

lemma dist_mk_length: "length (dist_mk j Ls bk) = length bk"
  by (induction Ls arbitrary: j) (simp_all add: fold_upd_length)

lemma dist_mk_spec:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" and v: "v < length bk"
  shows "dist_mk j Ls bk ! v = map (\<lambda>i. j + i) (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls]) @ bk ! v"
using assms(1) proof (induction Ls arbitrary: j)
  case Nil then show ?case by simp
next
  case (Cons l Ls)
  have p: "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" "distinct l" "set l \<subseteq> {..<length bk}"
    using Cons.prems by auto
  note IH = Cons.IH[OF p(1), of "Suc j"]
  let ?b = "dist_mk (Suc j) Ls bk"
  have l: "set l \<subseteq> {..<length ?b}" using p(3) by (simp add: dist_mk_length)
  have F: "fold (\<lambda>v a. a[v := j # a ! v]) l ?b ! v = (if v \<in> set l then j # ?b ! v else ?b ! v)"
    using fold_push[OF p(2) l, of j] v by (simp add: dist_mk_length)
  have up: "[0..<Suc (length Ls)] = 0 # map Suc [0..<length Ls]" by (simp add: upt_conv_Cons map_Suc_upt)
  have fm: "filter (\<lambda>i. v \<in> set ((l # Ls) ! i)) (map Suc [0..<length Ls]) =
      map Suc (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls])"
    by (simp add: filter_map comp_def)
  have mm: "map (\<lambda>i. j + i) (map Suc xs) = map (\<lambda>i. Suc j + i) xs" for xs :: "nat list" by simp
  show ?case unfolding dist_mk.simps F IH length_Cons up
    by (cases "v \<in> set l") (simp_all only: filter.simps nth_Cons_0 fm mm if_True if_False list.map append_Cons, simp_all)
qed

lemma count_in:
  assumes "distinct Ps" "distinct l" "set l \<subseteq> set Ps"
  shows "sum_list (map (\<lambda>v. if v \<in> set l then 1 else 0) Ps) = (length l :: nat)"
proof -
  have "sum_list (map (\<lambda>v. if v \<in> set l then 1 else 0) Ps) = (\<Sum>v\<in>set Ps. if v \<in> set l then 1 else (0::nat))"
    by (rule sum_list_distinct_conv_sum_set[OF assms(1)])
  also have "\<dots> = card {v \<in> set Ps. v \<in> set l}"
    using sum.inter_filter[of "set Ps" "\<lambda>_. 1::nat" "\<lambda>v. v \<in> set l"] by simp
  also have "{v \<in> set Ps. v \<in> set l} = set l" using assms(3) by blast
  finally show ?thesis using distinct_card[OF assms(2)] by simp
qed

lemma dist_mk_sum:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> set Ps" "distinct Ps" "set Ps \<subseteq> {..<length bk}"
  shows "sum_list (map (\<lambda>v. length (dist_mk j Ls bk ! v)) Ps) =
    sum_list (map (\<lambda>v. length (bk ! v)) Ps) + sum_list (map length Ls)"
using assms(1) proof (induction Ls arbitrary: j)
  case Nil then show ?case by simp
next
  case (Cons l Ls)
  have p: "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> set Ps" "distinct l" "set l \<subseteq> set Ps" using Cons.prems by auto
  note IH = Cons.IH[OF p(1), of "Suc j"]
  let ?b = "dist_mk (Suc j) Ls bk"
  have l: "set l \<subseteq> {..<length ?b}" using p(3) assms(3) by (auto simp: dist_mk_length)
  have e: "map (\<lambda>v. length (dist_mk j (l # Ls) bk ! v)) Ps = map (\<lambda>v. (if v \<in> set l then 1 else 0) + length (?b ! v)) Ps"
  proof (rule map_cong[OF refl])
    fix v assume "v \<in> set Ps"
    then have "v < length ?b" using assms(3) by (auto simp: dist_mk_length)
    then show "length (dist_mk j (l # Ls) bk ! v) = (if v \<in> set l then 1 else 0) + length (?b ! v)"
      using fold_push[OF p(2) l, of j] by (cases "v \<in> set l") simp_all
  qed
  show ?case unfolding e sum_list_addf count_in[OF assms(2) p(2,3)] IH by simp
qed

definition dist_out :: "nat list list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "dist_out bk Ps out = fold (\<lambda>v a. fold (\<lambda>j a. a[j := v # a ! j]) (bk ! v) a) (rev Ps) out"

lemma dist_out_spec:
  assumes "\<forall>v \<in> set Ps. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length out}"
  shows "length (dist_out bk Ps out) = length out \<and>
    (\<forall>j<length out. dist_out bk Ps out ! j = filter (\<lambda>v. j \<in> set (bk ! v)) Ps @ out ! j)"
using assms proof (induction Ps)
  case Nil then show ?case by (simp add: dist_out_def)
next
  case (Cons x xs)
  have p: "\<forall>v \<in> set xs. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length out}" "distinct (bk ! x)"
    "set (bk ! x) \<subseteq> {..<length out}" using Cons.prems by auto
  note IH = Cons.IH[OF p(1)]
  have e: "dist_out bk (x # xs) out = fold (\<lambda>j a. a[j := x # a ! j]) (bk ! x) (dist_out bk xs out)"
    by (simp add: dist_out_def)
  have l: "set (bk ! x) \<subseteq> {..<length (dist_out bk xs out)}" using IH p(3) by simp
  note F = fold_push[OF p(2) l, of x]
  show ?case unfolding e using F IH by auto
qed

text \<open>The passes push one cell at a time. A push only grows the array's largest number, so
  every intermediate array is bounded by the result. The emptying pass stores arrays bounded
  by its input, which it observes first.\<close>

lemma mag_push_ge: "mag (a :: 'a::mag list list) \<le> mag (a[v := x # a ! v])"
proof (cases "v < length a")
  case v: True
  let ?b = "a[v := x # a ! v]"
  have "mag (a ! i) \<le> mag ?b" if i: "i < length a" for i
  proof -
    have m: "?b ! i \<in> set ?b" using i by (intro nth_mem) simp
    have "mag (a ! i) \<le> mag (?b ! i)"
    proof (cases "i = v")
      case True then show ?thesis using v by simp
    next
      case False then show ?thesis by simp
    qed
    then show ?thesis using mag_list_elem[OF m] by (rule le_trans)
  qed
  then show ?thesis unfolding mag_list_le[of a] all_set_conv_all_nth by blast
qed simp

lemma mag_fold_push_ge: "mag (a :: 'a::mag list list) \<le> mag (fold (\<lambda>v a. a[v := x # a ! v]) l a)"
proof (induction l arbitrary: a)
  case (Cons v l)
  show ?case using le_trans[OF mag_push_ge Cons.IH] by simp
qed simp

lemma fmid_push: "fmid (\<lambda>v a. a[v := x # a ! v]) l (a :: 'a::mag list list) \<le> mag (fold (\<lambda>v a. a[v := x # a ! v]) l a)"
proof (induction l arbitrary: a)
  case (Cons v l)
  show ?case using Cons.IH[of "a[v := x # a ! v]"] mag_fold_push_ge[of "a[v := x # a ! v]" x l] by simp
qed simp

fun tdmk :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tdmk j [] bk = step 1 bk"
| "tdmk j (l # Ls) bk = do { b \<leftarrow> tdmk (Suc j) Ls bk; _ \<leftarrow> step 1 (); tfoldl 4 (\<lambda>v a. a[v := j # a ! v]) l b }"

lemma tdmk_eq: "tdmk j Ls bk = step (4 * sum_list (map length Ls) + 2 * length Ls + 1) (dist_mk j Ls bk)"
proof (induction Ls arbitrary: j)
  case Nil then show ?case by simp
next
  case (Cons l Ls)
  let ?b = "dist_mk (Suc j) Ls bk"
  have g: "mag ?b \<le> mag (fold (\<lambda>v a. a[v := j # a ! v]) l ?b)" by (rule mag_fold_push_ge)
  have f: "fmid (\<lambda>v a. a[v := j # a ! v]) l ?b \<le> mag (fold (\<lambda>v a. a[v := j # a ! v]) l ?b)" by (rule fmid_push)
  show ?case by (rule tick_eqI) (use g f in \<open>simp_all add: Cons.IH tfoldl_parts max.absorb1 max.absorb2\<close>)
qed

lemma dist_out_Cons: "dist_out bk (v # Ps) out = fold (\<lambda>j a. a[j := v # a ! j]) (bk ! v) (dist_out bk Ps out)"
  by (simp add: dist_out_def)

fun tdout :: "nat list list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tdout bk [] out = step 1 out"
| "tdout bk (v # Ps) out = do { ob \<leftarrow> tdout bk Ps out; _ \<leftarrow> step 3 (); tfoldl 4 (\<lambda>j a. a[j := v # a ! j]) (bk ! v) ob }"

lemma tdout_eq: "tdout bk Ps out = step (4 * (length Ps + sum_list (map (\<lambda>v. length (bk ! v)) Ps)) + 1) (dist_out bk Ps out)"
proof (induction Ps)
  case Nil then show ?case by (simp add: dist_out_def)
next
  case (Cons v Ps)
  let ?o = "dist_out bk Ps out"
  have g: "mag ?o \<le> mag (fold (\<lambda>j a. a[j := v # a ! j]) (bk ! v) ?o)" by (rule mag_fold_push_ge)
  have f: "fmid (\<lambda>j a. a[j := v # a ! j]) (bk ! v) ?o \<le> mag (fold (\<lambda>j a. a[j := v # a ! j]) (bk ! v) ?o)"
    by (rule fmid_push)
  show ?case
    by (rule tick_eqI) (use g f in \<open>simp_all add: Cons.IH tfoldl_parts dist_out_Cons max.absorb1 max.absorb2\<close>)
qed

definition tclear :: "nat list \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tclear Ps bk = do { _ \<leftarrow> step 0 bk; tfoldl 2 (\<lambda>v a. a[v := []]) Ps bk }"

lemma tclear_eq: "tclear Ps bk = do { _ \<leftarrow> step 0 bk; step (2 * length Ps + 1) (fold (\<lambda>v a. a[v := []]) Ps bk) }"
proof -
  have "fmid (\<lambda>v a. a[v := []]) Ps bk \<le> max (mag bk) (mag (fold (\<lambda>v a. a[v := []]) Ps bk))"
    using fmid_update[of "[]" Ps bk] by (simp add: le_max_iff_disj)
  then show ?thesis unfolding tclear_def by (rule tfoldl_obs)
qed

definition distribute :: "nat list \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> (nat list list \<times> nat list list) tick" where
  distribute_flat: "distribute Ps Ls bk = do {
     bk1 \<leftarrow> tdmk 0 Ls bk;
     o0 \<leftarrow> step (length Ls + 1) (replicate (length Ls) []);
     out \<leftarrow> tdout bk1 Ps o0;
     bk2 \<leftarrow> tclear Ps bk1;
     tret (out, bk2) }"

text \<open>The same program with each pass as the single step that charges it; the observation of
  the emptying pass repeats a number the first pass stored.\<close>

lemma distribute_def: "distribute Ps Ls bk = do {
     bk1 \<leftarrow> step (4 * sum_list (map length Ls) + 2 * length Ls + 1) (dist_mk 0 Ls bk);
     o0 \<leftarrow> step (length Ls + 1) (replicate (length Ls) []);
     out \<leftarrow> step (4 * (length Ps + sum_list (map (\<lambda>v. length (bk1 ! v)) Ps)) + 1) (dist_out bk1 Ps o0);
     bk2 \<leftarrow> step (2 * length Ps + 1) (fold (\<lambda>v a. a[v := []]) Ps bk1);
     tret (out, bk2) }"
  unfolding distribute_flat tdmk_eq tdout_eq tclear_eq
  by (rule tick_eqI) (simp_all add: max.left_commute max.commute)

definition emptied :: "nat \<Rightarrow> nat list list \<Rightarrow> bool" where
  "emptied n bk \<longleftrightarrow> length bk = n \<and> (\<forall>v<n. bk ! v = [])"

theorem distribute_spec:
  assumes bk: "emptied n bk" and Ps: "distinct Ps" "set Ps \<subseteq> {..<n}"
    and Ls: "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> set Ps"
  shows "fst (tval (distribute Ps Ls bk)) = map (\<lambda>l. filter (\<lambda>v. v \<in> set l) Ps) Ls"
    "emptied n (snd (tval (distribute Ps Ls bk)))"
    "ttime (distribute Ps Ls bk) \<le> 8 * (length Ps + sum_list (map length Ls) + length Ls) + 4"
proof -
  have b0: "length bk = n" "\<forall>v<n. bk ! v = []" using bk by (simp_all add: emptied_def)
  have Ln: "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" using Ls Ps(2) b0(1) by blast
  let ?b = "dist_mk 0 Ls bk"
  have bv: "?b ! v = filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls]" if "v < n" for v
    using dist_mk_spec[OF Ln, of v 0] b0 that by simp
  let ?o0 = "replicate (length Ls) [] :: nat list list"
  have pre: "\<forall>v \<in> set Ps. distinct (?b ! v) \<and> set (?b ! v) \<subseteq> {..<length ?o0}"
    using bv Ps(2) by auto
  note O = dist_out_spec[OF pre]
  have out: "dist_out ?b Ps ?o0 = map (\<lambda>l. filter (\<lambda>v. v \<in> set l) Ps) Ls"
  proof (rule nth_equalityI)
    show "length (dist_out ?b Ps ?o0) = length (map (\<lambda>l. filter (\<lambda>v. v \<in> set l) Ps) Ls)" using O by simp
    fix j assume j: "j < length (dist_out ?b Ps ?o0)"
    then have jl: "j < length Ls" using O by simp
    have "filter (\<lambda>v. j \<in> set (?b ! v)) Ps = filter (\<lambda>v. v \<in> set (Ls ! j)) Ps"
      by (rule filter_cong[OF refl]) (use bv Ps(2) jl in auto)
    then show "dist_out ?b Ps ?o0 ! j = map (\<lambda>l. filter (\<lambda>v. v \<in> set l) Ps) Ls ! j" using O jl by simp
  qed
  have v: "tval (distribute Ps Ls bk) = (dist_out ?b Ps ?o0, fold (\<lambda>v a. a[v := []]) Ps ?b)"
    by (simp add: distribute_def)
  show "fst (tval (distribute Ps Ls bk)) = map (\<lambda>l. filter (\<lambda>v. v \<in> set l) Ps) Ls" unfolding v out by simp
  have lb: "length ?b = n" using b0(1) by (simp add: dist_mk_length)
  note M = fold_mark[OF lb Ps(2), of "[]"]
  have z: "?b ! u = []" if "u < n" "u \<notin> set Ps" for u
    unfolding bv[OF that(1)] using Ls that(2) by (auto simp: filter_empty_conv dest!: nth_mem)
  show "emptied n (snd (tval (distribute Ps Ls bk)))" unfolding v emptied_def snd_conv using M z by auto
  have s0: "sum_list (map (\<lambda>v. length (bk ! v)) Ps) = 0"
    using b0(2) Ps(2) by (simp add: sum_list_eq_0_iff) blast
  have s: "sum_list (map (\<lambda>v. length (?b ! v)) Ps) = sum_list (map length Ls)"
    using dist_mk_sum[OF Ls Ps(1), of bk 0] Ps(2) b0(1) s0 by simp
  show "ttime (distribute Ps Ls bk) \<le> 8 * (length Ps + sum_list (map length Ls) + length Ls) + 4"
    by (simp add: distribute_def s)
qed

subsection \<open>The cuts of a side as lists\<close>

fun cA :: "rtrial \<Rightarrow> nat list" where
  "cA RTHeavy = []" | "cA (RTCut out ps a b c1 c2) = map snd (take a ps)"
fun cB :: "rtrial \<Rightarrow> nat list" where
  "cB RTHeavy = []" | "cB (RTCut out ps a b c1 c2) = map snd (take b ps)"
fun cZ :: "rtrial \<Rightarrow> nat list" where
  "cZ RTHeavy = []" | "cZ (RTCut out ps a b c1 c2) = map snd (drop c1 (take c2 ps))"

definition cut3 :: "rtrial \<Rightarrow> nat list list" where "cut3 z = [cA z, cB z, cZ z]"

fun trip :: "'a list \<Rightarrow> ('a \<times> 'a \<times> 'a) list" where
  "trip (x # y # z # xs) = (x, y, z) # trip xs"
| "trip _ = []"

lemma trip_map3: "trip (concat (map (\<lambda>z. [f z, g z, h z]) zs)) = map (\<lambda>z. (f z, g z, h z)) zs"
  by (induction zs) simp_all

lemma set_drop_take:
  assumes "distinct xs"
  shows "set (drop c1 (take c2 xs)) = set (take c2 xs) - set (take c1 xs)"
proof (cases "c1 \<le> c2")
  case True
  have e: "take c2 xs = take c1 xs @ drop c1 (take c2 xs)"
    using append_take_drop_id[of c1 "take c2 xs"] True by (simp add: min_def)
  have "distinct (take c2 xs)" using assms by simp
  then have dj: "set (take c1 xs) \<inter> set (drop c1 (take c2 xs)) = {}" using e by (metis distinct_append)
  have u: "set (take c2 xs) = set (take c1 xs) \<union> set (drop c1 (take c2 xs))" by (subst e) simp
  show ?thesis using u dj by blast
next
  case False
  then have "drop c1 (take c2 xs) = []" by simp
  moreover have "set (take c2 xs) \<subseteq> set (take c1 xs)" by (rule set_take_subset_set_take) (use False in simp)
  ultimately show ?thesis by (metis Diff_eq_empty_iff empty_set)
qed

lemma cut3_good:
  assumes "rgood P z"
  shows "\<forall>l \<in> set (cut3 z). distinct l \<and> set l \<subseteq> P"
    "rcut z = (set (cA z), set (cB z), set (cZ z))"
    "sum_list (map length (cut3 z)) \<le> 3 * rsize z"
proof -
  obtain out ps a b c1 c2 where z: "z = RTCut out ps a b c1 c2" using assms by (cases z) (auto simp: rgood_def)
  have g: "distinct (map snd ps)" "set (map snd ps) \<subseteq> P" using assms z by (simp_all add: rgood_def)
  have t: "map snd (take n ps) = take n (map snd ps)" "map snd (drop n (take n' ps)) = drop n (take n' (map snd ps))"
    for n n' by (simp_all add: take_map drop_map)
  have st: "set (take n (map snd ps)) \<subseteq> P" "set (drop n (take n' (map snd ps))) \<subseteq> P" for n n'
    using g(2) set_take_subset[of n "map snd ps"] set_drop_subset[of n "take n' (map snd ps)"]
      set_take_subset[of n' "map snd ps"] by blast+
  show "\<forall>l \<in> set (cut3 z). distinct l \<and> set l \<subseteq> P" unfolding z cut3_def using g(1) st by (simp add: t)
  show "rcut z = (set (cA z), set (cB z), set (cZ z))"
    unfolding z using set_drop_take[OF g(1)] by (simp add: rslice_def t)
  show "sum_list (map length (cut3 z)) \<le> 3 * rsize z" unfolding z cut3_def by simp
qed

fun rkids :: "bool \<Rightarrow> ('a \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "rkids True xs R = map (fst \<circ> snd) xs @ [R]"
| "rkids False xs R = R # rev (map (fst \<circ> snd) xs)"

lemma cut_sum: "\<forall>z \<in> set zs. rgood P z \<Longrightarrow> sum_list (map length (concat (map cut3 zs))) \<le> 3 * sum_list (map rsize zs)"
proof (induction zs)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  have "rgood P z" using Cons.prems by simp
  then have "sum_list (map length (cut3 z)) \<le> 3 * rsize z" by (rule cut3_good(3))
  then show ?case using Cons by simp
qed

text \<open>The lists of a side, built by recursions with flat steps whose counts are the charges.
  The cuts take two steps per vertex and four per cut. The kids and outer pieces take four
  steps per cut; the lists of a side placed before the center are reversed, built by
  appending at the end. Each intermediate value is part of the result.\<close>

function tsnds :: "helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list tick" where
  "tsnds ps i n = (if i < n \<and> i < length ps then do { r \<leftarrow> tsnds ps (Suc i) n; step 2 (snd (ps ! i) # r) }
     else step 1 [])"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(ps, i, n). n - i)") auto

declare tsnds.simps [simp del]

fun tcut3 :: "rtrial \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tcut3 RTHeavy r = step 4 ([] # [] # [] # r)"
| "tcut3 (RTCut out ps a b c1 c2) r = do {
     l1 \<leftarrow> tsnds ps 0 a; l2 \<leftarrow> tsnds ps 0 b; l3 \<leftarrow> tsnds ps c1 c2; step 1 (l1 # l2 # l3 # r) }"

fun tkids :: "bool \<Rightarrow> ('a::mag \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> 'b::mag \<Rightarrow> ('a \<times> 'b) list tick" where
  "tkids sd [] R e = step 4 [(R, e)]"
| "tkids sd (x # xs) R e = do { r \<leftarrow> tkids sd xs R e;
     step 4 (if sd then (fst (snd x), e) # r else r @ [(fst (snd x), e)]) }"

end
