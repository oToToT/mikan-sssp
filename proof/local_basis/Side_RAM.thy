section \<open>Ordering the pieces of a local side\<close>
theory Side_RAM
  imports "Mikan_Local_Layout.Local_Output_W" "Mikan_Batch_Gridheavy.Thin_Records_W"
    "Mikan_Merge_LLVM.Bucket_W"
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

fun outsT :: "nat \<Rightarrow> ('a \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> (nat option \<times> 'a) list" where
  "outsT i [] R = [(Some i, R)]"
| "outsT i (x # xs) R = (Some i, fst x) # (None, snd (snd x)) # outsT (Suc i) xs R"

fun outsF :: "nat \<Rightarrow> ('a \<times> 'a \<times> 'a) list \<Rightarrow> (nat option \<times> 'a) list" where
  "outsF i [] = []"
| "outsF i (x # xs) = (None, snd (snd x)) # (Some i, fst x) # outsF (Suc i) xs"

definition routs :: "bool \<Rightarrow> ('a \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> (nat option \<times> 'a) list" where
  "routs sd xs R = (if sd then outsT 0 xs R else (Some 0, R) # outsF 1 (rev xs))"

lemma side_kids_r: "side_kids sd xs R = rkids sd xs R"
  by (cases sd) simp_all

lemma outsT_side: "outsT i xs R = map (\<lambda>(q, X). (map_option (\<lambda>k. i + k) q, X)) (side_outs True xs R)"
proof (induction xs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case using Cons.IH[of "Suc i"] by (simp add: case_prod_unfold option.map_comp comp_def)
qed

lemma outsF_snoc: "outsF i (xs @ [x]) = outsF i xs @ [(None, snd (snd x)), (Some (i + length xs), fst x)]"
  by (induction xs arbitrary: i) simp_all

lemma outsF_side: "side_outs False xs R = (Some 0, R) # outsF 1 (rev xs)"
  by (induction xs) (simp_all add: outsF_snoc)

lemma side_outs_r: "side_outs sd xs R = routs sd xs R"
proof (cases sd)
  case True
  then show ?thesis using outsT_side[of 0 xs R] by (simp add: routs_def option.map_ident)
qed (simp add: routs_def outsF_side)

abbreviation "map3 f \<equiv> map (\<lambda>(a, b, c). (f a, f b, f c))"

lemma rkids_nat: "map f (rkids sd xs R) = rkids sd (map3 f xs) (f R)"
  by (cases sd) (simp_all add: rev_map comp_def case_prod_unfold)

lemma outsT_nat: "map (\<lambda>(q, l). (q, f l)) (outsT i xs R) = outsT i (map3 f xs) (f R)"
  by (induction xs arbitrary: i) (simp_all add: case_prod_unfold)

lemma outsF_nat: "map (\<lambda>(q, l). (q, f l)) (outsF i xs) = outsF i (map3 f xs)"
  by (induction xs arbitrary: i) (simp_all add: case_prod_unfold)

lemma routs_nat: "map (\<lambda>(q, l). (q, f l)) (routs sd xs R) = routs sd (map3 f xs) (f R)"
  by (simp add: routs_def outsT_nat outsF_nat rev_map)

lemma rkids_all: "Q R \<Longrightarrow> \<forall>x \<in> set xs. Q (fst x) \<and> Q (fst (snd x)) \<and> Q (snd (snd x)) \<Longrightarrow> \<forall>l \<in> set (rkids sd xs R). Q l"
  by (cases sd) auto

lemma outsT_all: "Q R \<Longrightarrow> \<forall>x \<in> set xs. Q (fst x) \<and> Q (fst (snd x)) \<and> Q (snd (snd x)) \<Longrightarrow> \<forall>z \<in> set (outsT i xs R). Q (snd z)"
  by (induction xs arbitrary: i) auto

lemma outsF_all: "\<forall>x \<in> set xs. Q (fst x) \<and> Q (fst (snd x)) \<and> Q (snd (snd x)) \<Longrightarrow> \<forall>z \<in> set (outsF i xs). Q (snd z)"
  by (induction xs arbitrary: i) auto

lemma routs_all: "Q R \<Longrightarrow> \<forall>x \<in> set xs. Q (fst x) \<and> Q (fst (snd x)) \<and> Q (snd (snd x)) \<Longrightarrow> \<forall>z \<in> set (routs sd xs R). Q (snd z)"
  unfolding routs_def using outsT_all[of Q R xs] outsF_all[of "rev xs" Q] by auto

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

lemma tsnds_eq: "tsnds ps i n = step (2 * length (drop i (take n ps)) + 1) (map snd (drop i (take n ps)))"
proof (induction "n - i" arbitrary: i)
  case 0 then show ?case by (subst tsnds.simps) (simp add: drop_take)
next
  case (Suc k)
  show ?case
  proof (cases "i < length ps")
    case True
    have i: "i < n" using Suc.hyps(2) by simp
    have dr: "drop i (take n ps) = ps ! i # drop (Suc i) (take n ps)"
      using Cons_nth_drop_Suc[of i "take n ps"] True i by simp
    have IH: "tsnds ps (Suc i) n = step (2 * length (drop (Suc i) (take n ps)) + 1) (map snd (drop (Suc i) (take n ps)))"
      using Suc.hyps(1)[of "Suc i"] Suc.hyps(2) by simp
    show ?thesis using True i
      by (subst tsnds.simps) (rule tick_eqI; simp add: dr IH max.left_commute max.commute)
  next
    case False then show ?thesis by (subst tsnds.simps) (simp add: drop_take)
  qed
qed

fun tcut3 :: "rtrial \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tcut3 RTHeavy r = step 4 ([] # [] # [] # r)"
| "tcut3 (RTCut out ps a b c1 c2) r = do {
     l1 \<leftarrow> tsnds ps 0 a; l2 \<leftarrow> tsnds ps 0 b; l3 \<leftarrow> tsnds ps c1 c2; step 1 (l1 # l2 # l3 # r) }"

lemma tcut3_eq: "tcut3 z r = step (2 * sum_list (map length (cut3 z)) + 4) (cut3 z @ r)"
  by (cases z) (rule tick_eqI; simp add: tsnds_eq cut3_def max.left_commute max.commute)+

primrec tcuts :: "rtrial list \<Rightarrow> nat list list tick" where
  "tcuts [] = step 1 []"
| "tcuts (z # zs) = do { r \<leftarrow> tcuts zs; tcut3 z r }"

lemma tcuts_eq: "tcuts zs = step (2 * sum_list (map length (concat (map cut3 zs))) + 4 * length zs + 1) (concat (map cut3 zs))"
  by (induction zs) (rule tick_eqI; simp add: tcut3_eq max.left_commute max.commute)+

fun ttrip :: "'a::mag list \<Rightarrow> ('a \<times> 'a \<times> 'a) list tick" where
  "ttrip (x # y # z # xs) = do { r \<leftarrow> ttrip xs; step 3 ((x, y, z) # r) }"
| "ttrip [x, y] = step 3 []"
| "ttrip [x] = step 2 []"
| "ttrip [] = step 1 []"

lemma ttrip_eq: "ttrip xs = step (length xs + 1) (trip xs)"
  by (induction xs rule: ttrip.induct) (rule tick_eqI; simp add: max.left_commute max.commute)+

fun tkids :: "bool \<Rightarrow> ('a::mag \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> 'b::mag \<Rightarrow> ('a \<times> 'b) list tick" where
  "tkids sd [] R e = step 4 [(R, e)]"
| "tkids sd (x # xs) R e = do { r \<leftarrow> tkids sd xs R e;
     step 4 (if sd then (fst (snd x), e) # r else r @ [(fst (snd x), e)]) }"

lemma tkids_eq: "tkids sd xs R e = step (4 * length xs + 4) (map (\<lambda>l. (l, e)) (rkids sd xs R))"
  by (induction xs) (cases sd; rule tick_eqI; simp add: max.left_commute max.commute)+

fun toutT :: "nat \<Rightarrow> ('a::mag \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> (nat option \<times> 'a) list tick" where
  "toutT i [] R = step 4 [(Some i, R)]"
| "toutT i (x # xs) R = do { r \<leftarrow> toutT (Suc i) xs R; step 4 ((Some i, fst x) # (None, snd (snd x)) # r) }"

fun toutF :: "('a::mag \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> (nat option \<times> 'a) list tick" where
  "toutF [] R = step 4 [(Some 0, R)]"
| "toutF (x # xs) R = do { r \<leftarrow> toutF xs R; step 4 ((r @ [(None, snd (snd x))]) @ [(Some (1 + length xs), fst x)]) }"

definition touts :: "bool \<Rightarrow> ('a::mag \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> (nat option \<times> 'a) list tick" where
  "touts sd xs R = (if sd then toutT 0 xs R else toutF xs R)"

lemma toutT_eq: "toutT i xs R = step (4 * length xs + 4) (outsT i xs R)"
  by (induction xs arbitrary: i) (rule tick_eqI; simp add: max.left_commute max.commute)+

lemma toutF_eq: "toutF xs R = step (4 * length xs + 4) ((Some 0, R) # outsF 1 (rev xs))"
  by (induction xs) (rule tick_eqI; simp add: outsF_snoc max.left_commute max.commute)+

lemma touts_eq: "touts sd xs R = step (4 * length xs + 4) (routs sd xs R)"
  by (simp add: touts_def routs_def toutT_eq toutF_eq)

text \<open>The set of the rest: a filter of the piece on a side, else padding for the same count.\<close>


context band_ram
begin

definition rside :: "nat list \<Rightarrow> bool \<Rightarrow> rtrial list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> (rnode \<times> nat list list) tick" where
  rside_band: "rside Ps sd zs R bk = do {
     Ls \<leftarrow> tcuts zs;
     dd \<leftarrow> distribute Ps Ls bk;
     xr \<leftarrow> ttrip (fst dd);
     ks \<leftarrow> tkids sd xr R d;
     os \<leftarrow> touts sd xr R;
     nd \<leftarrow> step 6 (RNode Ps ks cap_skin (128 * cap_shells) os cap_peel (512 * Gr.N0));
     tret (nd, snd dd) }"

lemmas rside_band_def = rside_band[unfolded tcuts_eq ttrip_eq tkids_eq touts_eq]

lemma rside_spec:
  fixes sd :: bool and bk0 :: "nat list list"
  assumes Ps: "sorted_wrt (<) Ps" "set Ps = P" "P \<subseteq> {..<N}" and zs: "\<forall>z \<in> set zs. rgood P z"
    and R: "sorted_wrt (<) R" "set R \<subseteq> P" and bk: "emptied N (bk0)"
  defines "x \<equiv> rside Ps sd zs R bk0"
  shows "nabs (fst (tval x)) = Band_Node P (map (\<lambda>B. (B, d)) (side_kids sd (map rcut zs) (set R)))
      (Suc (D div cap_shells)) (128 * cap_shells) (side_outs sd (map rcut zs) (set R)) cap_peel (512 * Gr.N0)"
    "nsorted (fst (tval x))"
    "emptied N (snd (tval x))"
    "ttime x \<le> 8 * length Ps + 30 * sum_list (map rsize zs) + 40 * length zs + 20"
proof -
  let ?Ls = "concat (map cut3 zs)"
  have dP: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have PN: "set Ps \<subseteq> {..<N}" using Ps(2,3) by simp
  have Ls: "\<forall>l \<in> set ?Ls. distinct l \<and> set l \<subseteq> set Ps" using zs cut3_good(1) Ps(2) by fastforce
  have b0: "emptied N bk0" using bk by simp
  note DS = distribute_spec[OF b0 dP PN Ls]
  let ?srt = "\<lambda>l. filter (\<lambda>v. v \<in> set l) Ps"
  let ?xr = "map (\<lambda>z. (?srt (cA z), ?srt (cB z), ?srt (cZ z))) zs"
  have Ds: "map ?srt ?Ls = concat (map (\<lambda>z. [?srt (cA z), ?srt (cB z), ?srt (cZ z)]) zs)"
    by (simp add: map_concat cut3_def comp_def)
  have xr: "trip (fst (tval (distribute Ps ?Ls bk0))) = ?xr" unfolding DS(1) Ds by (rule trip_map3)
  have lxr: "length (fst (tval (distribute Ps ?Ls bk0))) = 3 * length zs" unfolding DS(1)
    by (simp add: length_concat cut3_def comp_def sum_list_triv)
  have v: "tval x = (RNode Ps (map (\<lambda>l. (l, d)) (rkids sd ?xr R)) (Suc (D div cap_shells)) (128 * cap_shells) (routs sd ?xr R) cap_peel (512 * Gr.N0),
      snd (tval (distribute Ps ?Ls bk0)))"
    unfolding x_def rside_band_def by (simp add: xr)
  have sl: "set (?srt l) = set l" if "set l \<subseteq> P" for l using that Ps(2) by auto
  have m3: "map3 set ?xr = map rcut zs"
  proof (rule nth_equalityI)
    show "length (map3 set ?xr) = length (map rcut zs)" by simp
    fix i assume "i < length (map3 set ?xr)"
    then have i: "i < length zs" by simp
    have g: "rgood P (zs ! i)" using zs i by simp
    have "\<forall>l \<in> set (cut3 (zs ! i)). set l \<subseteq> P" using cut3_good(1)[OF g] by blast
    then have s: "set (cA (zs ! i)) \<subseteq> P" "set (cB (zs ! i)) \<subseteq> P" "set (cZ (zs ! i)) \<subseteq> P" by (simp_all add: cut3_def)
    have "{x \<in> set Ps. x \<in> set (cA (zs ! i))} = set (cA (zs ! i))" "{x \<in> set Ps. x \<in> set (cB (zs ! i))} = set (cB (zs ! i))"
      "{x \<in> set Ps. x \<in> set (cZ (zs ! i))} = set (cZ (zs ! i))" using s Ps(2) by blast+
    then show "map3 set ?xr ! i = map rcut zs ! i" using i cut3_good(2)[OF g] by simp
  qed
  have kids: "map (\<lambda>(l, e). (set l, e)) (map (\<lambda>l. (l, d)) (rkids sd ?xr R)) =
      map (\<lambda>B. (B, d)) (side_kids sd (map rcut zs) (set R))"
  proof -
    have k1: "map (\<lambda>(l, e). (set l, e)) (map (\<lambda>l. (l, d)) L) = map (\<lambda>B. (B, d)) (map set L)" for L :: "nat list list"
      by (induction L) simp_all
    have ms: "map set (rkids sd ?xr R) = rkids sd (map rcut zs) (set R)" by (simp only: rkids_nat m3)
    show ?thesis unfolding k1 ms side_kids_r ..
  qed
  have outs: "map (\<lambda>(q, l). (q, set l)) (routs sd ?xr R) = side_outs sd (map rcut zs) (set R)"
    unfolding side_outs_r by (simp only: routs_nat m3)
  show "nabs (fst (tval x)) = Band_Node P (map (\<lambda>B. (B, d)) (side_kids sd (map rcut zs) (set R)))
      (Suc (D div cap_shells)) (128 * cap_shells) (side_outs sd (map rcut zs) (set R)) cap_peel (512 * Gr.N0)"
    unfolding v fst_conv nabs_def rnode.case kids outs Ps(2) ..
  have ss: "sorted_wrt (<) (?srt l)" for l using Ps(1) by (rule sorted_wrt_filter)
  have all: "\<forall>y \<in> set ?xr. sorted_wrt (<) (fst y) \<and> sorted_wrt (<) (fst (snd y)) \<and> sorted_wrt (<) (snd (snd y))"
    using ss by auto
  show "nsorted (fst (tval x))" unfolding v fst_conv nsorted_def rnode.case
    using Ps(1) rkids_all[of "sorted_wrt (<)" R ?xr sd, OF R(1) all] routs_all[of "sorted_wrt (<)" R ?xr sd, OF R(1) all]
    by auto
  show "emptied N (snd (tval x))" unfolding v using DS(2) by simp
  have t: "ttime x = (2 * sum_list (map length ?Ls) + 4 * length zs + 1) + ttime (distribute Ps ?Ls bk0) +
      (3 * length zs + 1) + (4 * length zs + 4) + (4 * length zs + 4) + 6"
    unfolding x_def rside_band_def by (simp add: xr lxr)
  have nL: "length ?Ls = 3 * length zs" by (simp add: length_concat cut3_def comp_def sum_list_triv)
  have cs: "sum_list (map length ?Ls) \<le> 3 * sum_list (map rsize zs)" by (rule cut_sum[OF zs])
  show "ttime x \<le> 8 * length Ps + 30 * sum_list (map rsize zs) + 40 * length zs + 20"
  proof -
    have "ttime (distribute Ps ?Ls bk0) \<le> 8 * length Ps + 8 * sum_list (map length ?Ls) + 24 * length zs + 4"
      using DS(3) nL by simp
    then show ?thesis using t cs by linarith
  qed
qed

end

end
