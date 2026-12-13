section \<open>Counted loops and magnitudes for merges and label transfers\<close>
theory Transfer_Loops
  imports "Mikan_RAM.Tick" "Mikan_RAM.Audit"
begin

lemma mag_add_le: "mag ((a::int) + b) \<le> mag a + mag b"
proof -
  have "nat \<bar>a + b\<bar> \<le> nat (\<bar>a\<bar> + \<bar>b\<bar>)" by (rule nat_mono[OF abs_triangle_ineq])
  then show ?thesis by (simp add: nat_add_distrib)
qed

lemma mag_diff_le: "mag ((a::int) - b) \<le> mag a + mag b"
proof -
  have "nat \<bar>a - b\<bar> \<le> nat (\<bar>a\<bar> + \<bar>b\<bar>)" by (rule nat_mono[OF abs_triangle_ineq4])
  then show ?thesis by (simp add: nat_add_distrib)
qed

lemma mag_min_le: "mag (min (a::int) b) \<le> max (mag a) (mag b)"
  by (simp add: min_def)

lemma mag_hd_le [simp]: "mag xs \<le> B \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> mag (hd xs) \<le> B"
  unfolding mag_list_le by simp

lemma mag_tl_le [simp]: "mag xs \<le> B \<Longrightarrow> mag (tl xs) \<le> B"
  by (cases xs) simp_all

lemma mag_butlast_le [simp]: "mag xs \<le> B \<Longrightarrow> mag (butlast xs) \<le> B"
  unfolding mag_list_le by (auto dest: in_set_butlastD)

lemma mag_map_le: "(\<And>x. x \<in> set xs \<Longrightarrow> mag (f x) \<le> B) \<Longrightarrow> mag (map f xs) \<le> B"
  unfolding mag_list_le by simp

lemma mag_concat_le: "(\<And>x. x \<in> set xss \<Longrightarrow> mag x \<le> B) \<Longrightarrow> mag (concat xss) \<le> B"
  unfolding mag_list_le by auto

lemma mag_upt_le: "j \<le> Suc B \<Longrightarrow> mag [i..<j] \<le> B"
  unfolding mag_list_le by auto

lemma mag_zip_le: "mag xs \<le> B \<Longrightarrow> mag ys \<le> B \<Longrightarrow> mag (zip xs ys) \<le> B"
proof (induction xs arbitrary: ys)
  case (Cons x xs) then show ?case by (cases ys) simp_all
qed simp

lemma mag_nat_list_le: "mag (xs :: nat list) \<le> B \<longleftrightarrow> (\<forall>x\<in>set xs. x \<le> B)"
  by (simp add: mag_list_le)

function tupt :: "nat \<Rightarrow> (nat \<Rightarrow> 'b::mag) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'b list tick" where
  "tupt c g i n = (if i < n then do { y \<leftarrow> step c (g i); ys \<leftarrow> tupt c g (Suc i) n; step 1 (y # ys) }
     else step 1 [])"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(c, g, i, n). n - i)") auto

declare tupt.simps [simp del]

lemma tupt_eq: "tupt c g i n = step ((c + 1) * (n - i) + 1) (map g [i..<n])"
proof (induction "n - i" arbitrary: i)
  case 0 then show ?case by (simp add: tupt.simps)
next
  case (Suc k)
  then have i: "i < n" and k: "n - Suc i = k" "n - i = Suc k" by simp_all
  have u: "[i..<n] = i # [Suc i..<n]" using i by (rule upt_conv_Cons)
  have IH: "tupt c g (Suc i) n = step ((c + 1) * k + 1) (map g [Suc i..<n])"
    using Suc.hyps(1)[OF k(1)[symmetric]] unfolding k(1) .
  show ?case unfolding k(2) using i
    by (subst tupt.simps) (rule tick_eqI; simp add: u IH max.left_commute max.commute)
qed

primrec tsum :: "nat \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> nat tick" where
  "tsum c g [] a = step 1 a"
| "tsum c g (x # xs) a = do { a' \<leftarrow> step c (a + g x); tsum c g xs a' }"

lemma tsum_eq: "tsum c g xs a = step (c * length xs + 1) (a + sum_list (map g xs))"
  by (induction xs arbitrary: a) (rule tick_eqI; simp add: add.assoc)+

primrec tall :: "nat \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> bool tick" where
  "tall c P [] = step 1 True"
| "tall c P (x # xs) = do { b \<leftarrow> step c (P x); r \<leftarrow> tall c P xs; step 0 (b \<and> r) }"

lemma tall_eq: "tall c P xs = step (c * length xs + 1) (list_all P xs)"
  by (induction xs) (rule tick_eqI; simp)+

function texr :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool tick" where
  "texr c P i n = (if i < n then do { b \<leftarrow> step c (P i); r \<leftarrow> texr c P (Suc i) n; step 0 (b \<or> r) }
     else step 1 False)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(c, P, i, n). n - i)") auto

declare texr.simps [simp del]

lemma texr_eq: "texr c P i n = step (c * (n - i) + 1) (\<exists>u. i \<le> u \<and> u < n \<and> P u)"
proof (induction "n - i" arbitrary: i)
  case 0 then show ?case by (subst texr.simps) (rule tick_eqI; simp)
next
  case (Suc k)
  then have i: "i < n" and k: "n - Suc i = k" "n - i = Suc k" by simp_all
  have e: "(\<exists>u. i \<le> u \<and> u < n \<and> P u) \<longleftrightarrow> P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
  proof
    assume "\<exists>u. i \<le> u \<and> u < n \<and> P u"
    then obtain u where "i \<le> u" "u < n" "P u" by blast
    then show "P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)" by (cases "u = i") auto
  qed (use i Suc_leD in blast)
  have IH: "texr c P (Suc i) n = step (c * k + 1) (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
    using Suc.hyps(1)[OF k(1)[symmetric]] unfolding k(1) .
  show ?case unfolding k(2) using i
    by (subst texr.simps) (rule tick_eqI; simp add: e IH)
qed

primrec trev :: "nat \<Rightarrow> 'a::mag list \<Rightarrow> 'a list \<Rightarrow> 'a list tick" where
  "trev c [] acc = step 1 acc"
| "trev c (x # xs) acc = do { a \<leftarrow> step c (x # acc); trev c xs a }"

lemma trev_eq: "trev c xs acc = step (c * length xs + 1) (rev xs @ acc)"
  by (induction xs arbitrary: acc) (rule tick_eqI; simp add: max.left_commute max.commute)+

text \<open>A fold stores its intermediate states; \<open>fmid\<close> is the largest number among them.\<close>

lemma tfoldl_eq: "fmid f xs s \<le> mag (fold f xs s) \<Longrightarrow> tfoldl c f xs s = step (c * length xs + 1) (fold f xs s)"
  by (rule tick_eqI) (simp_all add: tfoldl_parts max_absorb2)

lemma fmid_bool [simp]: "fmid (f :: 'a \<Rightarrow> bool list \<Rightarrow> bool list) xs s = 0"
  by (induction xs arbitrary: s) simp_all

lemma fmid_update: "fmid (\<lambda>v a. a[v := x]) xs s \<le> max (mag s) (mag x)"
  by (rule fmid_inv[where P = "\<lambda>a. mag a \<le> max (mag s) (mag x)"])
     (simp_all add: mag_update_le)

lemma fold_mark:
  "length ua = n \<Longrightarrow> set vs \<subseteq> {..<n} \<Longrightarrow> length (fold (\<lambda>v a. a[v := x]) vs ua) = n \<and>
    (\<forall>u<n. fold (\<lambda>v a. a[v := x]) vs ua ! u = (if u \<in> set vs then x else ua ! u))"
proof (induction vs arbitrary: ua)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  have l: "length (ua[v := x]) = n" "set vs \<subseteq> {..<n}" "v < n" using Cons.prems by auto
  note IH = Cons.IH[OF l(1,2)]
  have "fold (\<lambda>v a. a[v := x]) (v # vs) ua ! u = (if u \<in> set (v # vs) then x else ua ! u)" if "u < n" for u
    using IH that l(3) Cons.prems(1) by (cases "u = v") simp_all
  then show ?case using IH by simp
qed

lemma tbind_magI: "tmag m \<le> B \<Longrightarrow> tmag (f (tval m)) \<le> B \<Longrightarrow> tmag (tbind m f) \<le> B" by simp
lemma step_magI: "mag x \<le> B \<Longrightarrow> tmag (step n x) \<le> B" by simp
lemma tret_magI: "mag x \<le> B \<Longrightarrow> tmag (tret x) \<le> B" by simp

lemma push_mag: "mag ((a :: 'a::mag list list)[v := x # a ! v]) \<le> max (mag a) (mag x)"
proof (cases "v < length a")
  case True
  have "mag (a ! v) \<le> mag a" using True by (simp add: mag_list_elem)
  then show ?thesis using mag_update_le[of a "max (mag a) (mag x)" "x # a ! v" v] by simp
qed simp

end
