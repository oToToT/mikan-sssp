section \<open>Lists of vertices at a common distance\<close>
theory Veb_Queue
  imports Separate_Grids
begin

text \<open>A search stores one record for each successful relaxation
  and one for each seed. A record is a vertex and the previous head
  of its list. We number records from one, reserving zero for the end
  of a list. A pop changes only the head. No record is reused until
  the next search. Thus no change to the lists is needed when the
  same vertex enters at a better distance.\<close>

type_synonym vrecords = "(nat \<times> nat) list"
type_synonym ventries = "(nat \<times> nat) multiset"

abbreviation "vkeys (M::ventries) \<equiv> fst ` set_mset M"
abbreviation "vpart (M::ventries) x \<equiv> filter_mset (\<lambda>e. fst e = x) M"

inductive vchain :: "vrecords \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ventries \<Rightarrow> bool"
  for r n x where
  nil: "vchain r n x 0 {#}"
| cons: "i < n \<Longrightarrow> r!i = (v,j) \<Longrightarrow> vchain r n x j M \<Longrightarrow>
         vchain r n x (Suc i) (add_mset (x,v) M)"

definition vbuckets :: "vrecords \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> ventries \<Rightarrow> bool" where
  "vbuckets r n h M \<longleftrightarrow> n \<le> length r \<and> vkeys M \<subseteq> {..<length h} \<and>
    (\<forall>x<length h. vchain r n x (h!x) (vpart M x))"

lemma vchain_empty:
  assumes "vchain r n x i M"
  shows "i=0 \<longleftrightarrow> M={#}"
  using assms by cases auto

lemma vchain_extend:
  assumes "vchain r n x i M"
  shows "vchain (r[n:=a]) (Suc n) x i M"
  using assms
proof induction
  case nil then show ?case by (rule vchain.nil)
next
  case (cons i v j M)
  have "r[n:=a]!i = (v,j)" using cons.hyps by (simp add: nth_list_update)
  then show ?case by (rule vchain.cons[OF less_SucI[OF cons.hyps(1)] _ cons.IH])
qed

lemma vpart_empty: "vpart M x = {#} \<longleftrightarrow> x \<notin> vkeys M"
  by (auto simp: filter_mset_eq_conv)

lemma vbuckets_head:
  assumes b: "vbuckets r n h M" and x: "x < length h"
  shows "h!x = 0 \<longleftrightarrow> x \<notin> vkeys M"
proof -
  have "vchain r n x (h!x) (vpart M x)" using b x unfolding vbuckets_def by blast
  then show ?thesis by (simp only: vchain_empty vpart_empty)
qed

lemma vbuckets_init: "vbuckets r 0 (replicate l 0) {#}"
  by (simp add: vbuckets_def vchain.nil)

lemma vbuckets_push:
  assumes b: "vbuckets r n h M" and space: "n < length r" and x: "x < length h"
  shows "vbuckets (r[n:=(v,h!x)]) (Suc n) (h[x:=Suc n]) (add_mset (x,v) M)"
proof -
  have ch: "vchain (r[n:=(v,h!x)]) (Suc n) y (h!y) (vpart M y)" if "y < length h" for y
    by (rule vchain_extend) (use b that in \<open>auto simp: vbuckets_def\<close>)
  have add: "vchain (r[n:=(v,h!x)]) (Suc n) x (Suc n) (add_mset (x,v) (vpart M x))"
    by (rule vchain.cons[OF _ _ ch[OF x]]) (simp_all add: space)
  have bound: "vkeys M \<subseteq> {..<length h}" using b unfolding vbuckets_def by blast
  show ?thesis unfolding vbuckets_def
    by (auto simp: nth_list_update x Suc_leI[OF space] bound intro: ch add)
qed

lemma vbuckets_pop:
  assumes b: "vbuckets r n h M" and x: "x \<in> vkeys M"
  obtains i v j L where "h!x = Suc i" "i < n" "r!i = (v,j)"
    "M = L + {#(x,v)#}" "vbuckets r n (h[x:=j]) L" "j = 0 \<longleftrightarrow> x \<notin> vkeys L"
proof -
  have ix: "x < length h" using b x by (auto simp: vbuckets_def)
  have live: "h!x \<noteq> 0" using x vbuckets_head[OF b ix] by blast
  have ch: "vchain r n y (h!y) (vpart M y)" if "y < length h" for y
    using that b by (simp add: vbuckets_def)
  obtain i v j A where hd: "h!x = Suc i" "i < n" "r!i = (v,j)"
    and tail: "vchain r n x j A" and part: "vpart M x = add_mset (x,v) A"
    using ch[OF ix] live by (cases rule: vchain.cases) auto
  have "(x,v) \<in># vpart M x" unfolding part by simp
  then have "(x,v) \<in># M" by simp
  then obtain L where eq: "M = L + {#(x,v)#}" by (auto dest: multi_member_split)
  have ex: "vpart L x = A" using part unfolding eq by simp
  have nz: "j = 0 \<longleftrightarrow> x \<notin> vkeys L"
    using vchain_empty[OF tail] vpart_empty[where M=L and x=x] ex by blast
  have sub: "vkeys L \<subseteq> {..<length h}" using b unfolding vbuckets_def eq by auto
  have chain: "vchain r n y ((h[x:=j])!y) (vpart L y)" if y: "y < length h" for y
  proof (cases "y=x")
    case True then show ?thesis using tail by (simp add: ex ix)
  next
    case False then show ?thesis using ch[OF y] by (simp add: eq)
  qed
  have room: "n \<le> length r" using b unfolding vbuckets_def by blast
  have post: "vbuckets r n (h[x:=j]) L"
    unfolding vbuckets_def by (simp add: sub room chain)
  show ?thesis by (rule that[OF hd eq post nz])
qed

lemma vbuckets_reset:
  assumes b: "vbuckets r n h {#}"
  shows "vbuckets r 0 h {#}"
proof -
  have clear: "h!x = 0" if "x < length h" for x
    using vbuckets_head[OF b that] by simp
  show ?thesis by (simp add: vbuckets_def clear vchain.nil)
qed

subsection \<open>Ball queue backed by the integer set\<close>

text \<open>The four components are the array of the set, the head at
  each distance, the number of pushes since the last reset, and the
  record array. The search needs only a multiset of entries. Its
  invariant need not specify how to order equal distances.\<close>

type_synonym vqueue = "nat list \<times> nat list \<times> nat \<times> vrecords"

text \<open>A stopped search can leave stale entries behind. Popping
  them all costs at most one further extraction per push. At that
  point all heads are null, so resetting the counter suffices even
  though the record array may still contain old values.\<close>

end
