section \<open>Lists of vertices at a common distance\<close>
theory Veb_Queue
  imports Veb_Delete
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

definition vqrep :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> ventries \<Rightarrow> nat \<Rightarrow> bool" where
  "vqrep z w C q M n \<longleftrightarrow> (case q of (a,h,u,r) \<Rightarrow>
    length a = vspace w \<and> length h = 2^w \<and> u = n \<and> length r = C \<and> size M \<le> n \<and>
    vrep z 0 w (vkeys M) a \<and> vbuckets r n h M)"

definition vqinit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue" where
  "vqinit z w C = (replicate (vspace w) z,replicate (2^w) 0,0,replicate C (0,0))"

definition vqlive :: "nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> bool" where
  "vqlive z w q \<longleftrightarrow> vfirst z 0 w (fst q) \<noteq> z"

definition vqpush :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> vqueue \<Rightarrow> vqueue" where
  "vqpush k z w p q = (case p of (x,v) \<Rightarrow> case q of (a,h,n,r) \<Rightarrow>
    ((if h!x = 0 then vput k z 0 w x a else a),h[x:=Suc n],Suc n,r[n:=(v,h!x)]))"

definition vqpop :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> (nat \<times> nat) \<times> vqueue" where
  "vqpop k z w q = (case q of (a,h,n,r) \<Rightarrow>
    let x = vfirst z 0 w a; (v,j) = r!(h!x-1)
    in ((x,v),(if j=0 then vdel k z 0 w a else a),h[x:=j],n,r))"

lemma vqrep_data:
  assumes rep: "vqrep z w C (a,h,u,r) M n"
  shows "length a = vspace w" "length h = 2^w" "u = n" "length r = C"
    "size M \<le> n" "vrep z 0 w (vkeys M) a" "vbuckets r n h M" "n \<le> C"
  using rep by (auto simp: vqrep_def vbuckets_def)

lemma vqinit_spec:
  assumes w: "0 < w" and z: "2^w \<le> z"
  shows "vqrep z w C (vqinit z w C) {#} 0"
proof -
  have init: "vrep z 0 w {} (replicate (vspace w) z)"
    by (rule vrep_init[OF w z]) simp_all
  show ?thesis by (simp add: vqinit_def vqrep_def init vbuckets_init)
qed

lemma vqlive_spec:
  assumes rep: "vqrep z w C q M n"
  shows "vqlive z w q \<longleftrightarrow> M \<noteq> {#}"
proof -
  obtain a h u r where q: "q = (a,h,u,r)" by (cases q)
  note tree = vqrep_data(6)[OF rep[unfolded q]]
  show ?thesis by (simp add: q vqlive_def vrep_empty_iff[OF tree])
qed

lemma vqpush_spec:
  assumes rep: "vqrep z w C q M n" and x: "x < 2^w" and room: "n < C" and depth: "w \<le> 2^k"
  shows "vqrep z w C (vqpush k z w (x,v) q) (M + {#(x,v)#}) (Suc n)"
proof -
  obtain a h u r where q: "q = (a,h,u,r)" by (cases q)
  note data = vqrep_data[OF rep[unfolded q]]
  have ix: "x < length h" using data(2) x by simp
  have space: "n < length r" using data(4) room by simp
  note post = vbuckets_push[OF data(7) space ix, where v=v]
  let ?b = "if h!x = 0 then vput k z 0 w x a else a"
  have change: "vresult z 0 w a (insert x (vkeys M)) ?b"
  proof (cases "h!x=0")
    case True
    have fresh: "x \<notin> vkeys M" using vbuckets_head[OF data(7) ix] True by simp
    show ?thesis using vput_correct[OF data(6) x fresh depth] by (simp only: if_P[OF True])
  next
    case False
    have old: "x \<in> vkeys M" using vbuckets_head[OF data(7) ix] False by simp
    show ?thesis by (simp only: if_not_P[OF False] insert_absorb[OF old] vframe_refl data(6) simp_thms)
  qed
  note len = vframe_length[OF conjunct1[OF change]]
  show ?thesis using data(1-5) conjunct2[OF change] post len
    by (simp only: q vqpush_def vqrep_def prod.case; simp)
qed

lemma vqpop_indices:
  assumes rep: "vqrep z w C (a,h,u,r) M n" and ne: "M \<noteq> {#}"
  defines "x \<equiv> vfirst z 0 w a"
  shows "x < length h" "0 < h!x" "h!x \<le> n" "h!x - 1 < length r"
proof -
  note data = vqrep_data[OF rep]
  have live: "vkeys M \<noteq> {}" using ne by simp
  note key = vrep_min[OF data(6) live, folded x_def]
  show "x < length h" using data(2) key(2) by simp
  obtain i where i: "h!x = Suc i" "i < n" by (rule vbuckets_pop[OF data(7) key(1)]) blast
  show "0 < h!x" "h!x \<le> n" "h!x - 1 < length r" using data(4,8) i by arith+
qed

lemma vqpop_spec:
  assumes rep: "vqrep z w C q M n" and ne: "M \<noteq> {#}" and depth: "w \<le> 2^k"
  obtains x v q' L where "vqpop k z w q = ((x,v),q')" "M = L + {#(x,v)#}"
    "\<forall>p\<in>#M. x \<le> fst p" "vqrep z w C q' L n"
proof -
  obtain a h u r where q: "q = (a,h,u,r)" by (cases q)
  note data = vqrep_data[OF rep[unfolded q]]
  let ?x = "vfirst z 0 w a"
  have live: "vkeys M \<noteq> {}" using ne by simp
  have key: "?x \<in> vkeys M" by (rule vrep_min(1)[OF data(6) live])
  have least: "?x = Min (vkeys M)" by (simp only: vrep_read[OF data(6)] vmark_def if_not_P[OF live])
  have low: "\<forall>p\<in>#M. ?x \<le> fst p"
    unfolding least by (intro ballI Min_le) auto
  obtain i v j L where hd: "h ! ?x = Suc i" "i < n" "r!i = (v,j)"
    and eq: "M = L + {#(?x,v)#}" and post: "vbuckets r n (h[?x:=j]) L"
    and empty: "j = 0 \<longleftrightarrow> ?x \<notin> vkeys L"
    by (rule vbuckets_pop[OF data(7) key])
  let ?b = "if j = 0 then vdel k z 0 w a else a"
  have add: "vkeys M = insert ?x (vkeys L)" unfolding eq by simp
  have change: "vresult z 0 w a (vkeys L) ?b"
  proof (cases "j=0")
    case True
    have absent: "?x \<notin> vkeys L" using True empty by simp
    have del: "vrest (vkeys M) = vkeys L"
      by (subst least[symmetric], subst add) (use absent in auto)
    show ?thesis using vdel_correct[OF data(6) live depth]
      by (simp only: del if_P[OF True])
  next
    case False
    have mem: "?x \<in> vkeys L" using False empty by simp
    have old: "vkeys M = vkeys L" by (simp only: add insert_absorb[OF mem])
    show ?thesis by (simp only: if_not_P[OF False] vframe_refl data(6)[unfolded old] simp_thms)
  qed
  let ?q = "(?b,h[?x:=j],n,r)"
  have pop: "vqpop k z w q = ((?x,v),?q)" by (simp add: vqpop_def q hd data(3) Let_def)
  have count: "size L \<le> n" using data(5) unfolding eq by simp
  note len = vframe_length[OF conjunct1[OF change]]
  have rep': "vqrep z w C ?q L n" using data(1,2,4) conjunct2[OF change] post len count
    by (simp add: vqrep_def)
  show ?thesis by (rule that[OF pop eq low rep'])
qed

definition vqreset :: "vqueue \<Rightarrow> vqueue" where
  "vqreset q = (case q of (a,h,n,r) \<Rightarrow> (a,h,0,r))"

lemma vqreset_spec:
  assumes rep: "vqrep z w C q {#} n"
  shows "vqrep z w C (vqreset q) {#} 0"
  using rep by (cases q) (auto simp: vqreset_def vqrep_def intro: vbuckets_reset)

text \<open>A stopped search can leave stale entries behind. Popping
  them all costs at most one further extraction per push. At that
  point all heads are null, so resetting the counter suffices even
  though the record array may still contain old values.\<close>

primrec vqdrain :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> vqueue" where
  "vqdrain k z w 0 = id"
| "vqdrain k z w (Suc f) = (\<lambda>q. if vqlive z w q
     then vqdrain k z w f (snd (vqpop k z w q)) else q)"

lemma vqdrain_spec:
  assumes rep: "vqrep z w C q M n" and depth: "w \<le> 2^k" and fuel: "size M \<le> f"
  shows "vqrep z w C (vqdrain k z w f q) {#} n"
  using rep fuel
proof (induction f arbitrary: q M)
  case 0
  then show ?case by simp
next
  case (Suc f)
  show ?case
  proof (cases "M = {#}")
    case True
    then show ?thesis using Suc.prems(1) vqlive_spec[OF Suc.prems(1)] by simp
  next
    case ne: False
    obtain x v q' L where pop: "vqpop k z w q = ((x,v),q')" and eq: "M = L + {#(x,v)#}"
      and post: "vqrep z w C q' L n" by (rule vqpop_spec[OF Suc.prems(1) ne depth]) blast
    have size: "size L \<le> f" using Suc.prems(2) unfolding eq by simp
    show ?thesis using Suc.IH[OF post size] by (simp add: vqlive_spec[OF Suc.prems(1)] ne pop)
  qed
qed

definition vqclear :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue \<Rightarrow> vqueue" where
  "vqclear k z w q = vqreset (vqdrain k z w (fst (snd (snd q))) q)"

lemma vqclear_spec:
  assumes rep: "vqrep z w C q M n" and depth: "w \<le> 2^k"
  shows "vqrep z w C (vqclear k z w q) {#} 0"
  unfolding vqclear_def by (rule vqreset_spec[OF vqdrain_spec[OF rep depth]])
    (use rep in \<open>cases q; simp add: vqrep_def\<close>)

ML \<open>
  if null (Thm_Deps.all_oracles @{thms vqinit_spec vqlive_spec vqpush_spec vqpop_indices vqpop_spec vqclear_spec})
  then () else error "Unexpected oracle in the ball queue"
\<close>

end
