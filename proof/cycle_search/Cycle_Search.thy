section \<open>Iterative search for a back edge in the critical rows\<close>
theory Cycle_Search
  imports "Mikan_Cycle_Threshold.Cycle_Threshold" "Mikan_Correction_Size.Correction_Size_W"
begin
hide_const (open) Correctness.cost

lemma edge_sources: "map fst (edges_of xs) = butlast xs"
  by (induction xs rule: induct_list012) auto

lemma edge_targets: "map snd (edges_of xs) = tl xs"
  by (induction xs rule: induct_list012) auto

lemma loop_sources:
  assumes s: "simple_loop R xs"
  shows "set (butlast xs) = set xs"
proof -
  have l: "2 \<le> length xs" "hd xs = last xs" using s unfolding simple_loop_def closed_walk_def by blast+
  have n: "xs\<noteq>[]" using l by auto
  have h: "hd xs\<in>set (butlast xs)" using l by (cases xs; simp)
  have "set xs = set (butlast xs @ [last xs])" by (simp only: append_butlast_last_id[OF n])
  also have "\<dots> = insert (last xs) (set (butlast xs))" by simp
  finally have "set xs = insert (last xs) (set (butlast xs))" .
  then show ?thesis using h[unfolded l(2)] by auto
qed

lemma loop_next:
  assumes s: "simple_loop R xs" and u: "u\<in>set xs"
  obtains v where "v\<in>set xs" "(u,v)\<in>R"
proof -
  have "u\<in>set (map fst (edges_of xs))" by (simp add: edge_sources loop_sources[OF s] u)
  then obtain v where v: "(u,v)\<in>set (edges_of xs)" by auto
  have "v\<in>set (map snd (edges_of xs))" using v by force
  then have "v\<in>set xs" by (cases xs) (auto simp: edge_targets)
  moreover have "(u,v)\<in>R" using v s unfolding simple_loop_def closed_walk_def Correctness.walk_def by blast
  ultimately show thesis by (rule that)
qed

lemma simple_suffix:
  assumes d: "distinct xs" and n: "xs\<noteq>[]" and path: "set (edges_of xs) \<subseteq> R"
    and wrap: "(last xs,hd xs)\<in>R"
  shows "simple_loop R (xs@[hd xs])"
proof -
  have a: "distinct (tl (xs@[hd xs]))" using n d by (cases xs) auto
  have b: "vwalk R (xs@[hd xs])" by (simp add: Correctness.walk_def edges_of_snoc n path wrap)
  show ?thesis using a b n by (auto simp: simple_loop_def closed_walk_def hd_append)
qed

text \<open>The counter in the first component is zero until a back edge is
  found. Then it stores one plus the position of the target on the stack.
  The other fields are the next root, the stack, colours and row cursors.\<close>
type_synonym search_state = "nat \<times> nat \<times> nat list \<times> nat list \<times> nat list"

locale cycle_search = packed_rows N st to eid ef et
  for N st to eid ef et +
  fixes cs :: "int list" and cut :: int and R :: "(nat \<times> nat) set"
  assumes table: "length cs = length ef"
    and graph: "R \<subseteq> edges"
    and flag: "\<And>u e. u<N \<Longrightarrow> e\<in>set (out_edges (st True) u) \<Longrightarrow>
       ((u,to True!e)\<in>R \<longleftrightarrow> cs!(eid True!e)<cut)"
    and cyclic: "\<exists>xs. simple_loop R xs"
begin

abbreviation "row_start u \<equiv> st True ! u"
abbreviation "adj u \<equiv> set (out_edges (st True) u)"
abbreviation "dest e \<equiv> to True ! e"
abbreviation "ident e \<equiv> eid True ! e"
abbreviation "finished \<equiv> Suc N"

definition live where
  "live = {v. \<exists>xs. simple_loop R xs \<and> v\<in>set xs}"

lemma live_ne: "live \<noteq> {}"
proof -
  obtain xs where s: "simple_loop R xs" using cyclic by blast
  have "xs\<noteq>[]" using s by (auto simp: simple_loop_def closed_walk_def)
  then have "hd xs\<in>live" using s by (auto simp: live_def)
  then show ?thesis by blast
qed

lemma live_next:
  assumes u: "u\<in>live"
  obtains e where "u<N" "e\<in>adj u" "(u,dest e)\<in>R" "dest e\<in>live"
proof -
  obtain xs where s: "simple_loop R xs" "u\<in>set xs" using u unfolding live_def by blast
  obtain v where v: "v\<in>set xs" "(u,v)\<in>R" by (rule loop_next[OF s])
  have e: "(u,v)\<in>edges" using graph v(2) by blast
  obtain i where i: "i\<in>adj u" "dest i=v" using find_arc(3)[OF e, of True] by auto
  have "v\<in>live" using s(1) v(1) unfolding live_def by blast
  then show thesis using that[OF find_arc(1)[OF e] i(1)] i(2) v(2) by simp
qed

lemma row_bounds:
  assumes u: "u<N"
  shows "row_start u \<le> row_start (Suc u)" "row_start (Suc u) \<le> arc_count"
  using u csr(1-3)[of True] rows_full[of True]
    sorted_nth_mono[where xs="st True" and i=u and j="Suc u"]
    sorted_nth_mono[where xs="st True" and i="Suc u" and j=N] by auto

lemma adj_limits:
  assumes u: "u<N" and e: "e\<in>adj u"
  shows "e < length (to True)" "e < length (eid True)" "dest e<N" "ident e<arc_count"
proof -
  show a: "e < length (to True)" using e row_bounds(2)[OF u] rows_full[of True] by (simp add: out_edges_def)
  show "e < length (eid True)" using a csr(4) by simp
  show "dest e<N" "ident e<arc_count" using csr(5)[OF a] by simp_all
qed

definition chosen where
  "chosen cursor = {(u,v). u<N \<and> cursor!u\<in>adj u \<and> dest (cursor!u) = v \<and> (u,v)\<in>R}"

definition stack_ok where
  "stack_ok xs a \<longleftrightarrow> length a=N \<and> distinct xs \<and> set xs \<subseteq> V \<and>
    (\<forall>i<length xs. a!(xs!i) = Suc i) \<and>
    (\<forall>v<N. v\<notin>set xs \<longrightarrow> a!v=0 \<or> a!v=finished) \<and>
    (\<forall>v\<in>live. a!v\<noteq>finished)"

definition scans where
  "scans cursor \<longleftrightarrow> length cursor = Suc N \<and>
    (\<forall>u<N. row_start u \<le> cursor!u \<and> cursor!u \<le> row_start (Suc u) \<and>
      (\<forall>e\<in>adj u. (u,dest e)\<in>R \<longrightarrow> dest e\<in>live \<longrightarrow> cursor!u \<le> e))"

definition search_ok where
  "search_ok s xs a cursor \<longleftrightarrow> s\<le>N \<and> (\<forall>u < s. a!u\<noteq>0) \<and> stack_ok xs a \<and> scans cursor \<and>
      set (edges_of xs) \<subseteq> chosen cursor"

lemma live_lt: "u\<in>live \<Longrightarrow> u<N" by (erule live_next) simp

lemma start_search: "search_ok 0 [] (replicate N 0) (st True)"
  using row_bounds(1) csr(1)[of True]
  by (auto simp: search_ok_def stack_ok_def scans_def out_edges_def dest: live_lt)

lemma stack_facts:
  assumes a: "stack_ok xs tags"
  shows "length tags=N" "distinct xs" "set xs \<subseteq> V" "length xs \<le> N"
    "\<And>u. u\<in>live \<Longrightarrow> tags!u\<noteq>finished"
    "\<And>i. i<length xs \<Longrightarrow> tags!(xs!i) = Suc i"
proof -
  show "length tags=N" "distinct xs" "set xs \<subseteq> V"
    "\<And>u. u\<in>live \<Longrightarrow> tags!u\<noteq>finished"
    "\<And>i. i<length xs \<Longrightarrow> tags!(xs!i) = Suc i"
    using a unfolding stack_ok_def by auto
  show "length xs \<le> N" using card_mono[OF finite_lessThan \<open>set xs \<subseteq> V\<close>] distinct_card[OF \<open>distinct xs\<close>] by simp
qed

lemma stack_position:
  assumes a: "stack_ok xs tags" and v: "v\<in>set xs"
  shows "v<N" "0<tags!v" "tags!v\<le>length xs" "xs!(tags!v-1)=v"
proof -
  obtain i where i: "i<length xs" "xs!i=v" using v by (auto simp: in_set_conv_nth)
  show "v<N" using stack_facts(3)[OF a] v by auto
  show "0<tags!v" "tags!v\<le>length xs" "xs!(tags!v-1)=v"
    using i stack_facts(6)[OF a i(1)] by simp_all
qed

lemma stack_member:
  assumes a: "stack_ok xs tags" and v: "v<N" "tags!v\<noteq>0" "tags!v\<noteq>finished"
  shows "v\<in>set xs"
proof (rule ccontr)
  assume "v\<notin>set xs"
  then have "tags!v = 0 \<or> tags!v = finished" using a v(1) unfolding stack_ok_def by auto
  then show False using v by auto
qed

lemma next_root:
  assumes ok: "search_ok s [] a cursor"
  shows "s<N"
proof (rule ccontr)
  assume "\<not>s<N"
  then have s: "s=N" using ok unfolding search_ok_def by auto
  obtain u where u: "u\<in>live" using live_ne by auto
  have a: "stack_ok [] a" and v: "a!u\<noteq>0" using ok s live_lt[OF u] unfolding search_ok_def by auto
  show False using stack_member[OF a live_lt[OF u] v stack_facts(5)[OF a u]] by simp
qed

lemma stack_push:
  assumes a: "stack_ok xs tags" and v: "v<N" "tags!v=0"
  shows "stack_ok (xs@[v]) (tags[v:=Suc(length xs)])"
proof -
  note f = stack_facts[OF a]
  have fresh: "v\<notin>set xs" using stack_position(2)[OF a, of v] v by auto
  have indexed: "(tags[v:=Suc(length xs)])!((xs@[v])!i) = Suc i" if i: "i<length (xs@[v])" for i
  proof (cases "i<length xs")
    case True
    have "xs!i \<noteq> v" using fresh nth_mem[OF True] by auto
    then show ?thesis using f(6)[OF True] True by (simp add: nth_append)
  next
    case False
    then have "i=length xs" using i by auto
    then show ?thesis using f(1) v by simp
  qed
  have small: "length xs<N"
  proof -
    have "length (xs@[v]) \<le> N" using card_mono[OF finite_lessThan, of "set (xs@[v])" N]
      distinct_card[of "xs@[v]"] f(2,3) fresh v(1) by auto
    then show ?thesis by simp
  qed
  show ?thesis using f indexed fresh v a small
    unfolding stack_ok_def by (auto simp: nth_list_update split: if_splits)
qed

lemma stack_pop:
  assumes a: "stack_ok (xs@[u]) tags" and u: "u\<notin>live"
  shows "stack_ok xs (tags[u:=finished])"
proof -
  note f = stack_facts[OF a]
  have fresh: "u\<notin>set xs" using f(2) by simp
  have indexed: "(tags[u:=finished])!(xs!i) = Suc i" if i: "i<length xs" for i
  proof -
    have n: "xs!i\<noteq>u" using fresh nth_mem[OF i] by auto
    show ?thesis using f(6)[of i] n i by (simp add: nth_append)
  qed
  have mem: "u<N" using f(3) by auto
  show ?thesis using a f(1-3) indexed fresh u mem
    unfolding stack_ok_def by (auto simp: nth_list_update split: if_splits)
qed

lemma skip_root:
  assumes ok: "search_ok s [] a cursor" "a!s\<noteq>0"
  shows "search_ok (Suc s) [] a cursor"
  using ok next_root[OF ok(1)] unfolding search_ok_def by (auto simp: less_Suc_eq)

lemma enter_vertex:
  assumes ok: "search_ok s xs a cursor" and v: "v<N" "a!v=0"
    and root: "s'\<le>N" "\<And>i. i < s' \<Longrightarrow> i < s \<or> i=v"
    and link: "xs\<noteq>[] \<Longrightarrow> (last xs,v)\<in>chosen cursor"
  shows "search_ok s' (xs@[v]) (a[v:=Suc (length xs)]) cursor"
proof -
  have a: "stack_ok xs a" and z: "\<And>i. i < s \<Longrightarrow> a!i\<noteq>0" and q: "scans cursor"
    and edges: "set (edges_of xs) \<subseteq> chosen cursor" using ok unfolding search_ok_def by auto
  have len: "length a=N" by (rule stack_facts(1)[OF a])
  have seen: "(a[v:=Suc (length xs)])!i\<noteq>0" if "i < s'" for i
    using root(2)[OF that] z v len by (auto simp: nth_list_update)
  have path: "set (edges_of (xs@[v])) \<subseteq> chosen cursor"
    by (cases "xs=[]") (use edges link in \<open>simp_all add: edges_of_snoc\<close>)
  show ?thesis using stack_push[OF a v] seen path q root(1) by (auto simp: search_ok_def)
qed

lemma leave_vertex:
  assumes ok: "search_ok s (xs@[u]) a cursor" and endrow: "cursor!u=row_start (Suc u)"
  shows "search_ok s xs (a[u:=finished]) cursor"
proof -
  have a: "stack_ok (xs@[u]) a" and z: "\<And>i. i < s \<Longrightarrow> a!i\<noteq>0" and q: "scans cursor"
    and edges: "set (edges_of (xs@[u])) \<subseteq> chosen cursor" and s: "s\<le>N"
    using ok unfolding search_ok_def by auto
  have away: "u\<notin>live"
  proof
    assume "u\<in>live"
    then obtain e where e: "u<N" "e\<in>adj u" "(u,dest e)\<in>R" "dest e\<in>live" by (rule live_next)
    have "cursor!u \<le> e" using e q unfolding scans_def by auto
    then show False using endrow e(2) by (simp add: out_edges_def)
  qed
  have path: "set (edges_of xs) \<subseteq> chosen cursor"
    by (cases "xs=[]") (use edges in \<open>simp_all add: edges_of_snoc\<close>)
  have seen: "(a[u:=finished])!i\<noteq>0" if "i < s" for i
    using z[OF that] stack_facts(1,3)[OF a] by (cases "u=i") auto
  show ?thesis using stack_pop[OF a away] seen path q s by (auto simp: search_ok_def)
qed

lemma pass_edge:
  assumes ok: "search_ok s (xs@[u]) a cursor"
    and openrow: "cursor!u < row_start (Suc u)"
    and pass: "(u,dest (cursor!u))\<notin>R \<or> a!(dest (cursor!u))=finished"
  shows "search_ok s (xs@[u]) a (cursor[u:=Suc(cursor!u)])"
proof -
  let ?c = "cursor[u:=Suc(cursor!u)]"
  have a: "stack_ok (xs@[u]) a" and q: "scans cursor"
    and edges: "set (edges_of (xs@[u])) \<subseteq> chosen cursor"
    using ok unfolding search_ok_def by auto
  have fresh: "u\<notin>set xs" using stack_facts(2)[OF a] by simp
  have path: "set (edges_of (xs@[u])) \<subseteq> chosen ?c"
  proof
    fix z assume z: "z\<in>set (edges_of (xs@[u]))"
    then have "fst z\<in>set (map fst (edges_of (xs@[u])))" by simp
    then have different: "fst z\<noteq>u" using fresh by (auto simp: edge_sources)
    have "z\<in>chosen cursor" using edges z by blast
    then show "z\<in>chosen ?c" using different by (cases z) (auto simp: chosen_def)
  qed
  have step: "Suc (cursor!u) \<le> e" if e: "cursor!u \<le> e" "(u,dest e)\<in>R" "dest e\<in>live" for e
    using pass stack_facts(5)[OF a e(3)] e(1,2) by (cases "cursor!u=e") auto
  have u: "u<N" using stack_facts(3)[OF a] by auto
  have eq: "?c!v = (if v=u then Suc (cursor!u) else cursor!v)" for v
    using q u unfolding scans_def by (cases "v=u") auto
  have scan: "scans ?c" using q openrow step u
    unfolding scans_def by (auto simp: eq split: if_splits)
  show ?thesis using ok path scan unfolding search_ok_def by auto
qed

lemma edge_suffix: "set (edges_of (drop i ys)) \<subseteq> set (edges_of ys)"
proof (induction i arbitrary: ys)
  case (Suc i)
  have b: "set (edges_of (tl ys)) \<subseteq> set (edges_of ys)" by (induction ys rule: induct_list012) auto
  have "drop (Suc i) ys = drop i (tl ys)" by (cases ys) simp_all
  then show ?case using subset_trans[OF Suc.IH[of "tl ys"] b] by simp
qed simp

definition cycle_output where
  "cycle_output j xs cursor \<longleftrightarrow>
    (0<j \<and> j\<le>length xs \<and> length xs\<le>N \<and> length cursor=Suc N \<and>
     (let ys=drop (j-1) xs in simple_loop (chosen cursor) (ys@[hd ys])))"

lemma found_cycle:
  assumes ok: "search_ok s xs a cursor" and n: "xs\<noteq>[]"
    and wrap: "(last xs,v)\<in>chosen cursor" and col: "a!v\<noteq>0" "a!v\<noteq>finished"
  shows "cycle_output (a!v) xs cursor"
proof -
  have a: "stack_ok xs a" and p: "set (edges_of xs) \<subseteq> chosen cursor"
    and len: "length cursor=Suc N" using ok unfolding search_ok_def scans_def by auto
  have "v<N" using graph wrap find_arc(2)[of "last xs" v] unfolding chosen_def by auto
  then have v: "v\<in>set xs" by (rule stack_member[OF a _ col])
  note pos = stack_position[OF a v]
  let ?i = "a!v-1" and ?ys = "drop (a!v-1) xs"
  have i: "?i<length xs" using pos(2,3) by arith
  have eq: "?ys=v#drop (Suc ?i) xs" using Cons_nth_drop_Suc[OF i] pos(4) by simp
  have h: "hd ?ys=v" and y: "?ys\<noteq>[]" using eq by simp_all
  have t: "last ?ys=last xs" using i by simp
  have b: "simple_loop (chosen cursor) (?ys@[hd ?ys])"
    by (rule simple_suffix[OF distinct_drop[OF stack_facts(2)[OF a]] y subset_trans[OF edge_suffix p]])
       (simp only: h t wrap)
  show ?thesis unfolding cycle_output_def Let_def
    using pos(2,3) stack_facts(4)[OF a] len b by blast
qed

text \<open>A fresh vertex pays for entering and leaving the stack. A row
  cursor pays once per advance, including a second look at a tree edge
  after its child has finished. The remaining root scans pay separately.\<close>
definition credit :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "credit a cursor u = (if a!u=0 then 2 else 0) + (row_start (Suc u) - cursor!u)"

definition left :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat" where
  "left s xs a cursor = N-s + length xs + sum (credit a cursor) V"

abbreviation "fuel \<equiv> 3*N + arc_count + 1"

lemma left_start: "left 0 [] (replicate N 0) (st True) < fuel"
proof -
  let ?f = "credit (replicate N 0) (st True)"
  have initial: "sum ?f {..<k} + row_start 0 = 2*k+row_start k" if k: "k\<le>N" for k
  using k proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have k: "k<N" using Suc.prems by simp
    have f: "?f k = 2 + (row_start (Suc k) - row_start k)" using k by (simp add: credit_def)
    show ?case using Suc.IH[OF less_imp_le[OF k]] row_bounds(1)[OF k]
      by (simp add: f; arith)
  qed
  have b: "row_start N=arc_count" using csr(3) rows_full by simp
  show ?thesis using initial[OF order_refl] b unfolding left_def by (simp; arith)
qed

lemma credit_local:
  assumes v: "v<N"
    and diff: "credit a cursor v=d+credit b other v"
      "\<And>i. i<N \<Longrightarrow> i\<noteq>v \<Longrightarrow> credit a cursor i=credit b other i"
  shows "sum (credit a cursor) V = d + sum (credit b other) V"
proof -
  have eq: "sum (credit a cursor) (V-{v}) = sum (credit b other) (V-{v})"
    by (rule sum.cong[OF refl]) (use diff(2) in auto)
  have n: "v\<in>V" using v by simp
  show ?thesis
    by (subst sum.remove[OF finite_lessThan n], subst sum.remove[OF finite_lessThan n, of "credit b other"])
       (simp only: eq diff(1) add.assoc)
qed

lemma left_enter:
  assumes a: "stack_ok xs tags" and v: "v<N" "tags!v=0" and k: "s\<le>t"
  shows "left t (xs@[v]) (tags[v:=Suc (length xs)]) cursor < left s xs tags cursor"
proof -
  have eq: "sum (credit tags cursor) V = 2+sum (credit (tags[v:=Suc (length xs)]) cursor) V"
    by (rule credit_local[OF v(1)]) (use v stack_facts(1)[OF a] in \<open>auto simp: credit_def\<close>)
  show ?thesis unfolding left_def eq using k by (simp; arith)
qed

lemma left_leave:
  assumes a: "stack_ok (xs@[u]) tags"
  shows "left s xs (tags[u:=finished]) cursor < left s (xs@[u]) tags cursor"
proof -
  have u: "u<N" "0<tags!u" by (rule stack_position[OF a], simp)+
  have eq: "sum (credit tags cursor) V = 0 + sum (credit (tags[u:=finished]) cursor) V"
    by (rule credit_local[OF u(1)]) (use u stack_facts(1)[OF a] in \<open>auto simp: credit_def\<close>)
  show ?thesis unfolding left_def eq by simp
qed

lemma left_pass:
  assumes q: "scans cursor" and u: "u<N" "cursor!u < row_start (Suc u)"
  shows "left s xs a (cursor[u:=Suc (cursor!u)]) < left s xs a cursor"
proof -
  have eq: "sum (credit a cursor) V = 1 + sum (credit a (cursor[u:=Suc (cursor!u)])) V"
    apply (rule credit_local[OF u(1)])
    by (use u q in \<open>auto simp: credit_def scans_def; arith\<close>) (simp add: credit_def)
  show ?thesis unfolding left_def eq by simp
qed

definition search_inv :: "nat \<Rightarrow> search_state \<Rightarrow> bool" where
  "search_inv i state \<longleftrightarrow> (case state of (j,s,xs,a,cursor) \<Rightarrow>
     if j=0 then search_ok s xs a cursor \<and> i+left s xs a cursor < fuel
     else cycle_output j xs cursor)"

lemma inv_initial: "search_inv 0 (0,0,[],replicate N 0,st True)"
  using start_search left_start by (simp add: search_inv_def)

lemma inv_more:
  assumes "i+left s xs a cursor < fuel"
    "search_ok t ys b cur" "left t ys b cur < left s xs a cursor"
  shows "search_inv (Suc i) (0,t,ys,b,cur)"
  using assms by (simp add: search_inv_def; arith)

lemma inv_finished:
  assumes "search_inv fuel (j,s,xs,a,cursor)"
  shows "cycle_output j xs cursor"
  using assms by (auto simp: search_inv_def split: if_splits)

lemma inv_skip:
  assumes a: "search_ok s [] tags cursor" and b: "i+left s [] tags cursor < fuel"
    and v: "tags!s\<noteq>0"
  shows "search_inv (Suc i) (0,Suc s,[],tags,cursor)"
  by (rule inv_more[OF b skip_root[OF a v]]) (use next_root[OF a] in \<open>simp add: left_def; arith\<close>)

lemma inv_root:
  assumes a: "search_ok s [] tags cursor" and b: "i+left s [] tags cursor < fuel"
    and v: "tags!s=0"
  shows "search_inv (Suc i) (0,Suc s,[s],tags[s:=1],cursor)"
proof -
  note s = next_root[OF a]
  have q: "stack_ok [] tags" using a by (simp add: search_ok_def)
  have enter: "search_ok (Suc s) ([]@[s]) (tags[s:=Suc (length ([]::nat list))]) cursor"
    apply (rule enter_vertex[OF a s v]) using s by (auto simp: less_Suc_eq)
  have later: "left (Suc s) ([]@[s]) (tags[s:=Suc (length ([]::nat list))]) cursor < left s [] tags cursor"
    apply (rule left_enter[OF q s v]) by simp
  show ?thesis using inv_more[OF b enter later] by simp
qed

lemma inv_push:
  assumes a: "search_ok s xs tags cursor" and b: "i+left s xs tags cursor < fuel"
    and v: "v<N" "tags!v=0" and ch: "(last xs,v)\<in>chosen cursor"
  shows "search_inv (Suc i) (0,s,xs@[v],tags[v:=Suc (length xs)],cursor)"
proof -
  have q: "stack_ok xs tags" "s\<le>N" using a by (simp_all add: search_ok_def)
  show ?thesis
    by (rule inv_more[OF b enter_vertex[OF a v q(2)] left_enter[OF q(1) v]]) (use ch in auto)
qed

lemma inv_leave:
  assumes a: "search_ok s xs tags cursor" and b: "i+left s xs tags cursor < fuel"
    and ne: "xs\<noteq>[]" and z: "cursor!(last xs)=row_start (Suc (last xs))"
  shows "search_inv (Suc i) (0,s,butlast xs,tags[last xs:=finished],cursor)"
proof -
  obtain ys u where eq: "xs=ys@[u]" using ne by (cases xs rule: rev_cases) auto
  have q: "stack_ok (ys@[u]) tags" using a by (simp add: search_ok_def eq)
  have e: "cursor!u=row_start (Suc u)" using z by (simp add: eq)
  have p: "search_inv (Suc i) (0,s,ys,tags[u:=finished],cursor)"
    by (rule inv_more[OF b[unfolded eq] leave_vertex[OF a[unfolded eq] e] left_leave[OF q]])
  show ?thesis using p by (simp add: eq)
qed

lemma inv_pass:
  assumes a: "search_ok s xs tags cursor" and b: "i+left s xs tags cursor < fuel"
    and ne: "xs\<noteq>[]" "u=last xs" and e: "cursor!u < row_start (Suc u)"
    and pass: "(u,dest (cursor!u))\<notin>R \<or> tags!(dest (cursor!u))=finished"
  shows "search_inv (Suc i) (0,s,xs,tags,cursor[u:=Suc(cursor!u)])"
proof -
  obtain ys where eq: "xs=ys@[u]" using ne by (cases xs rule: rev_cases) auto
  have q: "stack_ok xs tags" "scans cursor" using a by (simp_all add: search_ok_def)
  have z: "u<N" using stack_facts(3)[OF q(1)] eq by auto
  show ?thesis
    by (rule inv_more[OF b _ left_pass[OF q(2) z e]], subst eq, rule pass_edge[OF a[unfolded eq] e pass])
qed

lemma inv_hit:
  assumes a: "search_ok s xs tags cursor" and ne: "xs\<noteq>[]"
    and ch: "(last xs,v)\<in>chosen cursor" and col: "tags!v\<noteq>0" "tags!v\<noteq>finished"
  shows "search_inv (Suc i) (tags!v,s,xs,tags,cursor)"
  using found_cycle[OF a ne ch col] col(1) by (simp add: search_inv_def)

definition id_cycle where
  "id_cycle ids \<longleftrightarrow> (\<exists>ys. simple_loop R ys \<and> (\<forall>e\<in>set ids. e<arc_count) \<and>
     map (\<lambda>e. (ef!e,et!e)) ids = edges_of ys)"

lemma chosen_id:
  assumes c: "(u,v)\<in>chosen cursor"
  shows "u<N" "cursor!u\<in>adj u" "cursor!u<length (eid True)" "ident (cursor!u)<arc_count"
     "(ef!(ident (cursor!u)),et!(ident (cursor!u))) = (u,v)"
proof -
  show u: "u<N" and e: "cursor!u\<in>adj u" using c unfolding chosen_def by auto
  show "cursor!u<length (eid True)" "ident (cursor!u)<arc_count"
    by (rule adj_limits[OF u e])+
  show "(ef!(ident (cursor!u)),et!(ident (cursor!u))) = (u,v)"
    using row[OF u e] c unfolding chosen_def by simp
qed

lemma output_facts:
  assumes out: "cycle_output j xs cursor"
  shows "0<j" "j\<le>length xs" "length xs\<le>N" "length cursor=Suc N"
    "\<And>u. u\<in>set (drop (j-1) xs) \<Longrightarrow> u<N \<and> cursor!u<length (eid True)"
    "id_cycle (map (\<lambda>u. ident (cursor!u)) (drop (j-1) xs))"
proof -
  let ?ys = "drop (j-1) xs"
  let ?zs = "?ys@[hd ?ys]"
  let ?id = "\<lambda>u. ident (cursor!u)"
  let ?f = "\<lambda>e. (ef!e,et!e)"
  show "0<j" "j\<le>length xs" "length xs\<le>N" "length cursor=Suc N" using out unfolding cycle_output_def by auto
  have l: "simple_loop (chosen cursor) ?zs" using out unfolding cycle_output_def Let_def by auto
  have path: "set (edges_of ?zs) \<subseteq> chosen cursor"
    using l by (simp add: simple_loop_def closed_walk_def Correctness.walk_def)
  have mem: "u<N \<and> cursor!u<length (eid True) \<and> ?id u<arc_count" if u: "u\<in>set ?ys" for u
  proof -
    have "u\<in>set (map fst (edges_of ?zs))" by (simp only: edge_sources butlast_snoc u)
    then obtain v where v: "(u,v)\<in>chosen cursor" using path by auto
    show ?thesis using chosen_id[OF v] by blast
  qed
  show "\<And>u. u\<in>set ?ys \<Longrightarrow> u<N \<and> cursor!u<length (eid True)" using mem by simp
  have original: "simple_loop R ?zs"
    using l unfolding simple_loop_def closed_walk_def Correctness.walk_def chosen_def by auto
  have z: "map ?f (map ?id (map fst (edges_of ?zs))) = map id (edges_of ?zs)"
  proof (simp only: map_map comp_def, rule map_cong[OF refl])
    fix x assume x: "x\<in>set (edges_of ?zs)"
    obtain u v where e: "x=(u,v)" by (cases x)
    have c: "(u,v)\<in>chosen cursor" using path x e by blast
    show "?f (?id (fst x)) = id x" by (simp add: e chosen_id(5)[OF c])
  qed
  have eq: "map ?f (map ?id ?ys) = edges_of ?zs" using z
    by (simp only: edge_sources butlast_snoc list.map_id)
  show "id_cycle (map ?id ?ys)" unfolding id_cycle_def
    by (intro exI[of _ ?zs] conjI original eq) (use mem in auto)
qed

end

end
