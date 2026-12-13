section \<open>Budgeted ball searches with arbitrary ties\<close>
theory Budgeted_Trials
  imports Local_Division Residual
begin

text \<open>The binary heap is an abstract witness for the contents of the
  queue. Before a step, any chosen minimum can be made its root by swapping
  two records with the same key. Indexing the choice by the strictly decreasing
  search measure allows a different tie choice at each step. The swap is a
  mathematical witness.\<close>

lemma choose_heap_min:
  assumes ok: "heap_ok h" and i: "i<length h" and least: "\<And>j. j<length h \<Longrightarrow> fst (h!i) \<le> fst (h!j)"
  shows "heap_ok (swap h 0 i)" "mset (swap h 0 i) = mset h" "(swap h 0 i)!0 = h!i"
proof -
  have z: "0<length h" using i by arith
  have eq: "fst (h!0) = fst (h!i)" using heap_root_min[OF ok i] least[OF z] by simp
  have keys: "fst ((swap h 0 i)!j) = fst (h!j)" for j
    using eq nth_swap[OF z i, of j] by auto
  show "heap_ok (swap h 0 i)" using ok unfolding heap_ok_def
    by (simp add: keys)
  show "mset (swap h 0 i) = mset h" using z i by simp
  show "(swap h 0 i)!0 = h!i" using nth_swap[OF z i, of 0] by simp
qed

locale ball_queue = bsearch +
  fixes arrange :: "nat \<Rightarrow> helem list \<Rightarrow> helem list"
  assumes contents: "\<And>k h. mset (arrange k h) = mset h"
    and order: "\<And>k h. heap_ok h \<Longrightarrow> heap_ok (arrange k h)"
begin

definition select_queue :: "bstate \<Rightarrow> bstate" where
  "select_queue = (\<lambda>(lab,seen,h,pts,bud,inc). (lab,seen,arrange (length h+bud) h,pts,bud,inc))"

abbreviation "queue_step s \<equiv> bstep (select_queue s)"
abbreviation "queue_search \<equiv> while_option (\<lambda>s. \<not> bdone s) queue_step"

lemma select_inv:
  assumes inv: "binv b0 s"
  shows "binv b0 (select_queue s)"
proof -
  obtain lab seen h pts bud inc where eq: "s=(lab,seen,h,pts,bud,inc)" by (cases s)
  have same: "set (arrange (length h+bud) h) = set h" using contents[where h=h and k="length h+bud"] by (rule mset_eq_setD)
  have ok: "heap_ok h" using inv by (simp add: eq binv_def core_inv_def)
  have arranged: "heap_ok (arrange (length h+bud) h)" by (rule order[OF ok])
  show ?thesis using inv
    by (simp add: eq select_queue_def binv_def core_inv_def bsettled_def contents same ok arranged)
qed

lemma select_facts[simp]: "bmeasure (select_queue s) = bmeasure s"
  "bdone (select_queue s) = bdone s" "marks_le (select_queue s) = marks_le s"
proof -
  obtain lab seen h pts bud inc where eq: "s=(lab,seen,h,pts,bud,inc)" by (cases s)
  have len: "length (arrange (length h+bud) h) = length h" using arg_cong[OF contents[where h=h and k="length h+bud"], of size] by simp
  have emp: "(arrange (length h+bud) h = []) = (h=[])" using len by (cases h; cases "arrange (length h+bud) h") auto
  show "bmeasure (select_queue s) = bmeasure s" "bdone (select_queue s) = bdone s"
       "marks_le (select_queue s) = marks_le s"
    by (simp_all add: eq select_queue_def bmeasure_def bdone_def marks_le_def len emp)
qed

lemma queue_step_live:
  assumes I: "binv b0 s" and nd: "\<not> bdone s" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
  shows "(binv b0 (queue_step s) \<or> (\<exists>K. snd (snd (snd (snd (snd (queue_step s))))) = Some K
            \<and> ball_post b0 (fst (snd (snd (snd (queue_step s))))) (Some K)))
         \<and> bmeasure (queue_step s) < bmeasure s"
  using bstep_live[OF select_inv[OF I] _ md] nd by simp

theorem queue_search_post:
  assumes I: "binv b0 s0" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
  shows "\<exists>s'. queue_search s0 = Some s' \<and> ball_post b0 (fst (snd (snd (snd s')))) (snd (snd (snd (snd (snd s')))))"
proof -
  define P where "P = (\<lambda>s. binv b0 s \<or> (\<exists>K. snd (snd (snd (snd (snd s)))) = Some K
                              \<and> ball_post b0 (fst (snd (snd (snd s)))) (Some K)))"
  have live: "binv b0 s" if "P s" "\<not> bdone s" for s
  proof -
    obtain lab seen h pts bud inc where s: "s = (lab, seen, h, pts, bud, inc)" by (cases s)
    show ?thesis using that by (auto simp: P_def s bdone_def)
  qed
  have step: "P (queue_step s)" if "P s" "\<not> bdone s" for s
    using queue_step_live[OF live[OF that] that(2) md] by (simp add: P_def)
  have dec: "bmeasure (queue_step s) < bmeasure s" if "P s" "\<not> bdone s" for s
    using queue_step_live[OF live[OF that] that(2) md] by simp
  have wf: "wf {(t, s). (P s \<and> \<not> bdone s) \<and> t = queue_step s}"
    by (rule wf_subset[OF wf_measure[of bmeasure]]) (auto intro: dec)
  obtain s' where s': "queue_search s0 = Some s'"
    using wf_while_option_Some[OF wf, of s0] step I by (auto simp: P_def)
  have Ps': "P s' \<and> bdone s'"
    using while_option_rule[of P "\<lambda>s. \<not> bdone s" queue_step s0 s'] s' step I
      while_option_stop[of "\<lambda>s. \<not> bdone s" queue_step s0 s'] by (auto simp: P_def)
  obtain lab seen h pts bud inc where e: "s' = (lab, seen, h, pts, bud, inc)" by (cases s')
  have "ball_post b0 pts inc"
  proof (cases "binv b0 s'")
    case True
    then have "inc = None" "h = []" using Ps' by (auto simp: e binv_def bdone_def)
    then show ?thesis using bfinal True by (simp add: e)
  next
    case False then show ?thesis using Ps' by (auto simp: P_def e)
  qed
  then show ?thesis using s' e by simp
qed

theorem queue_search_complete:
  assumes I: "binv b0 s0" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
    and Q: "finite Q" "c \<in> Q" "\<And>u. u < N \<Longrightarrow> ok u \<Longrightarrow> u \<in> Q"
      "sum (\<lambda>v. mass ! v) Q \<le> b0"
  shows "\<exists>s'. queue_search s0 = Some s' \<and> snd (snd (snd (snd (snd s')))) = None"
proof -
  obtain s' where run: "queue_search s0 = Some s'" using queue_search_post[OF I md] by blast
  have step: "binv b0 (queue_step s)" if inv: "binv b0 s" and live: "\<not> bdone s" for s
    by (rule bstep_full[OF select_inv[OF inv] _ Q]) (use live in simp)
  have "binv b0 s'"
    using while_option_rule[of "binv b0" "\<lambda>s. \<not> bdone s" queue_step s0 s'] run I step by auto
  then show ?thesis using run by (auto simp: binv_def)
qed

lemma queue_search_marks:
  assumes "queue_search s = Some z" "marks_le s"
  shows "marks_le z"
  using while_option_rule[of marks_le "\<lambda>s. \<not> bdone s" queue_step s z] assms bstep_marks
  by auto

end

subsection \<open>Producing the residual divider's traces with a graph search\<close>

lemma oriented_ball_subgraph:
  "U\<subseteq>P \<Longrightarrow> oriented_ball E c U s out r\<subseteq>oriented_ball E c P s out r"
  unfolding oriented_ball_def walk_radius_def by fastforce

locale trace_divider = G: recursion V "(!) mass" L
  for V :: "nat set" and mass L +
  fixes E c D d and pts :: "bool\<Rightarrow>nat set\<Rightarrow>nat\<Rightarrow>helem list"
  assumes diam: "2\<le>d" "d\<le>4*card V"
    and traces: "\<And>U s out. U\<subseteq>V \<Longrightarrow> s\<in>U \<Longrightarrow> settled_balls E c U s out D mass (pts out U s)"
    and trace_mass: "\<And>U s out. U\<subseteq>V \<Longrightarrow> s\<in>U \<Longrightarrow> vol_pts mass (pts out U s)\<le>G.vol U"
begin

abbreviation "ball U s out \<equiv> oriented_ball E c U s out D"

abbreviation "large_balls P s \<equiv> (\<forall>out. G.vol P\<le>8*G.vol (ball P s out))"

lemma padded_mass:
  assumes ref: "padded_refinement E c w P cs" and P: "P\<subseteq>V"
  shows "G.vol P\<le>sum_list (map G.vol cs)"
  using ref P
proof (induction rule: padded_refinement.induct)
  case (split E c w P A B ls rs)
  have eq: "A\<union>B=P" using split.hyps(1) by (simp add: padded_split_def)
  have sub: "A\<subseteq>V" "B\<subseteq>V" using eq split.prems by blast+
  have le: "G.vol P\<le>G.vol A+G.vol B" using sum_Un_nat[OF G.finite_sub[OF sub(1)] G.finite_sub[OF sub(2)], of "(!) mass"]
    by (simp only: G.vol_def eq; arith)
  then show ?case using split.IH(1)[OF sub(1)] split.IH(2)[OF sub(2)] by simp
qed simp

end

locale queue_view =
  Q: ball_queue N st to eid cst "\<lambda>v. v\<in>U" mass s "int(2*D)" 1 arrange
  for N st to eid cst U mass s D arrange +
  fixes E :: "(nat\<times>nat) set" and c :: "nat\<Rightarrow>nat\<Rightarrow>int" and outward :: bool
  assumes region: "U\<subseteq>{..<N}" and source: "s\<in>U"
    and degrees: "\<And>v. v<N \<Longrightarrow> deg st v<mass!v"
    and arcs: "\<And>x y k. x\<in>U \<Longrightarrow> ((x,y,k)\<in>set Q.A) =
      (y\<in>U \<and> (if outward then (x,y)\<in>E else (y,x)\<in>E) \<and>
       k=int(nat(if outward then c x y else c y x)))"
begin

abbreviation "ovol \<equiv> sum ((!) mass) U"
abbreviation "qinit \<equiv> ((replicate N (0::int))[s:=0],(replicate N (0::nat))[s:=1],[(0::int,s)],[]::helem list,ovol,None::int option)"
definition points where "points = fst (snd (snd (snd (the (Q.queue_search qinit)))))"

lemma arc_walk_in_ball:
  assumes w: "is_arc_walk Q.A x p y" and x: "x\<in>U"
  shows "y\<in>oriented_ball E c U x outward (nat(walk_weight p))"
  using w x
proof (induction p arbitrary: x)
  case Nil then show ?case using ball_contains_center[where E=E and c=c] by simp
next
  case (Cons a p)
  obtain u v k where a: "a=(u,v,k)" by (cases a)
  have uv: "u=x" "(u,v,k)\<in>set Q.A" "is_arc_walk Q.A v p y" using Cons.prems by (auto simp: a)
  note arc=arcs[OF Cons.prems(2), of v k]
  have v: "v\<in>U" and k: "k=int(nat(if outward then c x v else c v x))" using arc uv by auto
  have tail: "y\<in>oriented_ball E c U v outward (nat(walk_weight p))" using Cons.IH[OF uv(3) v] .
  have wt: "nat(walk_weight (a#p))=nat k+nat(walk_weight p)" using k Q.A_walk_nonneg[OF uv(3)] by (simp add: a weight_Cons nat_add_distrib)
  interpret V: directed_balls "walk_radius E c U" by (rule walk_radius_directed)
  have edge: "walk_radius E c U i (nat(c i j)) j" if "i\<in>U" "j\<in>U" "(i,j)\<in>E" for i j
    unfolding walk_radius_def by (intro exI[of _ "[i,j]"]) (use that in auto)
  show ?case
  proof (cases outward)
    case True
    have step: "walk_radius E c U x (nat k) v" using edge[OF Cons.prems(2) v] uv arc k True by auto
    show ?thesis using tail V.compose[OF step] by (auto simp: wt oriented_ball_def True)
  next
    case False
    have step: "walk_radius E c U v (nat k) x" using edge[OF v Cons.prems(2)] uv arc k False by auto
    have yr: "walk_radius E c U y (nat(walk_weight p)) v" using tail by (simp add: oriented_ball_def False)
    have reach: "walk_radius E c U y (nat(walk_weight p)+nat k) x" by (rule V.compose[OF yr step])
    show ?thesis using tail reach by (auto simp: wt oriented_ball_def False add.commute)
  qed
qed

lemma ball_has_arc_walk:
  assumes walk: "Correctness.walk E R" and inU: "set R\<subseteq>U"
  shows "\<exists>p. (if outward then is_arc_walk Q.A (hd R) p (last R)
           else is_arc_walk Q.A (last R) p (hd R)) \<and> walk_weight p=int(posc c R)"
  using walk inU
proof (induction R rule: induct_list012)
  case (2 x) then show ?case by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
next
  case (3 x y ys)
  obtain p where p: "(if outward then is_arc_walk Q.A y p (last(y#ys)) else is_arc_walk Q.A (last(y#ys)) p y)"
    "walk_weight p=int(posc c (y#ys))" using 3 by (auto simp only: walk_simps list.sel set_ConsD; force)
  let ?k="int(nat(c x y))"
  have u: "x\<in>U" "y\<in>U" and e: "(x,y)\<in>E" using "3.prems" by auto
  have last: "last(x#y#ys)=last(y#ys)" by simp
  show ?case
  proof (cases outward)
    case True
    have arc: "(x,y,?k)\<in>set Q.A" using arcs[OF u(1), of y ?k] True e u by simp
    show ?thesis by (intro exI[of _ "(x,y,?k)#p"]) (use p True arc in \<open>simp add: weight_Cons last\<close>)
  next
    case False
    have arc: "(y,x,?k)\<in>set Q.A" using arcs[OF u(2), of x ?k] False e u by simp
    show ?thesis by (intro exI[of _ "p@[(y,x,?k)]"]) (use p False arc in \<open>simp add: walk_snoc_iff weight_snoc walk_weight_def last add.commute\<close>)
  qed
qed simp

lemma ball_distance:
  "oriented_ball E c U s outward r = {y\<in>U. Q.\<delta> y\<le>enat r}"
proof (rule set_eqI)
  fix y
  show "(y\<in>oriented_ball E c U s outward r)=(y\<in>{y\<in>U. Q.\<delta> y\<le>enat r})"
  proof
    assume ball: "y\<in>oriented_ball E c U s outward r"
    then obtain R where R: "Correctness.walk E R" "set R\<subseteq>U" "posc c R\<le>r"
      "if outward then hd R=s \<and> last R=y else hd R=y \<and> last R=s"
      by (auto simp: oriented_ball_def walk_radius_def split: if_splits)
    obtain p where p: "is_arc_walk Q.A s p y" "walk_weight p=int(posc c R)"
      using ball_has_arc_walk[OF R(1,2)] R(4) by (cases outward) auto
    have "Q.\<delta> y\<le>enat(posc c R)" using Q.\<delta>_le[OF p(1)] p(2) by simp
    also have "\<dots>\<le>enat r" using R(3) by simp
    finally show "y\<in>{y\<in>U. Q.\<delta> y\<le>enat r}" using ball by (simp add: oriented_ball_def)
  next
    assume y: "y\<in>{y\<in>U. Q.\<delta> y\<le>enat r}"
    then obtain k where k: "Q.\<delta> y=enat k" "k\<le>r" by (cases "Q.\<delta> y") auto
    obtain p where p: "is_arc_walk Q.A s p y" "nat(walk_weight p)=k" using Q.\<delta>_attained[OF k(1)] by blast
    show "y\<in>oriented_ball E c U s outward r" using arc_walk_in_ball[OF p(1) source] p(2) k(2) radius_mono unfolding oriented_ball_def by auto
  qed
qed

lemma completed_prefix:
  assumes post: "Q.ball_post b ps inc" and r: "r\<le>2*D" and ok: "\<not>inc_le inc (int r)"
  shows "set(map snd (upto (int r) ps))=oriented_ball E c U s outward r"
proof -
  note props=post[unfolded Q.ball_post_def]
  have upto: "set(upto (int r) ps)={p\<in>set ps. fst p\<le>int r}" by (rule sorted_upto) (use props in blast)
  have exact: "x<N" "0\<le>k" "Q.\<delta> x=enat(nat k)" if "(k,x)\<in>set ps" for k x using props that by auto
  have vertex: "x\<in>U" if "(k,x)\<in>set ps" for k x
    using Q.\<delta>_attained[OF exact(3)[OF that]] arc_walk_in_ball[OF _ source] unfolding oriented_ball_def by blast
  show ?thesis
  proof (unfold ball_distance, rule set_eqI, rule iffI)
    fix x assume "x\<in>set(map snd (upto (int r) ps))"
    then obtain k where k: "(k,x)\<in>set ps" "k\<le>int r" using upto by force
    show "x\<in>{y\<in>U. Q.\<delta> y\<le>enat r}" using exact(3)[OF k(1)] k(2) vertex[OF k(1)] by simp
  next
    fix x assume x: "x\<in>{y\<in>U. Q.\<delta> y\<le>enat r}"
    then obtain k where k: "Q.\<delta> x=enat k" "k\<le>r" by (cases "Q.\<delta> x") auto
    have xn: "x<N" using x region by auto
    have seen: "\<forall>x<N. \<forall>j. Q.\<delta> x=enat j \<longrightarrow> int j\<le>int(2*D) \<longrightarrow>
      (\<forall>K. inc=Some K \<longrightarrow> int j<K) \<longrightarrow> x\<in>image snd (set ps)" using props by blast
    have layer: "\<forall>K. inc=Some K \<longrightarrow> int k<K" using ok k(2) by (auto simp: inc_le_def)
    obtain l where l: "(l,x)\<in>set ps" using seen[rule_format, OF xn k(1)] k(2) r layer by force
    have "l=int k" using exact(2,3)[OF l] k(1) by simp
    then show "x\<in>set(map snd (upto (int r) ps))" using l k(2) upto by force
  qed
qed

theorem points_correct:
  "settled_balls E c U s outward D mass points" "vol_pts mass points\<le>ovol"
proof -
  have I: "Q.binv ovol qinit" by (rule Q.binit) simp_all
  have finite: "finite U" using finite_subset[OF region] by simp
  obtain z where z: "Q.queue_search qinit=Some z" and post: "Q.ball_post ovol (fst(snd(snd(snd z)))) (snd(snd(snd(snd(snd z)))))"
    using Q.queue_search_post[OF I degrees] by blast
  have complete: "snd(snd(snd(snd(snd z))))=None"
    using Q.queue_search_complete[OF I degrees finite source] z by auto
  have pp: "Q.ball_post ovol points None" using post by (simp only: points_def z option.sel complete)
  note props=pp[unfolded Q.ball_post_def]
  show "vol_pts mass points\<le>ovol" using props by (simp add: vol_pts_def)
  show "settled_balls E c U s outward D mass points"
  proof
    show "s\<in>U" using source .
    show "0<mass!s" using degrees[OF Q.c] by arith
    show "finite U" by (rule finite)
    show "distinct(map snd points)" using props by blast
    fix r assume r: "r\<le>2*D"
    show "set(map snd (upto (int r) points))=oriented_ball E c U s outward r"
      by (rule completed_prefix[OF pp r]) (simp add: inc_le_def)
  qed
qed

end

text \<open>Use the same pair of CSR arrays for every residual subgraph.
  Only the vertex-membership predicate and center change. The search
  below uses its full local budget to specify the structural divider.\<close>

locale csr_regions =
  G: recursion V "(!) mass" L
  for V :: "nat set" and mass L +
  fixes N :: nat and st to eid :: "bool\<Rightarrow>nat list" and cst :: "int list"
    and E :: "(nat\<times>nat) set" and c :: "nat\<Rightarrow>nat\<Rightarrow>int" and D d :: nat
    and arrange :: "nat\<Rightarrow>helem list\<Rightarrow>helem list"
  assumes region: "V\<subseteq>{..<N}" and diam: "2\<le>d" "d\<le>4*card V"
    and csr: "\<And>out. length(st out)=Suc N" "\<And>out. sorted(st out)"
      "\<And>out. st out!N=length(to out)" "\<And>out. length(eid out)=length(to out)"
      "\<And>out i. i<length(to out) \<Longrightarrow> to out!i<N \<and> eid out!i<length cst"
    and degree: "\<And>out x. x<N \<Longrightarrow> deg(st out) x<mass!x"
    and entries: "\<And>out x y k. x\<in>V \<Longrightarrow> y\<in>V \<Longrightarrow>
      (\<exists>i\<in>set(out_edges (st out) x). y=(to out)!i \<and> k=max 0 (cst!((eid out)!i))) =
      ((if out then (x,y)\<in>E else (y,x)\<in>E) \<and> k=int(nat(if out then c x y else c y x)))"
    and arrange: "\<And>k h. mset(arrange k h)=mset h" "\<And>k h. heap_ok h \<Longrightarrow> heap_ok(arrange k h)"
begin

lemma view:
  assumes U: "U\<subseteq>V" and s: "s\<in>U"
  shows "queue_view N (st out) (to out) (eid out) cst U mass s D arrange E c out"
proof -
  have us: "U\<subseteq>{..<N}" using U region by blast
  have sn: "s<N" using us s by auto
  interpret B: bsearch N "st out" "to out" "eid out" cst "\<lambda>v. v\<in>U" mass s "int(2*D)" 1
    by unfold_locales (use csr sn in auto)
  show ?thesis
  proof
    show "mset (arrange k h)=mset h" "heap_ok h \<Longrightarrow> heap_ok(arrange k h)" for k h using arrange by blast+
    show "U\<subseteq>{..<N}" by (rule us)
    show "s\<in>U" by (rule s)
    show "deg(st out) x<mass!x" if "x<N" for x by (rule degree[OF that])
    fix x y k assume x: "x\<in>U"
    have xv: "x\<in>V" and xn: "x<N" using U us x by auto
    show "((x,y,k)\<in>set B.A)=(y\<in>U \<and> (if out then (x,y)\<in>E else (y,x)\<in>E) \<and>
      k=int(nat(if out then c x y else c y x)))"
    proof (cases "y\<in>U")
      case True
      have yv: "y\<in>V" using U True by blast
      show ?thesis using entries[OF xv yv, where out=out and k=k] True xn unfolding B.in_A B.blen_def by blast
    next
      case False then show ?thesis unfolding B.in_A by blast
    qed
  qed
qed

abbreviation "points out U s \<equiv> queue_view.points N (st out) (to out) (eid out) cst U mass s D arrange"

lemma region_points:
  assumes "U\<subseteq>V" "s\<in>U"
  shows "settled_balls E c U s out D mass (points out U s)"
    "vol_pts mass (points out U s)\<le>G.vol U"
proof -
  interpret B: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF assms])
  show "settled_balls E c U s out D mass (points out U s)" by (rule B.points_correct(1))
  show "vol_pts mass (points out U s)\<le>G.vol U" using B.points_correct(2) unfolding G.vol_def .
qed

sublocale divider: trace_divider V mass L E c D d points
  apply (rule trace_divider.intro[OF G.recursion_axioms])
  by (rule trace_divider_axioms.intro; (rule diam | rule region_points; assumption)+)

end

subsection \<open>Interrupted searches at the inherited residual radius\<close>

context ball_queue
begin

theorem queue_stopped_layer:
  assumes I: "binv b z" and run: "queue_search z=Some (lab',seen',h',pts',bud',Some k)"
  shows "b<layer_volume k"
proof -
  define P where "P z \<longleftrightarrow> binv b z \<or> (\<exists>k. snd(snd(snd(snd(snd z))))=Some k \<and> b<layer_volume k)" for z
  have step: "P (queue_step z)" if p: "P z" and live: "\<not>bdone z" for z
  proof -
    have sel: "P(select_queue z)" using p select_inv[of b z] by (cases z) (auto simp: P_def select_queue_def)
    obtain lab seen h ps bud inc where eq: "select_queue z=(lab,seen,h,ps,bud,inc)" by (cases "select_queue z")
    have active: "\<not>bdone (select_queue z)" using live by simp
    have ne: "h\<noteq>[]" and none: "inc=None" using active by (auto simp: eq bdone_def)
    have J: "binv b (lab,seen,h,ps,bud,None)" using sel by (simp add: eq none P_def)
    obtain a v where hk: "h!0=(a,v)" by (cases "h!0")
    show ?thesis
    proof (cases "a=lab!v")
      case False then show ?thesis using bstep_stale(1)[OF J ne hk] by (simp add: eq none P_def)
    next
      case hit: True
      show ?thesis
      proof (cases "bud<mass!v")
        case True then show ?thesis using stopped_layer[OF J ne hk hit True] bstep_stop(1)[OF J ne hk hit True] by (simp add: eq none P_def)
      next
        case False then show ?thesis using bstep_settle(1)[OF J ne hk hit] by (simp add: eq none P_def)
      qed
    qed
  qed
  have "P (lab',seen',h',pts',bud',Some k)" using run while_option_rule[where P=P] I step by (metis P_def)
  then show ?thesis by (simp add: P_def binv_def)
qed

end

lemma complete_prefix_count:
  assumes dist: "distinct(map snd ps)" and set: "set(map snd (upto r ps))=A"
  shows "length(upto r ps)=card A" "vol_pts mass (upto r ps)=sum ((!) mass) A"
proof -
  have prefix: "ps=upto r ps@dropWhile (\<lambda>(k,x). k\<le>r) ps" by (simp add: upto_def)
  have dis: "distinct(map snd (upto r ps))" using dist by (subst (asm) prefix; simp only: map_append distinct_append; blast)
  show "length(upto r ps)=card A" using distinct_card[OF dis] set by simp
  have eq: "vol_pts mass zs=sum_list(map ((!) mass) (map snd zs))" for zs by (induction zs) (auto simp: vol_pts_def)
  show "vol_pts mass (upto r ps)=sum ((!) mass) A" unfolding eq using sum_list_distinct_conv_sum_set[OF dis, of "(!) mass"] set by simp
qed

context queue_view
begin

abbreviation "start b \<equiv> ((replicate N (0::int))[s:=0],(replicate N (0::nat))[s:=1],[(0::int,s)],[]::helem list,b,None::int option)"
definition settled where "settled b = the(Q.queue_search (start b))"
abbreviation "records b \<equiv> fst(snd(snd(snd(settled b))))"
abbreviation "cutoff b \<equiv> snd(snd(snd(snd(snd(settled b)))))"

lemma budget_post:
 "Q.queue_search(start b)=Some(settled b)" "Q.ball_post b (records b) (cutoff b)"
proof -
  have init: "Q.binv b (start b)" by (rule Q.binit) simp_all
  show "Q.queue_search(start b)=Some(settled b)" "Q.ball_post b (records b) (cutoff b)"
    using Q.queue_search_post[OF init degrees] unfolding settled_def by auto
qed

lemma budget_at_cap:
  assumes cap: "ovol\<le>b"
  shows "cutoff b=None"
proof -
  have init: "Q.binv b (start b)" by (rule Q.binit) simp_all
  have finite: "finite U" using finite_subset[OF region] by simp
  show ?thesis using Q.queue_search_complete[OF init degrees finite source _ cap] budget_post(1)[of b] by auto
qed

lemma full_post: "Q.ball_post ovol points None"
  using budget_post(2)[of ovol] budget_at_cap[OF order_refl] by (simp only: settled_def points_def)

end

fun double_until where
  "double_until T attempt 0 b=(None,b,0)"
| "double_until T attempt (Suc k) b=(case attempt b of Some r \<Rightarrow> (Some r,b,2*b)
    | None \<Rightarrow> (case double_until T attempt k (min (2*b) T) of (a,last_budget,spent) \<Rightarrow> (a,last_budget,2*b+spent)))"

end
