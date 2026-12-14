section \<open>Directed balls and residual division\<close>
theory Residual
  imports Staged_Merge "Mikan_Math.Ball_Budget"
begin

locale directed_balls =
  fixes reaches_in :: "'v \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool"
  assumes compose: "\<And>x y z a b. reaches_in x a y \<Longrightarrow> reaches_in y b z \<Longrightarrow> reaches_in x (a+b) z"
begin

definition compact_at where
  "compact_at D s A \<longleftrightarrow> (\<forall>v\<in>A. reaches_in s (4*D) v \<and> reaches_in v (4*D) s)"

end

definition walk_radius where
  "walk_radius E c X x r y \<longleftrightarrow> (\<exists>p. Correctness.walk E p \<and> set p\<subseteq>X
    \<and> hd p=x \<and> last p=y \<and> posc c p \<le> r)"

lemma walk_radius_directed: "directed_balls (walk_radius E c X)"
proof
  fix x y z a b
  assume xy: "walk_radius E c X x a y" and yz: "walk_radius E c X y b z"
  obtain p where p: "Correctness.walk E p" "set p\<subseteq>X" "hd p=x" "last p=y" "posc c p\<le>a"
    using xy unfolding walk_radius_def by blast
  obtain q where q: "Correctness.walk E q" "set q\<subseteq>X" "hd q=y" "last q=z" "posc c q\<le>b"
    using yz unfolding walk_radius_def by blast
  obtain ps where ps: "p=ps@[y]" using p(1,4) by (cases p rule: rev_cases) auto
  obtain qs where qs: "q=y#qs" using q(1,3) by (cases q) auto
  have steps: "posc c (ps@y#qs) \<le> a+b" by (subst posc_append, rule add_mono) (use p(5) q(5) in \<open>simp_all only: ps qs\<close>)
  have path: "Correctness.walk E (ps@y#qs)" by (subst walk_append) (use p(1) q(1) in \<open>simp only: ps qs\<close>)
  have head: "hd (ps@y#qs)=x" using p(3) ps by (cases ps) auto
  have endpt: "last (ps@y#qs)=z" using q(4) qs by simp
  show "walk_radius E c X x (a+b) z" unfolding walk_radius_def
    using p(2) q(2) ps qs steps path head endpt by (intro exI[of _ "ps@y#qs"]) auto
qed

subsection \<open>Directed padding for local cuts\<close>

text \<open>Labels are extended in traversal order. In particular an inward
  search appends an edge of the reversed graph. The relation below
  keeps the attained label, without imposing minimality.\<close>

inductive clock_reach :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> bool \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> bool"
  for E c X s out where
  seed: "s\<in>X \<Longrightarrow> clock_reach E c X s out s 0"
| extend: "clock_reach E c X s out x t \<Longrightarrow> y\<in>X \<Longrightarrow> (if out then (x,y)\<in>E else (y,x)\<in>E) \<Longrightarrow>
    clock_reach E c X s out y (arrival t (nat (if out then c x y else c y x)))"

lemma clock_vertex: "clock_reach E c X s out v t \<Longrightarrow> v\<in>X"
  by (auto elim: clock_reach.cases)

definition oriented_ball where
  "oriented_ball E c X s out r = {v\<in>X. \<exists>t\<le>r. clock_reach E c X s out v t}"

lemma ball_contains_center:
  assumes "s\<in>X"
  shows "s\<in>oriented_ball E c X s outward r"
  unfolding oriented_ball_def by (auto intro!: assms exI[of _ 0] clock_reach.seed)

lemma radius_mono:
  "walk_radius E c X x a y \<Longrightarrow> a\<le>b \<Longrightarrow> walk_radius E c X x b y"
  unfolding walk_radius_def by fastforce

lemma ball_radius_mono:
  "r\<le>r' \<Longrightarrow> oriented_ball E c X s out r \<subseteq> oriented_ball E c X s out r'"
  unfolding oriented_ball_def by (blast intro: order_trans)

lemma ball_edge:
  assumes x: "x\<in>oriented_ball E c X s out r" and y: "y\<in>X"
    and edge: "if out then (x,y)\<in>E else (y,x)\<in>E"
  shows "y\<in>oriented_ball E c X s out (r + nat (if out then c x y else c y x))"
proof -
  obtain t where t: "t\<le>r" "clock_reach E c X s out x t" using x unfolding oriented_ball_def by blast
  note step = clock_reach.extend[OF t(2) y edge]
  show ?thesis unfolding oriented_ball_def
    by (rule CollectI, rule conjI[OF y], rule exI, rule conjI[OF _ step],
        rule order_trans[OF arrival_upper add_right_mono[OF t(1)]])
qed

lemma clock_stretch:
  assumes a: "clock_reach E c X s out v t"
  shows "if out then walk_radius E c X s (2*t) v else walk_radius E c X v (2*t) s"
  using a
proof induction
  case seed
  have "walk_radius E c X s (2*0) s" unfolding walk_radius_def
    by (intro exI[of _ "[s]"]) (use seed in simp)
  then show ?case by simp
next
  case (extend x t y)
  interpret D: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have x: "x\<in>X" by (rule clock_vertex[OF extend.hyps(1)])
  have edge: "walk_radius E c X u (nat (c u v)) v"
    if "u\<in>X" "v\<in>X" "(u,v)\<in>E" for u v
    unfolding walk_radius_def by (intro exI[of _ "[u,v]"]) (use that in auto)
  show ?case
  proof (cases out)
    case True
    have a: "walk_radius E c X s (2*t) x" and e: "(x,y)\<in>E" using extend True by auto
    note j = radius_mono[OF D.compose[OF a edge[OF x extend.hyps(2) e]] arrival_lower]
    show ?thesis using j True by simp
  next
    case False
    have a: "walk_radius E c X x (2*t) s" and e: "(y,x)\<in>E" using extend False by auto
    have j: "walk_radius E c X y (2*arrival t (nat(c y x))) s"
      by (rule radius_mono[OF D.compose[OF edge[OF extend.hyps(2) x e] a]])
         (simp only: add.commute[of "nat (c y x)"] arrival_lower)
    show ?thesis using j False by simp
  qed
qed

lemma oriented_stretch:
  assumes hit: "v \<in> oriented_ball E c X s out r" and width: "2*r \<le> z"
  shows "if out then walk_radius E c X s z v else walk_radius E c X v z s"
proof -
  obtain t where t: "t\<le>r" "clock_reach E c X s out v t" using hit unfolding oriented_ball_def by blast
  have tw: "2*t \<le> z" using t width by arith
  show ?thesis using clock_stretch[OF t(2)] by (cases out) (auto intro: radius_mono[OF _ tw])
qed

lemma ball_walk:
  assumes walk: "Correctness.walk E Q" and sub: "set Q \<subseteq> X"
    and start: "(if out then hd Q else last Q) \<in> oriented_ball E c X s out r"
  shows "(if out then last Q else hd Q) \<in> oriented_ball E c X s out (r + posc c Q)"
  using assms
proof (induction Q arbitrary: r rule: induct_list012)
  case 1 then show ?case by simp
next
  case (2 x) then show ?case by (cases out) simp_all
next
  case (3 x y ys)
  have xy: "x\<in>X" "y\<in>X" "(x,y)\<in>E" and rest: "Correctness.walk E (y#ys)" "set (y#ys) \<subseteq> X"
    using "3.prems" by auto
  show ?case
  proof (cases out)
    case True
    have a: "x \<in> oriented_ball E c X s True r" using "3.prems"(3) True by simp
    have b: "y \<in> oriented_ball E c X s True (r+nat(c x y))"
      using ball_edge[OF a xy(2)] xy(3) by simp
    show ?thesis using "3.IH"(2)[OF rest, of "r+nat(c x y)"] True b by (simp add: add.assoc)
  next
    case False
    have b: "y \<in> oriented_ball E c X s False (r + posc c (y#ys))"
      using "3.IH"(2)[OF rest, of r] False "3.prems"(3) by simp
    show ?thesis using ball_edge[OF b xy(1)] xy(3) False by (simp add: add_ac)
  qed
qed

lemma oriented_split:
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and s :: "'v" and outward :: bool
  assumes U: "U\<subseteq>X" and r: "r\<le>r'" "r+w\<le>Suc r'"
  defines "A \<equiv> U\<inter>oriented_ball E c X s outward r"
    and "B \<equiv> U\<inter>oriented_ball E c X s outward r'"
  shows "if outward then padded_split E c w U B (U-A) else padded_split E c w U (U-A) B"
proof -
  have ab: "A\<subseteq>B" unfolding A_def B_def by (rule inf_mono[OF order_refl ball_radius_mono[OF r(1)]])
  have part: "B\<union>(U-A)=U" using ab A_def B_def by blast
  have cross: "w \<le> posc c Q" if q: "Correctness.walk E Q" "set Q\<subseteq>U"
      "(if outward then hd Q else last Q) \<in> B-(U-A)"
      "(if outward then last Q else hd Q) \<in> (U-A)-B" for Q
  proof (rule ccontr)
    assume bad: "\<not>w \<le> posc c Q"
    have len: "r+posc c Q\<le>r'" using r(2) bad by arith
    have a: "(if outward then hd Q else last Q) \<in> oriented_ball E c X s outward r"
      using q(3) unfolding A_def B_def by blast
    note b = ball_walk[OF q(1) subset_trans[OF q(2) U] a]
    show False using subsetD[OF ball_radius_mono[OF len] b] q(4) unfolding B_def by blast
  qed
  show ?thesis using cross part by (cases outward) (auto simp: padded_split_def sup_commute)
qed

text \<open>The local heavy divider first takes the outward split and then
  splits its pad inward. Its middle child retains the center needed by a
  residual restart. All balls use the same ambient graph.\<close>

lemma heavy_padded_division:
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and s :: "'v" and X :: "'v set"
  assumes widths: "ro\<le>po" "ro+w\<le>Suc po" "ri\<le>pin" "ri+w\<le>Suc pin"
    and radii: "po\<le>2*D" "pin\<le>2*D"
  defines "ocore \<equiv> oriented_ball E c X s True ro" and "opad \<equiv> oriented_ball E c X s True po"
    and "icore \<equiv> oriented_ball E c X s False ri" and "ipad \<equiv> oriented_ball E c X s False pin"
  shows "padded_refinement E c w X [opad-icore,opad\<inter>ipad,X-ocore]"
    "directed_balls.compact_at (walk_radius E c X) D s (opad\<inter>ipad)"
proof -
  have subs: "ocore\<subseteq>X" "opad\<subseteq>X" "icore\<subseteq>X" "ipad\<subseteq>X" by (auto simp: ocore_def opad_def icore_def ipad_def oriented_ball_def)
  have out: "padded_split E c w X opad (X-ocore)"
    using oriented_split[where s=s and c=c and E=E and outward=True, OF subset_refl[of X] widths(1,2)]
    subs by (simp add: opad_def ocore_def inf_absorb2)
  have diff: "opad-(opad\<inter>oriented_ball E c X s False ri) = opad-icore" unfolding icore_def by blast
  have inward: "padded_split E c w opad (opad-icore) (opad\<inter>ipad)"
    using oriented_split[where s=s and c=c and E=E and outward=False, OF subs(2) widths(3,4)]
    by (simp add: ipad_def diff)
  have splitB: "padded_refinement E c w opad [opad-icore,opad\<inter>ipad]"
    using padded_refinement.split[OF inward padded_refinement.leaf padded_refinement.leaf] by simp
  show "padded_refinement E c w X [opad-icore,opad\<inter>ipad,X-ocore]"
    using padded_refinement.split[OF out splitB padded_refinement.leaf] by simp
  interpret balls: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  show "balls.compact_at D s (opad\<inter>ipad)" unfolding balls.compact_at_def opad_def ipad_def
    using oriented_stretch[where out=True and r=po and z="4*D"]
      oriented_stretch[where out=False and r=pin and z="4*D"] radii
    by (auto; fastforce)
qed

subsection \<open>Residual division at a fixed inherited width\<close>

text \<open>Each local divider returns ordered children and optionally a center
  for its compact child. Compact children are terminal. After eight ordinary
  divisions a branch has at most half its starting mass, so eight times the
  cutoff exponent suffices at every input size.\<close>

datatype 'v residual = Residual_Leaf "'v set" "'v option" | Residual_Split "'v set" "'v residual list"

fun frontier where
  "frontier (Residual_Leaf A s)=[(A,s)]"
| "frontier (Residual_Split A cs)=concat (map frontier cs)"

fun expanded_work where
  "expanded_work vol (Residual_Leaf A s)=0"
| "expanded_work vol (Residual_Split A cs)=vol A + sum_list (map (expanded_work vol) cs)"

definition frontier_mass where
  "frontier_mass vol tr = sum_list (map (vol o fst) (frontier tr))"

lemma mass_split[simp]:
  "frontier_mass vol (Residual_Split A cs) = sum_list (map (frontier_mass vol) cs)"
  unfolding frontier_mass_def by (induction cs) auto

fun divide_to_cutoff where
  "divide_to_cutoff X vol tau split_piece 0 A s = Residual_Leaf A s"
| "divide_to_cutoff X vol tau split_piece (Suc k) A s =
    (if s\<noteq>None \<or> 2^tau*vol A\<le>vol X then Residual_Leaf A s
     else Residual_Split A (map (\<lambda>(B,q). divide_to_cutoff X vol tau split_piece k B q) (split_piece A)))"

locale residual_division =
  fixes X :: "'v set" and vol :: "'v set \<Rightarrow> nat" and tau t :: nat
    and E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int"
    and compact :: "'v \<Rightarrow> 'v set \<Rightarrow> bool"
    and divide :: "'v set \<Rightarrow> ('v set \<times> 'v option) list"
  assumes parts: "\<And>A. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> padded_refinement E c t A (map fst (divide A))"
    and sub: "\<And>A B s. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> (B,s)\<in>set (divide A) \<Longrightarrow> B\<subseteq>A"
    and shrink: "\<And>A B. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> (B,None)\<in>set (divide A) \<Longrightarrow> 8*vol B\<le>7*vol A"
    and center: "\<And>A B s. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> (B,Some s)\<in>set (divide A) \<Longrightarrow> s\<in>B \<and> compact s B"
    and covers_mass: "\<And>A. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> vol A\<le>sum_list (map (vol o fst) (divide A))"
begin

definition divide_residual where "divide_residual = divide_to_cutoff X vol tau divide"

lemma divide_residual_eqs[simp]:
  "divide_residual 0 A s = Residual_Leaf A s"
  "divide_residual (Suc k) A s =
    (if s\<noteq>None \<or> 2^tau*vol A\<le>vol X then Residual_Leaf A s
     else Residual_Split A (map (\<lambda>(B,q). divide_residual k B q) (divide A)))"
  by (simp_all only: divide_residual_def divide_to_cutoff.simps)

lemma depth_cutoff:
  fixes m M :: nat
  assumes small: "8^(8*tau)*m \<le> 7^(8*tau)*M"
  shows "2^tau*m \<le> M"
proof -
  have eight: "(2::nat)*7^8 \<le> 8^8" by simp
  have "(7::nat)^(8*tau)*2^tau = (2*7^8)^tau" by (simp only: power_mult power_mult_distrib; rule mult.commute)
  also have "\<dots> \<le> (8^8::nat)^tau" by (intro power_mono eight) simp
  also have "\<dots> = (8::nat)^(8*tau)" by (simp only: power_mult)
  finally have "7^(8*tau)*2^tau \<le> (8::nat)^(8*tau)" .
  from mult_le_mono1[OF this, of m] small have "7^(8*tau)*(2^tau*m) \<le> 7^(8*tau)*M" by (simp only: mult.assoc; linarith)
  then show ?thesis by simp
qed

lemma residual_leaves:
  assumes A: "A\<subseteq>X" and levels: "k+j=8*tau"
    and budget: "s=None \<Longrightarrow> 8^j*vol A \<le> 7^j*vol X"
    and ctr: "\<And>u. s=Some u \<Longrightarrow> u\<in>A \<and> compact u A"
  shows "\<forall>(B,q)\<in>set (frontier (divide_residual k A s)).
    B\<subseteq>A \<and> (vol X<2^tau*vol B \<longrightarrow> (\<exists>u. q=Some u \<and> u\<in>B \<and> compact u B))"
  using A levels budget ctr
proof (induction k arbitrary: j A s)
  case 0
  have small: "2^tau*vol A \<le> vol X" if "s=None"
    by (rule depth_cutoff) (use "0.prems"(2,3) that in simp)
  show ?case using small "0.prems"(4) by (cases s) auto
next
  case (Suc k)
  show ?case
  proof (cases "s\<noteq>None \<or> 2^tau*vol A\<le>vol X")
    case True then show ?thesis using Suc.prems(4) by (cases s) auto
  next
    case False
    have big: "vol X<2^tau*vol A" and plain: "s=None" using False by auto
    have levels': "k+Suc j=8*tau" using Suc.prems(2) by simp
    have outer: "8^j*vol A \<le> 7^j*vol X" by (rule Suc.prems(3)[OF plain])
    have each: "D\<subseteq>A \<and> (vol X<2^tau*vol D \<longrightarrow> (\<exists>u. z=Some u \<and> u\<in>D \<and> compact u D))"
      if b: "(B,q)\<in>set (divide A)" and mem: "(D,z)\<in>set (frontier (divide_residual k B q))" for B q D z
    proof -
      have ba: "B\<subseteq>A" by (rule sub[OF Suc.prems(1) big b])
      have child: "8^(Suc j)*vol B \<le> 7^(Suc j)*vol X" if none: "q=None"
      proof -
        have bw: "8*vol B \<le> 7*vol A" by (rule shrink[OF Suc.prems(1) big]) (use b none in simp)
        have "(8^j)*(8*vol B) \<le> (8^j)*(7*vol A)" by (rule mult_le_mono2[OF bw])
        also have "\<dots> = 7*(8^j*vol A)" by (simp add: algebra_simps)
        also have "\<dots> \<le> 7*(7^j*vol X)" by (rule mult_le_mono2[OF outer])
        finally show ?thesis by (simp add: algebra_simps)
      qed
      have bx: "B\<subseteq>X" using ba Suc.prems by blast
      have center': "u\<in>B \<and> compact u B" if "q=Some u" for u by (rule center[OF Suc.prems(1) big]) (use b that in simp)
      show ?thesis using bspec[OF Suc.IH[where s=q, OF bx levels' child center'] mem] ba by auto
    qed
    show ?thesis using False each by (fastforce split: prod.splits)
  qed
qed

lemma residual_work:
  assumes A: "A\<subseteq>X"
  shows "vol A \<le> frontier_mass vol (divide_residual k A s) \<and>
    expanded_work vol (divide_residual k A s) \<le> k*frontier_mass vol (divide_residual k A s)"
  using A
proof (induction k arbitrary: A s)
  case 0 show ?case by (simp add: frontier_mass_def)
next
  case (Suc k)
  show ?case
  proof (cases "s\<noteq>None \<or> 2^tau*vol A\<le>vol X")
    case True then show ?thesis by (simp add: frontier_mass_def)
  next
    case False
    have big: "vol X<2^tau*vol A" using False by simp
    let ?kids = "divide A"
    let ?tree = "\<lambda>p. divide_residual k (fst p) (snd p)"
    let ?m = "\<lambda>p. frontier_mass vol (?tree p)"
    let ?w = "\<lambda>p. expanded_work vol (?tree p)"
    have bx: "fst p\<subseteq>X" if p: "p\<in>set ?kids" for p
    proof -
      have "fst p\<subseteq>A" by (rule sub[OF Suc.prems big, of "fst p" "snd p"]) (use p in simp)
      then show ?thesis using Suc.prems by blast
    qed
    have m: "sum_list (map (vol o fst) ?kids) \<le> sum_list (map ?m ?kids)"
      by (rule sum_list_mono) (use Suc.IH[OF bx] in auto)
    have w: "sum_list (map ?w ?kids) \<le> sum_list (map (\<lambda>p. k*?m p) ?kids)"
      by (rule sum_list_mono) (use Suc.IH[OF bx] in auto)
    have root: "vol A \<le> sum_list (map ?m ?kids)" using covers_mass[OF Suc.prems big] m by simp
    have tot: "vol A+sum_list (map ?w ?kids) \<le> sum_list (map ?m ?kids)+k*sum_list (map ?m ?kids)"
      using add_mono[OF root w] by (simp only: sum_list_const_mult)
    show ?thesis using root tot False by (simp add: comp_def case_prod_unfold)
  qed
qed

end

end
