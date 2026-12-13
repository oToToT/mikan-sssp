section \<open>Directed balls and residual division\<close>
theory Residual
  imports Staged_Merge "Mikan_Math.Ball_Budget"
begin

locale directed_balls =
  fixes reaches_in :: "'v \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool"
  assumes compose: "\<And>x y z a b. reaches_in x a y \<Longrightarrow> reaches_in y b z \<Longrightarrow> reaches_in x (a+b) z"
begin

definition compact_at where
  "compact_at D s A \<longleftrightarrow> (\<forall>v\<in>A. reaches_in s (2*D) v \<and> reaches_in v (2*D) s)"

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

definition oriented_ball where
  "oriented_ball E c X s outward r = {v\<in>X.
    if outward then walk_radius E c X s r v else walk_radius E c X v r s}"

lemma ball_contains_center:
  assumes "s\<in>X"
  shows "s\<in>oriented_ball E c X s outward r"
proof -
  have "walk_radius E c X s r s" unfolding walk_radius_def by (intro exI[of _ "[s]"]) (use assms in simp)
  then show ?thesis using assms by (simp add: oriented_ball_def)
qed

lemma radius_mono:
  "walk_radius E c X x a y \<Longrightarrow> a\<le>b \<Longrightarrow> walk_radius E c X x b y"
  unfolding walk_radius_def by fastforce

lemma oriented_split:
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and s :: "'v" and outward :: bool
  assumes U: "U\<subseteq>X" and r: "r\<le>r'" "r+w\<le>Suc r'"
  defines "A \<equiv> U\<inter>oriented_ball E c X s outward r"
    and "B \<equiv> U\<inter>oriented_ball E c X s outward r'"
  shows "if outward then padded_split E c w U B (U-A) else padded_split E c w U (U-A) B"
proof -
  interpret D: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have ab: "A\<subseteq>B" unfolding A_def B_def oriented_ball_def using radius_mono[OF _ r(1)] by auto
  have part: "B\<union>(U-A)=U" using ab A_def B_def by blast
  have path: "walk_radius E c X (hd Q) (posc c Q) (last Q)"
    if q: "Correctness.walk E Q" "set Q\<subseteq>U" for Q
    unfolding walk_radius_def by (intro exI[of _ Q]) (use q U in blast)
  have width: "r+h\<le>r'" if "h<w" for h using r(2) that by arith
  show ?thesis
  proof (cases outward)
    case True
    have cross: "w \<le> posc c Q" if q: "Correctness.walk E Q" "set Q\<subseteq>U"
      "hd Q\<in>B-(U-A)" "last Q\<in>(U-A)-B" for Q
    proof (rule ccontr)
      assume bad: "\<not>w \<le> posc c Q"
      have start: "walk_radius E c X s r (hd Q)" using q(3) by (auto simp: A_def B_def oriented_ball_def True)
      have "walk_radius E c X s r' (last Q)" by (rule radius_mono[OF D.compose[OF start path[OF q(1,2)]] width]) (use bad in simp)
      then show False using q(4) U by (auto simp: B_def oriented_ball_def True)
    qed
    then show ?thesis using True part by (auto simp: padded_split_def)
  next
    case False
    have cross: "w \<le> posc c Q" if q: "Correctness.walk E Q" "set Q\<subseteq>U"
      "hd Q\<in>(U-A)-B" "last Q\<in>B-(U-A)" for Q
    proof (rule ccontr)
      assume bad: "\<not>w \<le> posc c Q"
      have finish: "walk_radius E c X (last Q) r s" using q(4) by (auto simp: A_def B_def oriented_ball_def False)
      have len: "posc c Q+r\<le>r'" using width[of "posc c Q"] bad by arith
      have "walk_radius E c X (hd Q) r' s" by (rule radius_mono[OF D.compose[OF path[OF q(1,2)] finish] len])
      then show False using q(3) U by (auto simp: B_def oriented_ball_def False)
    qed
    then show ?thesis using False part by (auto simp: padded_split_def sup_commute)
  qed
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
  show "balls.compact_at D s (opad\<inter>ipad)" unfolding balls.compact_at_def opad_def ipad_def oriented_ball_def
    using radius_mono[OF _ radii(1)] radius_mono[OF _ radii(2)] by auto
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
