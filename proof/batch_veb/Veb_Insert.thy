section \<open>Inserting a new distance index\<close>
theory Veb_Insert
  imports Veb_Update
begin

text \<open>Fuel counts nontrivial levels. At width one we need no
  fuel. A fresh cluster is filled by one store, so the summary is
  the only possible recursive call in that branch.\<close>

definition vput_step where
  "vput_step rec z p w x a =
    (if w=1 \<or> a!p=z then a[vslot p w x:=x]
     else let y = max x (a!p); i = y div vbase w; j = y mod vbase w;
              q = vchild p w i;
              c = (if vfirst z q (vlo w) a = z then
                     rec (Suc p) (vhi w) i (a[vslot q (vlo w) j:=j])
                   else rec q (vlo w) j a)
          in c[p:=min x (a!p)])"

primrec vput :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "vput 0 z = (\<lambda>p w x a. a[p+x:=x])"
| "vput (Suc k) z = vput_step (vput k z) z"

lemma vput_base:
  assumes rep: "vrep z p 1 S a" and x: "x < (2::nat)^1"
  shows "vresult z p 1 a (insert x S) (a[p+x:=x])"
proof -
  have "x=0 \<or> x=1" using x by (simp; arith)
  then show ?thesis using rep unfolding vrep_one vframe_def vspace_one
    by (auto simp: nth_list_update)
qed

lemma vput_split:
  fixes S :: "nat set"
  assumes fin: "finite S" and ne: "S \<noteq> {}" and fresh: "x \<notin> S"
  shows "vrest (insert x S) = insert (max x (Min S)) (vrest S)"
    "max x (Min S) \<in> insert x S" "max x (Min S) \<notin> vrest S"
    "vmark z (insert x S) = min x (Min S)"
proof -
  have m: "Min S \<in> S" by (rule Min_in[OF fin ne])
  have eq: "Min (insert x S) = min x (Min S)" by (rule Min_insert[OF fin ne])
  show "vrest (insert x S) = insert (max x (Min S)) (vrest S)"
    using m fresh unfolding eq min_def max_def by auto
  show "max x (Min S) \<in> insert x S" "max x (Min S) \<notin> vrest S"
    using m fresh by (auto simp: max_def)
  show "vmark z (insert x S) = min x (Min S)" by (simp add: vmark_def eq)
qed

lemma vput_step_correct:
  assumes rep: "vrep z p w S a" and x: "x < (2::nat)^w" and fresh: "x \<notin> S"
    and call: "\<And>p' w' T b y. w' = vlo w \<or> w' = vhi w \<Longrightarrow> vrep z p' w' T b \<Longrightarrow>
       y < 2^w' \<Longrightarrow> y \<notin> T \<Longrightarrow> vresult z p' w' b (insert y T) (rec p' w' y b)"
  shows "vresult z p w a (insert x S) (vput_step rec z p w x a)"
proof (cases "w=1")
  case True
  then show ?thesis using vput_base[OF rep[unfolded True] x[unfolded True]]
    unfolding True by (simp only: vput_step_def vslot_def if_True simp_thms)
next
  case notone: False
  have w: "1 < w" using notone vrep_data(1)[OF rep] by arith
  note big = vrep_big[OF rep w]
  show ?thesis
  proof (cases "S={}")
    case True
    have empty: "a!p=z" using big(1) unfolding True vmark_def by simp
    show ?thesis using vfill[OF rep[unfolded True] x] unfolding True
      by (simp only: vput_step_def empty if_True simp_thms)
  next
    case ne: False
    let ?T = "insert x S" and ?y = "max x (a!p)"
    let ?i = "?y div vbase w" and ?j = "?y mod vbase w"
    let ?q = "vchild p w ?i"
    let ?U = "vcluster w (vrest S) ?i" and ?I = "vindex w (vrest S)"
    have root: "a!p = Min S" using big(1) ne by (simp add: vmark_def)
    have live: "a!p \<noteq> z" using vrep_min(3)[OF rep ne] notone by (simp add: vfirst_def)
    note split = vput_split[OF vrep_finite[OF rep] ne fresh]
    have bound: "?T \<subseteq> {..<2^w}" using vrep_data(4)[OF rep] x by simp
    have y: "?y < 2^w" "?y \<notin> vrest S" using split(2,3) bound unfolding root by auto
    have i: "?i < vcount w" by (rule vindex_bound[OF y(1)])
    have j: "?j < vbase w" "?j \<notin> ?U" using y(2) by (simp_all add: vcluster_def div_mult_mod_eq)
    have add: "vrest ?T = insert ?y (vrest S)" by (simp only: root split(1))
    have rest: "vcluster w (vrest ?T) r = vcluster w (vrest S) r" if "r \<noteq> ?i" for r
      by (simp only: add vcluster_insert if_not_P[OF that])
    have slot: "vcluster w (vrest ?T) ?i = insert ?j ?U" by (simp only: add vcluster_insert if_P[OF refl])
    have index: "vindex w (vrest ?T) = insert ?i ?I" by (simp only: add vindex_insert)
    have head: "min x (a!p) = vmark z ?T" by (simp only: root split(4))
    note child = big(3)[OF i]
    show ?thesis
    proof (cases "vfirst z ?q (vlo w) a = z")
      case True
      have empty: "?U = {}" using True vrep_empty_iff[OF child] by blast
      have new: "?i \<notin> ?I" by (simp only: vindex_iff empty; simp)
      let ?b = "a[vslot ?q (vlo w) ?j:=?j]"
      note fill = vfill[OF child[unfolded empty] j(1)]
      have ch: "vresult z ?q (vlo w) a (vcluster w (vrest ?T) ?i) ?b"
        unfolding slot empty by (rule fill)
      note sum = vchild_summary[OF rep w conjunct1[OF ch]]
      have sm: "vresult z (Suc p) (vhi w) ?b (vindex w (vrest ?T)) (rec (Suc p) (vhi w) ?i ?b)"
        unfolding index by (rule call[OF disjI2[OF refl] sum i new])
      show ?thesis using vjoin[OF rep w i bound rest ch sm head]
        by (simp only: vput_step_def notone live Let_def True if_True if_False simp_thms)
    next
      case False
      have old: "?i \<in> ?I" using False vrep_empty_iff[OF child] vindex_iff[where i="?i" and w=w and S="vrest S"] by blast
      let ?b = "rec ?q (vlo w) ?j a"
      have ch: "vresult z ?q (vlo w) a (vcluster w (vrest ?T) ?i) ?b"
        unfolding slot by (rule call[OF disjI1[OF refl] child j])
      have sm: "vresult z (Suc p) (vhi w) ?b (vindex w (vrest ?T)) ?b"
        using vchild_summary[OF rep w conjunct1[OF ch]] by (simp only: index insert_absorb[OF old] vframe_refl simp_thms)
      show ?thesis using vjoin[OF rep w i bound rest ch sm head]
        by (simp only: vput_step_def notone live Let_def False if_False simp_thms)
    qed
  qed
qed

theorem vput_correct:
  assumes rep: "vrep z p w S a" and x: "x < (2::nat)^w" and fresh: "x \<notin> S" and fuel: "w \<le> 2^k"
  shows "vresult z p w a (insert x S) (vput k z p w x a)"
  using assms
proof (induction k arbitrary: w p S a x)
  case 0
  have w: "w=1" using 0(4) vrep_data(1)[OF 0(1)] by simp
  show ?case unfolding w vput.simps by (rule vput_base[OF 0(1,2)[unfolded w]])
next
  case (Suc k)
  have small: "u \<le> 2^k" if "u = vlo w \<or> u = vhi w" for u
    using that Suc.prems(4) by (simp only: power_Suc; arith)
  show ?case unfolding vput.simps by (rule vput_step_correct[OF Suc.prems(1-3)], rule Suc.IH)
    (assumption | rule small)+
qed

end
