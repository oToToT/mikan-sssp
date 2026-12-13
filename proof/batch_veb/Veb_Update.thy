section \<open>Changing one cluster and its summary\<close>
theory Veb_Update
  imports Veb_Layout
begin

abbreviation "vresult z p w a T b \<equiv> vframe p w a b \<and> vrep z p w T b"

lemma vrep_write_before:
  assumes rep: "vrep z p w S a" and lt: "j < p"
  shows "vrep z p w S (a[j:=x])"
  by (rule vrep_cong[OF rep]) (use lt in \<open>auto simp: nth_list_update\<close>)

lemma vchild_summary:
  assumes rep: "vrep z p w S a" and w: "1 < w"
    and ch: "vframe (vchild p w i) (vlo w) a b"
  shows "vrep z (Suc p) (vhi w) (vindex w (vrest S)) b"
  by (rule vrep_frame[OF vrep_big(2)[OF rep w] ch disjI1[OF vchild_left]])

text \<open>Write the new minimum last. A call may change one cluster
  and the summary. In each direction one of them costs constant time.\<close>
lemma vjoin:
  assumes rep: "vrep z p w S a" and w: "1 < w" and i: "i < vcount w"
    and bound: "T \<subseteq> {..<2^w}"
    and rest: "\<And>j. j \<noteq> i \<Longrightarrow> vcluster w (vrest T) j = vcluster w (vrest S) j"
    and ch: "vresult z (vchild p w i) (vlo w) a (vcluster w (vrest T) i) b"
    and sm: "vresult z (Suc p) (vhi w) b (vindex w (vrest T)) c"
    and hd: "x = vmark z T"
  shows "vresult z p w a T (c[p:=x])"
proof -
  note data = vrep_data[OF rep]
  have left: "p < vchild p w j" for j using vchild_left[of p w j] by simp
  have f: "vframe p w a b"
    by (rule vframe_lift[OF conjunct1[OF ch] _ vchild_inside[OF w i]]) (rule less_imp_le[OF left])
  have g: "vframe p w b c"
    by (rule vframe_lift[OF conjunct1[OF sm] _ vsum_inside[OF w]]) simp
  have h: "vframe p w c (c[p:=x])"
    by (rule vframe_change) (use vspace_pos[OF data(1)] in simp_all)
  have len: "length c = length a" using vframe_length[OF f] vframe_length[OF g] by simp
  have valid: "p < length c" using data(3) len vspace_pos[OF data(1)] by arith
  have kids: "vrep z (vchild p w j) (vlo w) (vcluster w (vrest T) j) (c[p:=x])"
    if j: "j < vcount w" for j
  proof (rule vrep_write_before[OF _ left], rule vrep_frame[OF _ conjunct1[OF sm] disjI2[OF vchild_left]])
    show "vrep z (vchild p w j) (vlo w) (vcluster w (vrest T) j) b"
    proof (cases "j=i")
      case True then show ?thesis using ch by simp
    next
      case False
      show ?thesis unfolding rest[OF False]
        by (rule vrep_frame[OF vrep_big(3)[OF rep w j] conjunct1[OF ch]])
           (use False in \<open>metis linorder_neqE_nat vchild_disjoint\<close>)
    qed
  qed
  have summary: "vrep z (Suc p) (vhi w) (vindex w (vrest T)) (c[p:=x])"
    by (rule vrep_write_before[OF conjunct2[OF sm]]) simp
  show ?thesis by (rule conjI[OF vframe_trans[OF f vframe_trans[OF g h]]], subst vrep.simps)
    (use w data valid bound hd len summary kids in auto)
qed

definition vslot :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "vslot p w x = (if w=1 then p+x else p)"

lemma vslot_safe:
  assumes "x < (2::nat)^w" "0 < w"
  shows "p \<le> vslot p w x" "vslot p w x < p + vspace w"
  using assms vspace_pos[OF assms(2)] by (auto simp: vslot_def vspace_def)

lemma vroot_write:
  assumes rep: "vrep z p w S a" and w: "1 < w" and T: "T \<subseteq> {..<2^w}"
    and same: "vrest T = vrest S" and x: "x = vmark z T"
  shows "vresult z p w a T (a[p:=x])"
proof -
  note data = vrep_data[OF rep]
  note big = vrep_big[OF rep w]
  have pos: "0 < vspace w" by (rule vspace_pos[OF data(1)])
  have sum: "vrep z (Suc p) (vhi w) (vindex w (vrest T)) (a[p:=x])"
    unfolding same by (rule vrep_write_before[OF big(2)]) simp
  have kids: "vrep z (vchild p w i) (vlo w) (vcluster w (vrest T) i) (a[p:=x])"
    if i: "i < vcount w" for i unfolding same
    by (rule vrep_write_before[OF big(3)[OF i]]) (simp add: vchild_def)
  have idx: "p < length a" using data(3) pos by arith
  show ?thesis by (rule conjI, rule vframe_change, simp, use pos in simp, subst vrep.simps)
    (use w data idx T x sum kids in auto)
qed

lemma vfill:
  assumes rep: "vrep z p w {} a" and x: "x < 2^w"
  shows "vresult z p w a {x} (a[vslot p w x:=x])"
proof (cases "1 < w")
  case True
  have slot: "vslot p w x = p" using True by (simp add: vslot_def)
  show ?thesis unfolding slot by (rule vroot_write[OF rep True]) (use x in \<open>simp_all add: vmark_def\<close>)
next
  case False
  have w: "w = 1" using vrep_data(1)[OF rep] False by simp
  have f: "vframe p w a (a[vslot p w x:=x])" by (rule vframe_change[OF vslot_safe[OF x vrep_data(1)[OF rep]]])
  have "x=0 \<or> x=1" using x unfolding w by (simp; arith)
  then show ?thesis using rep f unfolding w vrep_one
    by (auto simp: vslot_def nth_list_update)
qed

lemma vclear:
  assumes rep: "vrep z p w {x} a"
  shows "vresult z p w a {} (a[vslot p w x:=z])"
proof (cases "1 < w")
  case True
  have slot: "vslot p w x = p" using True by (simp add: vslot_def)
  show ?thesis unfolding slot by (rule vroot_write[OF rep True]) (simp_all add: vmark_def)
next
  case False
  have w: "w = 1" using vrep_data(1)[OF rep] False by simp
  have x: "x < 2^w" using vrep_data(4)[OF rep] by auto
  have f: "vframe p w a (a[vslot p w x:=z])" by (rule vframe_change[OF vslot_safe[OF x vrep_data(1)[OF rep]]])
  have "x=0 \<or> x=1" using x unfolding w by (simp; arith)
  then show ?thesis using rep f unfolding w vrep_one
    by (auto simp: vslot_def nth_list_update)
qed

subsection \<open>Inserting a new distance index\<close>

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
