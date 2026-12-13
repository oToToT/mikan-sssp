section \<open>Deleting the minimum distance index\<close>
theory Veb_Delete
  imports Veb_Min
begin

definition vdel_step where
  "vdel_step rec z p w a =
    (if w=1 then a[p+vfirst z p w a:=z]
     else let i = vfirst z (Suc p) (vhi w) a in
       if i=z then a[p:=z]
       else let q = vchild p w i; j = vfirst z q (vlo w) a;
                c = (if valone z q (vlo w) j a then
                       rec (Suc p) (vhi w) (a[vslot q (vlo w) j:=z])
                     else rec q (vlo w) a)
            in c[p:=i*vbase w+j])"

primrec vdel :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "vdel 0 z = (\<lambda>p w a. a[p+vfirst z p w a:=z])"
| "vdel (Suc k) z = vdel_step (vdel k z) z"

lemma vdel_base:
  assumes rep: "vrep z p 1 S a" and ne: "S \<noteq> {}"
  shows "vresult z p 1 a (vrest S) (a[p+vfirst z p 1 a:=z])"
proof -
  have sets: "S={0} \<or> S={1} \<or> S={0,1}"
    using vrep_data(4)[OF rep] ne by (simp add: numeral_2_eq_2 lessThan_Suc; blast)
  show ?thesis using sets rep unfolding vrep_read[OF rep] vrep_one vframe_def vspace_one
    by (elim disjE) (auto simp: vmark_def nth_list_update)
qed

lemma vdel_step_correct:
  assumes rep: "vrep z p w S a" and ne: "S \<noteq> {}"
    and call: "\<And>p' w' T b. w' = vlo w \<or> w' = vhi w \<Longrightarrow> vrep z p' w' T b \<Longrightarrow>
       T \<noteq> {} \<Longrightarrow> vresult z p' w' b (vrest T) (rec p' w' b)"
  shows "vresult z p w a (vrest S) (vdel_step rec z p w a)"
proof (cases "w=1")
  case True
  show ?thesis unfolding True vdel_step_def if_P[OF refl] by (rule vdel_base[OF rep[unfolded True] ne])
next
  case notone: False
  have w: "1 < w" using notone vrep_data(1)[OF rep] by arith
  note big = vrep_big[OF rep w]
  let ?T = "vrest S" and ?I = "vindex w (vrest S)"
  have bound: "?T \<subseteq> {..<2^w}" using vrep_data(4)[OF rep] by blast
  have test: "vfirst z (Suc p) (vhi w) a = z \<longleftrightarrow> ?T = {}"
    by (simp only: vrep_empty_iff[OF big(2)] vindex_def image_is_empty)
  show ?thesis
  proof (cases "?T={}")
    case True
    have r: "vresult z p w a ?T (a[p:=z])"
      by (rule vroot_write[OF rep w bound]) (simp_all add: True vmark_def)
    show ?thesis using r by (simp only: vdel_step_def notone Let_def test True if_False if_True simp_thms)
  next
    case many: False
    have fin: "finite ?T" using vrep_finite[OF rep] by simp
    have live: "?I \<noteq> {}" using many by (simp add: vindex_def)
    let ?i = "Min ?T div vbase w"
    let ?U = "vcluster w ?T ?i" and ?q = "vchild p w ?i"
    let ?j = "Min ?U"
    have hi: "vfirst z (Suc p) (vhi w) a = ?i"
      by (simp add: vrep_read[OF big(2)] live vmark_def vindex_min[OF fin many])
    have i: "?i < vcount w" using vrep_min(2)[OF big(2) live] unfolding hi .
    have ok: "?i \<noteq> z" using vrep_min(3)[OF big(2) live] unfolding hi by simp
    note child = big(3)[OF i]
    have un: "?U \<noteq> {}" using vcluster_min(1)[OF fin many, where w=w] by blast
    have lo: "vfirst z ?q (vlo w) a = ?j" by (simp add: vrep_read[OF child] vmark_def un)
    have head: "?i*vbase w + ?j = vmark z ?T"
      by (simp only: vmark_def if_not_P[OF many] vcluster_min(2)[OF fin many] div_mult_mod_eq)
    note parts = vremove_min[where w=w, OF fin many]
    note alone = valone_test[OF child un]
    show ?thesis
    proof (cases "vrest ?U={}")
      case True
      have one: "?U = {?j}" using Min_in[OF vrep_finite[OF child] un] True by blast
      have only: "vrep z ?q (vlo w) {?j} a"
        by (rule subst[where P="\<lambda>U. vrep z ?q (vlo w) U a", OF one child])
      let ?b = "a[vslot ?q (vlo w) ?j:=z]"
      have ch: "vresult z ?q (vlo w) a (vcluster w (vrest ?T) ?i) ?b"
        unfolding parts(2) True by (rule vclear[OF only])
      note sum = vchild_summary[OF rep w conjunct1[OF ch]]
      have sm: "vresult z (Suc p) (vhi w) ?b (vindex w (vrest ?T)) (rec (Suc p) (vhi w) ?b)"
        unfolding parts(3) if_P[OF True] by (rule call[OF disjI2[OF refl] sum live])
      show ?thesis using vjoin[OF rep w i bound parts(1) ch sm head]
        by (simp only: vdel_step_def notone Let_def hi ok lo alone True if_True if_False simp_thms)
    next
      case False
      let ?b = "rec ?q (vlo w) a"
      have ch: "vresult z ?q (vlo w) a (vcluster w (vrest ?T) ?i) ?b"
        unfolding parts(2) by (rule call[OF disjI1[OF refl] child un])
      have sm: "vresult z (Suc p) (vhi w) ?b (vindex w (vrest ?T)) ?b"
        unfolding parts(3) if_not_P[OF False]
        by (rule conjI[OF vframe_refl vchild_summary[OF rep w conjunct1[OF ch]]])
      show ?thesis using vjoin[OF rep w i bound parts(1) ch sm head]
        by (simp only: vdel_step_def notone Let_def hi ok lo alone False if_True if_False simp_thms)
    qed
  qed
qed

theorem vdel_correct:
  assumes rep: "vrep z p w S a" and ne: "S \<noteq> {}" and fuel: "w \<le> 2^k"
  shows "vresult z p w a (vrest S) (vdel k z p w a)"
  using assms
proof (induction k arbitrary: w p S a)
  case 0
  have w: "w=1" using 0(3) vrep_data(1)[OF 0(1)] by simp
  show ?case unfolding w vdel.simps by (rule vdel_base[OF 0(1)[unfolded w] 0(2)])
next
  case (Suc k)
  have small: "u \<le> 2^k" if "u = vlo w \<or> u = vhi w" for u
    using that Suc.prems(3) by (simp only: power_Suc; arith)
  show ?case unfolding vdel.simps by (rule vdel_step_correct[OF Suc.prems(1,2)], rule Suc.IH)
    (assumption | rule small)+
qed

ML \<open>
  if null (Thm_Deps.all_oracles @{thms vrep_init vrep_read vput_correct vdel_correct})
  then () else error "Unexpected oracle in the integer set"
\<close>

end
