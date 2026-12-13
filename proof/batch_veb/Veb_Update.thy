section \<open>Changing one cluster and its summary\<close>
theory Veb_Update
  imports Veb_Rep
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

end
