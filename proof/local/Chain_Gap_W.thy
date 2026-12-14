section \<open>Moving the middle subtree into the remaining slots\<close>
theory Chain_Gap_W
  imports Chain_Indices
begin

text \<open>Both arrays are consumed from left to right. The child entries
  keep their scale. In the output rows only nonzero core indices move.\<close>

definition wfill_at :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> ('a,ecost) nrest) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    'a option list \<times> 'a option list \<Rightarrow> ('a option list \<times> 'a option list,ecost) nrest" where
  "wfill_at TY f j i st = (case st of (a,b) \<Rightarrow> doN {
     (x,a) \<leftarrow> mop_oarray_extract a i;
     y \<leftarrow> f x;
     ASSERT (j+i < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''add'' (+) j i;
     b \<leftarrow> mop_oarray_upd b n y;
     RETURN (a,b) })"

definition wfill_gap :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> ('a,ecost) nrest) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    'a option list \<Rightarrow> 'a option list \<Rightarrow> ('a option list,ecost) nrest" where
  "wfill_gap TY f j n a b = doN {
     (a,b) \<leftarrow> wfor TY 0 n (wfill_at TY f j) (a,b);
     mop_oarray_free a;
     RETURN b }"

definition wshift_tag :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wshift_tag TY j x = (case x of (t,v) \<Rightarrow> doN {
    b \<leftarrow> SPECc2 ''icmp_eq'' (=) t 0;
    MIf b (RETURN (0,v))
      (doN { ASSERT (j+t < max_snat LENGTH('l)); q \<leftarrow> SPECc2 ''add'' (+) j t; RETURN (q,v) }) })"

definition wmiddle :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wide_slots \<Rightarrow> wide_slots \<Rightarrow> (wide_slots,ecost) nrest" where
  "wmiddle TY l nk no mid slots = (case (mid,slots) of ((us,vs),(ks,os)) \<Rightarrow> doN {
    ks \<leftarrow> wfill_gap TY RETURNT l nk us ks;
    ASSERT (2*l < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
    j \<leftarrow> SPECc2 ''mul'' (*) 2 l;
    os \<leftarrow> wfill_gap TY (wshift_tag TY l) j no vs os;
    RETURN (ks,os) })"

sepref_register "wmiddle TYPE('l::len2)"

sepref_def wmiddle_impl is "uncurry4 (PR_CONST (wmiddle TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wide_slots_assn TYPE('l))\<^sup>d *\<^sub>a (wide_slots_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wide_slots_assn TYPE('l)"
  unfolding PR_CONST_def wmiddle_def wfill_gap_def wfill_at_def wshift_tag_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma gap_step:
  assumes "l+r \<le> m"
  shows "l < length (filled_ends m l r xs)" "filled_ends m l r xs ! l = None"
    "(filled_ends m l r xs)[l:=Some (xs!l)] = filled_ends m (Suc l) r xs"
proof -
  show "l < length (filled_ends m l r xs)" using assms by simp
  have a: "l < m+1" "\<not>m-r < l" using assms by arith+
  show "filled_ends m l r xs ! l = None" by (simp only: filled_nth[OF a(1)] a(2); simp)
  show "(filled_ends m l r xs)[l:=Some (xs!l)] = filled_ends m (Suc l) r xs"
    apply (rule nth_equalityI, simp)
    using assms by (auto simp: nth_list_update filled_nth; arith)
qed

lemma gap_full:
  assumes "l+r=m+1" "length xs=m+1" "l>0"
  shows "filled_ends m l r xs = map Some xs"
  using assms by (intro nth_equalityI; simp add: filled_nth; auto; arith)

lemma shift_tag_bound:
  assumes fit: "j+fst x < max_snat LENGTH('l::len2)"
  shows "wshift_tag TYPE('l) j x \<le> SPECT
     (emb (\<lambda>y. y = (case x of (t,v) \<Rightarrow> (if t=0 then 0 else j+t,v))) (lift_acost (3 *m Kshape0)))"
proof -
  obtain t v where x: "x=(t,v)" by (cases x)
  show ?thesis unfolding wshift_tag_def x prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF Kshape0_parts(19)]], hypsubst)
     apply (rule mif_K[OF _ _ Kshape0_parts(13), where n="1+0"])
      apply (rule spec_retK, simp)
     apply (rule spec_assertK[OF fit[unfolded x fst_conv]])
     apply (rule spec_bindK[OF specc2_K[OF Kshape0_parts(4)]], hypsubst)
     apply (rule spec_retK, simp)
    by simp
qed

lemma fill_gap_bound:
  assumes len: "length ys = m+1" and total: "l + length xs + r = m+1" and nz: "0 < length xs"
    and fit: "m+1 < max_snat LENGTH('l::len2)"
    and trans: "\<And>i. i < length xs \<Longrightarrow> f (xs!i) \<le>
          SPECT (emb (\<lambda>v. v = ys!(l+i)) (lift_acost (3 *m Kshape0)))"
  shows "wfill_gap TYPE('l) f l (length xs) (map Some xs) (filled_ends m l r ys)
    \<le> SPECT (emb (\<lambda>y. y = map Some ys) (lift_acost ((7*length xs+1) *m Kshape0)))"
proof -
  let ?I = "\<lambda>i s. s = (shape_tail i xs,filled_ends m (l+i) r ys)"
  have n: "length xs < max_snat LENGTH('l)" using fit total by arith
  have loop: "wfor TYPE('l) 0 (length xs) (wfill_at TYPE('l) f l) (map Some xs,filled_ends m l r ys)
      \<le> SPECT (emb (?I (length xs)) (lift_acost ((sum_list (map (\<lambda>_. 6+1) [0..<length xs])+1) *m Kshape0)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. 6 *m Kshape0"])
    show "?I 0 (map Some xs,filled_ends m l r ys)" by (simp add: shape_tail_def)
    show "wfR2 (6 *m Kshape0)" by (rule wfR2_costmult[OF wfR2_Kshape0])
    show "6 *m Kshape0 + for_it_cost \<le> (6+1) *m Kshape0" by (rule shape_loop)
    show "for_exit_cost \<le> Kshape0" by (rule Kshape0_parts(2))
  next
    fix i s assume "0 \<le> i" and i: "i < length xs" and s: "?I i s"
    have a: "l+i+r \<le> m" "l+i < max_snat LENGTH('l)" using i total fit by arith+
    note dst = gap_step[OF a(1), where xs=ys]
    note rd = read_shape[OF i, where tail="[]", unfolded append_Nil2]
    show "wfill_at TYPE('l) f l i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m Kshape0)))"
      unfolding wfill_at_def s prod.case
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF rd], hypsubst, simp only: prod.case)
       apply (rule spec_bindK[OF trans[OF i]], hypsubst)
       apply (rule spec_assertK[OF a(2)])
       apply (rule spec_bindK[OF specc2_K[OF Kshape0_parts(4)]], hypsubst)
       apply (rule spec_bindK[OF upd_K[OF dst(1,2) Kshape0_parts(7)]], hypsubst)
       apply (rule spec_retK[where n=0])
       apply (simp only: dst(3) add_Suc_right)
      by simp
  qed
  have gap: "l + length xs > 0" using nz by simp
  have free: "set (shape_tail (length xs) xs) \<subseteq> {None}"
    by (simp add: shape_tail_def set_replicate_conv_if)
  show ?thesis unfolding wfill_gap_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF loop], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0])
     apply (rule gap_full[OF total len gap])
    by (simp add: sum_list_triv mult.commute)
qed

lemma core_prefix_index: "x \<in> set (core_prefix j n xs) \<Longrightarrow> fst x \<le> j+n"
  by (induction j n xs rule: core_prefix.induct) auto

context chain_sizes
begin

theorem middle_bound:
  assumes fit: "3 * mixed_count+3 < max_snat LENGTH('l::len2)"
  shows "wmiddle TYPE('l) (length ls) (z+1) (2*z+1)
     (map Some (child_table ks),map Some (core_table z os))
     (filled_ends mixed_count (length ls) (length rs) (kid_array d),
      filled_ends (2 * mixed_count) (2*length ls) (2*length rs) core_array)
    \<le> SPECT (emb (\<lambda>r. r = (map Some (kid_array d),map Some core_array))
       (lift_acost ((21*z+17) *m Kshape0)))"
proof -
  let ?l = "length ls" and ?r = "length rs"
  have k: "length (child_table ks) = z+1" and o: "length (core_table z os) = 2*z+1"
    by (simp_all add: kids cores)
  have kn: "?l + length (child_table ks) + ?r = mixed_count+1" "0 < length (child_table ks)"
    "mixed_count+1 < max_snat LENGTH('l)" using k fit by arith+
  have on: "2*?l + length (core_table z os) + 2*?r = 2 * mixed_count+1" "0 < length (core_table z os)"
    "2 * mixed_count+1 < max_snat LENGTH('l)" using o fit by arith+
  have take_k: "RETURNT (child_table ks!i) \<le> SPECT
    (emb (\<lambda>v. v = kid_array d!(?l+i)) (lift_acost (3 *m Kshape0)))"
     if "i < length (child_table ks)" for i
    by (rule spec_retK, rule sym, rule middle_child_pos) (use that in simp)
  have take_o: "wshift_tag TYPE('l) ?l (core_table z os!i) \<le> SPECT
    (emb (\<lambda>v. v = core_array!(2*?l+i)) (lift_acost (3 *m Kshape0)))"
     if i: "i < length (core_table z os)" for i
  proof -
    have a: "i < length os" using i by simp
    have b: "?l + fst (core_table z os!i) < max_snat LENGTH('l)"
      using core_prefix_index[OF nth_mem[OF i]] fit by arith
    show ?thesis unfolding middle_core_pos[OF a] by (rule shift_tag_bound[OF b])
  qed
  note a = fill_gap_bound[where f="RETURNT" and 'l='l, OF count_sizes(3) kn take_k, unfolded k]
  note b = fill_gap_bound[OF count_sizes(4) on take_o, unfolded o]
  have room: "2*?l < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)" using fit by arith
  show ?thesis unfolding wmiddle_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF a], assumption, hypsubst)
     apply (rule spec_assertK[OF room])
     apply (rule spec_bindK[OF specc2_K[OF Kshape0_parts(6)]], hypsubst)
     apply (rule spec_bindK[OF b], assumption, hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by arith
qed

end

end
