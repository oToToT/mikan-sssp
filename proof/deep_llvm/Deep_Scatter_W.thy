section \<open>Writing wide cuts from both ends of the merge arrays\<close>
theory Deep_Scatter_W
  imports Deep_Wide_Rest_W Deep_Number_W
begin

text \<open>The store for one cut is exactly the one in the band solver.
  Its parameter m is the total number of cuts in both directions.
  Passing the length of the current group instead would overwrite
  entries when writing the second group.\<close>

type_synonym wide_slots = "(nat list \<times> nat) option list \<times> wouter_array"
abbreviation "wide_slots_assn TY \<equiv>
    eoarray_assn (vs_assn TY \<times>\<^sub>a wbcw TY) \<times>\<^sub>a wouter_array_assn TY"

definition wscatter :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat list option list \<Rightarrow> wide_slots \<Rightarrow> (wide_slots,ecost) nrest" where
  "wscatter TY sd m d n out slots = doN {
     (out,slots) \<leftarrow> wfor TY 0 n (wsnb TY sd m d) (out,slots);
     mop_oarray_free out;
     RETURN slots }"

sepref_register "wscatter TYPE('l::len2)"

sepref_def wscatter_impl is "uncurry5 (PR_CONST (wscatter TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (bk_assn TYPE('l))\<^sup>d *\<^sub>a (wide_slots_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wide_slots_assn TYPE('l)"
  unfolding PR_CONST_def wscatter_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

text \<open>An interval of empty slots separates the two filled ends.
  A child takes one slot. A core and its peel take two consecutive
  slots, even if the peel is empty.\<close>

definition filled_ends :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a option list" where
  "filled_ends m l r xs = map (\<lambda>i. if i < l \<or> m-r < i then Some (xs!i) else None) [0..<m+1]"

lemma filled_length [simp]: "length (filled_ends m l r xs) = m+1"
  by (simp add: filled_ends_def)

lemma filled_nth:
  assumes "i < m+1"
  shows "filled_ends m l r xs ! i = (if i < l \<or> m-r < i then Some (xs!i) else None)"
  using assms by (simp add: filled_ends_def del: upt_Suc)

lemma filled_empty: "filled_ends m 0 0 xs = replicate (m+1) None"
  by (rule nth_equalityI) (simp, simp add: filled_nth del: replicate_Suc)

lemma filled_final:
  assumes "l+r=m" "length xs = m+1"
  shows "filled_ends m l r xs ! l = None"
    "(filled_ends m l r xs)[l:=Some (xs!l)] = map Some xs"
proof -
  have l: "l < m+1" "m-r=l" using assms by arith+
  show "filled_ends m l r xs ! l = None" by (simp only: filled_nth[OF l(1)] l(2); simp)
  show "(filled_ends m l r xs)[l:=Some (xs!l)] = map Some xs"
  proof (rule nth_equalityI)
    show "length ((filled_ends m l r xs)[l:=Some (xs!l)]) = length (map Some xs)" by (simp add: assms)
    fix j assume "j < length ((filled_ends m l r xs)[l:=Some (xs!l)])"
    then have j: "j < m+1" "j < length xs" by (simp_all add: assms)
    show "(filled_ends m l r xs)[l:=Some (xs!l)] ! j = map Some xs ! j"
      by (simp only: nth_list_update filled_length l(1) filled_nth[OF j(1)] nth_map[OF j(2)] l(2); auto)
  qed
qed

lemma fill_left:
  assumes "l+r < m"
  shows "(filled_ends m l r xs)[l:=Some (xs!l)] = filled_ends m (Suc l) r xs"
  apply (rule nth_equalityI, simp)
  using assms by (auto simp: nth_list_update filled_nth; arith)

lemma fill_right:
  assumes "l+r < m"
  shows "(filled_ends m l r xs)[m-r:=Some (xs!(m-r))] = filled_ends m l (Suc r) xs"
  apply (rule nth_equalityI, simp)
  using assms by (auto simp: nth_list_update filled_nth; arith)

abbreviation "kid_slots sd m h i ks \<equiv>
  if sd then filled_ends m i h ks else filled_ends m h i ks"
abbreviation "outer_slots sd m h i os \<equiv>
  if sd then filled_ends (2 * m) (2*i) (2*h) os else filled_ends (2 * m) (2*h) (2*i) os"

lemma slots_open:
  assumes i: "i+h < m"
  shows "kid_slots sd m h i ks ! pK sd m i = None"
    "outer_slots sd m h i os ! pA sd m i = None"
    "outer_slots sd m h i os ! pZ sd m i = None"
proof -
  have c: "i < m" using i by arith
  note j = pO_lt(4,1,2)[OF c, of sd]
  show "kid_slots sd m h i ks ! pK sd m i = None"
    "outer_slots sd m h i os ! pA sd m i = None"
    "outer_slots sd m h i os ! pZ sd m i = None"
    using i j by (cases sd; simp add: pK_def pA_def pZ_def filled_nth; arith)+
qed

lemma slots_next:
  assumes i: "i+h < m"
  shows "(kid_slots sd m h i ks)[pK sd m i := Some (ks ! pK sd m i)] = kid_slots sd m h (Suc i) ks"
    "(outer_slots sd m h i os)[pA sd m i := Some (os ! pA sd m i),pZ sd m i := Some (os ! pZ sd m i)] =
      outer_slots sd m h (Suc i) os"
proof -
  have j: "h+i < m" "2*i+2*h < 2 * m" "Suc (2*i)+2*h < 2 * m" "2*h+2*i < 2 * m" "2*h+Suc (2*i) < 2 * m"
    using i by arith+
  have down: "2*(m-i) = 2 * m-2*i" "2 * m-2*i-1 = 2 * m-Suc (2*i)" by arith+
  have add_one_simp: "2*i+1 = Suc (2*i)" by simp
  have up: "2*Suc i = Suc (Suc (2*i))" by arith
  show "(kid_slots sd m h i ks)[pK sd m i := Some (ks ! pK sd m i)] = kid_slots sd m h (Suc i) ks"
    by (cases sd) (simp_all only: pK_def if_True if_False fill_left[OF i] fill_right[OF j(1)])
  show "(outer_slots sd m h i os)[pA sd m i := Some (os ! pA sd m i),pZ sd m i := Some (os ! pZ sd m i)] =
      outer_slots sd m h (Suc i) os"
    by (cases sd) (simp_all only: pA_def pZ_def if_True if_False down up add_one_simp
      fill_left[OF j(2)] fill_left[OF j(3)] fill_right[OF j(4)] fill_right[OF j(5)])
qed


definition cut_targets where
  "cut_targets sd m d zs ks os \<longleftrightarrow>
    (\<forall>c<length zs. ks ! pK sd m c = (cut_lists zs!(3*c+1),d) \<and>
       os ! pA sd m c = (Suc (pK sd m c),cut_lists zs!(3*c)) \<and>
       os ! pZ sd m c = (0,cut_lists zs!(3*c+2)))"

abbreviation "side_slots sd m h i ks os \<equiv> (kid_slots sd m h i ks,outer_slots sd m h i os)"

theorem wscatter_bound:
  assumes room: "length zs + h \<le> m" and targets: "cut_targets sd m d zs ks os"
    and fit: "3 * m + 3 < max_snat LENGTH('l::len2)"
  shows "wscatter TYPE('l) sd m d (length zs) (map Some (cut_lists zs)) (side_slots sd m h 0 ks os)
   \<le> SPECT (emb (\<lambda>r. r = side_slots sd m h (length zs) ks os)
      (lift_acost ((length zs + 1) *m Kshape0)))"
proof -
  let ?n = "length zs" and ?vs = "cut_lists zs" and ?xs = "map Some (cut_lists zs)"
  let ?I = "\<lambda>i x. x = (replicate (3*i) None @ drop (3*i) ?xs,side_slots sd m h i ks os)"
  have n: "?n < max_snat LENGTH('l)" using room fit by arith
  have loop: "wfor TYPE('l) 0 ?n (wsnb TYPE('l) sd m d) (?xs,side_slots sd m h 0 ks os)
      \<le> SPECT (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<?n]) + 1) *m Kshape0)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. if sd then blk_sT else blk_sF"])
    show "?I 0 (?xs,side_slots sd m h 0 ks os)" by simp
    show "wfR2 (if sd then blk_sT else blk_sF)" using wfR2_blk_s by simp
    show "(if sd then blk_sT else blk_sF) + for_it_cost \<le> 1 *m Kshape0" using Kshape0_parts(11,12) by simp
    show "for_exit_cost \<le> Kshape0" by (rule Kshape0_parts(2))
  next
    fix i x assume "0 \<le> i" and i: "i < ?n" and x: "?I i x"
    let ?src = "replicate (3*i) None @ drop (3*i) ?xs"
    let ?ks = "kid_slots sd m h i ks" and ?os = "outer_slots sd m h i os"
    have sz: "i+h < m" "i < m" "3*i+2 < length ?xs"
      using i room by (simp only: length_map cut_lists_length; arith)+
    have s: "3*i+2 < length ?src" using sz(3) by simp
    have on: "?src ! (3*i+t) = Some (?vs ! (3*i+t))" if "t < 3" for t
      using that i by (simp add: nth_append)
    have hit: "?src ! (3*i) \<noteq> None" "?src ! (3*i+1) \<noteq> None" "?src ! (3*i+2) \<noteq> None"
      using on[of 0] on[of 1] on[of 2] by simp_all
    have dst: "pK sd m i < length ?ks" "pA sd m i < length ?os" "pZ sd m i < length ?os"
      using pO_lt(4,1,2)[OF sz(2), of sd] by (cases sd; simp_all)+
    have f: "3*i+2 < max_snat LENGTH('l)" "2 * m + 1 < max_snat LENGTH('l)" using sz fit by arith+
    note free = slots_open[OF sz(1), where sd=sd]
    note step = wsnb_spec[OF sz(2) s hit dst(1) free(1) dst(2) free(2) dst(3) free(3) f, where d=d]
    note entry = targets[unfolded cut_targets_def, THEN spec, THEN mp, OF i]
    note dest = entry[THEN conjunct1] entry[THEN conjunct2, THEN conjunct1] entry[THEN conjunct2, THEN conjunct2]
    note put = slots_next(1)[OF sz(1), where sd=sd and ks=ks, unfolded dest]
        slots_next(2)[OF sz(1), where sd=sd and os=os, unfolded dest]
    have one: "(1::nat) < 3" and two: "(2::nat) < 3" by simp_all
    have on0: "?src ! (3*i) = Some (?vs ! (3*i))" using on[of 0] by simp
    show "wsnb TYPE('l) sd m d i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (if sd then blk_sT else blk_sF)))"
      unfolding x
      apply (rule spec_postK[OF step], hypsubst)
      by (simp only: rnone3[OF sz(3)] on0 on[of 1, OF one] on[of 2, OF two]
          option.sel put)
  qed
  have free: "set (replicate (3*?n) (None :: nat list option)) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have empty: "drop (3*?n) ?xs = []" by simp
  show ?thesis unfolding wscatter_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF loop], hypsubst)
     apply (simp only: prod.case empty append_Nil2)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0], rule refl)
    by (simp add: sum_list_triv)
qed


subsection \<open>Identifying the entries in merge order\<close>

lemma core_even:
  assumes len: "2*n \<le> Suc (length xs)" and i: "i < n"
  shows "core_prefix 0 n xs ! (2*i) = (Suc i,xs!(2*i))"
  using len i
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have ok: "2*n < length xs" using Suc.prems by arith
  have j: "2*n < length (core_prefix 0 n xs)" by (simp add: ok)
  show ?case
    unfolding core_next[OF ok] nth_list_update[OF j]
    using Suc.IH Suc.prems by (cases "i=n") auto
qed

lemma core_odd:
  assumes len: "2*n \<le> Suc (length xs)" and i: "2*i+1 < length xs"
  shows "core_prefix 0 n xs ! (2*i+1) = (0,xs!(2*i+1))"
  using len
proof (induction n)
  case 0 then show ?case using i by simp
next
  case (Suc n)
  have ok: "2*n < length xs" using Suc.prems by arith
  have ne: "2*n \<noteq> 2*i+1" by arith
  show ?case unfolding core_next[OF ok] nth_list_update_neq[OF ne]
    by (rule Suc.IH) (use Suc.prems in arith)
qed

lemma wide_pairs_length [simp]: "length (wide_pairs zs) = 2*length zs"
  by (induction zs) simp_all

lemma wide_pairs_nth:
  assumes "i < length zs"
  shows "wide_pairs zs ! (2*i) = fst (rcut (zs!i))"
    "wide_pairs zs ! (2*i+1) = snd (snd (rcut (zs!i)))"
  using assms
proof (induction zs arbitrary: i)
  case (Cons z zs)
  { case 1 then show ?case using Cons.IH(1)[of "i-1"] by (cases i) simp_all }
  { case 2 then show ?case using Cons.IH(2)[of "i-1"] by (cases i) simp_all }
qed simp_all


abbreviation "wide_mid ls R rs \<equiv> ls @ R # rev rs"

lemma wide_from_right:
  assumes i: "i < length rs"
  shows "wide_mid ls R rs ! (length ls + length rs - i) = rs ! i"
proof -
  have j: "i < length (wide_mid ls R rs)" using i by simp
  have eq: "rev (wide_mid ls R rs) = wide_mid rs R ls" by simp
  show ?thesis using rev_nth[OF j, unfolded eq nth_append_left[OF i]] by simp
qed

abbreviation "wide_children_array ls rs R d \<equiv>
    map (\<lambda>A. (sorted_list_of_set A,d)) (wide_mid (group_pads ls) R (group_pads rs))"
abbreviation "wide_outer_values ls rs R \<equiv> map sorted_list_of_set (wide_mid (wide_pairs ls) R (wide_pairs rs))"
abbreviation "wide_outer_array ls rs R \<equiv>
    core_prefix 0 (Suc (length ls + length rs)) (wide_outer_values ls rs R)"

lemma wide_array_sizes:
  "length (wide_children_array ls rs R d) = length ls + length rs + 1"
  "length (wide_outer_values ls rs R) = 2 * (length ls + length rs) + 1"
  "length (wide_outer_array ls rs R) = 2 * (length ls + length rs) + 1"
  by (simp_all add: distrib_left)

lemma wide_left_targets:
  "cut_targets True (length ls + length rs) d ls (wide_children_array ls rs R d) (wide_outer_array ls rs R)"
proof (unfold cut_targets_def, intro allI impI)
  fix i assume i: "i < length ls"
  let ?n = "length ls + length rs"
  let ?ps = "wide_mid (group_pads ls) R (group_pads rs)"
  let ?os = "wide_mid (wide_pairs ls) R (wide_pairs rs)"
  let ?xs = "wide_outer_values ls rs R"
  have ix: "i < length ?ps" "2*i < length ?os" "2*i+1 < length ?os"
    "2*i+1 < length ?xs" "2*Suc ?n \<le> Suc (length ?xs)" "i < Suc ?n"
    "i < length (group_pads ls)" "2*i < length (wide_pairs ls)" "2*i+1 < length (wide_pairs ls)"
    using i by (simp; arith)+
  show "wide_children_array ls rs R d ! pK True ?n i = (cut_lists ls ! (3*i+1),d) \<and>
       wide_outer_array ls rs R ! pA True ?n i = (Suc (pK True ?n i),cut_lists ls ! (3*i)) \<and>
       wide_outer_array ls rs R ! pZ True ?n i = (0,cut_lists ls ! (3*i+2))"
    by (simp only: pK_def pA_def pZ_def if_True core_even[OF ix(5,6)] core_odd[OF ix(5,4)]
       nth_map[OF ix(1)] nth_map[OF ix(2)] nth_map[OF ix(3)] nth_append_left[OF ix(7)]
       nth_append_left[OF ix(8)] nth_append_left[OF ix(9)] nth_map[OF i] wide_pairs_nth[OF i] cut_lists_nth[OF i] simp_thms)
qed

lemma wide_right_targets:
  "cut_targets False (length ls + length rs) d rs (wide_children_array ls rs R d) (wide_outer_array ls rs R)"
proof (unfold cut_targets_def, intro allI impI)
  fix i assume i: "i < length rs"
  let ?n = "length ls + length rs" and ?k = "length ls + length rs - i"
  let ?ps = "wide_mid (group_pads ls) R (group_pads rs)"
  let ?os = "wide_mid (wide_pairs ls) R (wide_pairs rs)"
  let ?xs = "wide_outer_values ls rs R"
  have ix: "?k < length ?ps" "2*?k < length ?os" "2*(?k-1)+1 < length ?os"
    "2*(?k-1)+1 < length ?xs" "2*Suc ?n \<le> Suc (length ?xs)" "?k < Suc ?n"
    "i < length (group_pads rs)" "2*i < length (wide_pairs rs)" "2*i+1 < length (wide_pairs rs)"
    using i by (simp; arith)+
  have k: "?ps ! ?k = fst (snd (rcut (rs!i)))"
    using wide_from_right[OF ix(7), of "group_pads ls" R] by (simp only: length_map nth_map[OF i])
  have a: "?os ! (2*?k) = fst (rcut (rs!i))"
    using wide_from_right[OF ix(8), of "wide_pairs ls" R]
    by (simp only: wide_pairs_length wide_pairs_nth[OF i] distrib_left diff_mult_distrib2)
  have eq: "2 * ?k - 1 = 2*(?k-1)+1" "2 * length ls + 2 * length rs - (2*i+1) = 2*(?k-1)+1"
    using i by arith+
  have z: "?os ! (2*(?k-1)+1) = snd (snd (rcut (rs!i)))"
    using wide_from_right[OF ix(9), of "wide_pairs ls" R]
    by (simp only: wide_pairs_length wide_pairs_nth[OF i] eq)
  show "wide_children_array ls rs R d ! pK False ?n i = (cut_lists rs ! (3*i+1),d) \<and>
       wide_outer_array ls rs R ! pA False ?n i = (Suc (pK False ?n i),cut_lists rs ! (3*i)) \<and>
       wide_outer_array ls rs R ! pZ False ?n i = (0,cut_lists rs ! (3*i+2))"
    by (simp only: pK_def pA_def pZ_def if_False eq(1) core_even[OF ix(5,6)] core_odd[OF ix(5,4)]
       nth_map[OF ix(1)] nth_map[OF ix(2)] nth_map[OF ix(3)] k a z cut_lists_nth[OF i] simp_thms)
qed


subsection \<open>Filling the gap between the two groups\<close>

definition wpack :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    nat list option list \<Rightarrow> nat list option list \<Rightarrow> (wide_slots,ecost) nrest" where
  "wpack TY d nl nr r1 r2 lefts rights = doN {
     ASSERT (nl + nr < max_snat LENGTH('l));
     m \<leftarrow> SPECc2 ''add'' (+) nl nr;
     ASSERT (m + 1 < max_snat LENGTH('l) \<and> 2 * m + 1 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     nk \<leftarrow> SPECc2 ''add'' (+) m 1;
     ks \<leftarrow> mop_oarray_new nk;
     p \<leftarrow> SPECc2 ''mul'' (*) 2 m;
     no \<leftarrow> SPECc2 ''add'' (+) p 1;
     os \<leftarrow> mop_oarray_new no;
     slots \<leftarrow> wscatter TY True m d nl lefts (ks,os);
     (ks,os) \<leftarrow> wscatter TY False m d nr rights slots;
     ASSERT (2*nl < max_snat LENGTH('l) \<and> nl+1 < max_snat LENGTH('l));
     mid \<leftarrow> SPECc2 ''mul'' (*) 2 nl;
     tag \<leftarrow> SPECc2 ''add'' (+) nl 1;
     ks \<leftarrow> mop_oarray_upd ks nl (r1,d);
     os \<leftarrow> mop_oarray_upd os mid (tag,r2);
     RETURN (ks,os) }"

sepref_register "wpack TYPE('l::len2)"

sepref_def wpack_impl is "uncurry6 (PR_CONST (wpack TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d
      *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wide_slots_assn TYPE('l)"
  unfolding PR_CONST_def wpack_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "layout_arrays d ls rs R \<equiv>
   (map Some (wide_children_array ls rs R d),map Some (wide_outer_array ls rs R))"

lemma middle_kid:
  "wide_children_array ls rs R d ! length ls = (sorted_list_of_set R,d)"
proof -
  have eq: "wide_mid (group_pads ls) R (group_pads rs) ! length ls = R"
    using nth_append_length[of "group_pads ls" R "rev (group_pads rs)"] by simp
  show ?thesis by (subst nth_map) (simp_all add: eq)
qed

lemma middle_core:
  "wide_outer_array ls rs R ! (2 * length ls) = (length ls+1, sorted_list_of_set R)"
proof -
  let ?os = "wide_mid (wide_pairs ls) R (wide_pairs rs)"
  have eq: "?os ! (2 * length ls) = R"
    using nth_append_length[of "wide_pairs ls" R "rev (wide_pairs rs)"] by simp
  have size: "2 * Suc (length ls + length rs) \<le> Suc (length (wide_outer_values ls rs R))"
    by (simp add: distrib_left)
  have v: "length ls < Suc (length ls + length rs)" by simp
  show ?thesis unfolding core_even[OF size v] by (subst nth_map) (simp_all add: eq)
qed

theorem wpack_bound:
  assumes fit: "3 * (length ls + length rs) + 3 < max_snat LENGTH('l::len2)"
  shows "wpack TYPE('l) d (length ls) (length rs) (sorted_list_of_set R) (sorted_list_of_set R)
     (map Some (cut_lists ls)) (map Some (cut_lists rs))
    \<le> SPECT (emb (\<lambda>x. x = layout_arrays d ls rs R)
      (lift_acost ((4 * (length ls + length rs) + 14) *m Kshape0)))"
proof -
  let ?m = "length ls + length rs" and ?l = "length ls" and ?r = "length rs"
  let ?ks = "wide_children_array ls rs R d" and ?os = "wide_outer_array ls rs R"
  let ?K = "filled_ends ?m ?l ?r ?ks" and ?O = "filled_ends (2 * ?m) (2*?l) (2*?r) ?os"
  note K = Kshape0_parts
  have sizes: "?m < max_snat LENGTH('l)"
    "?m+1 < max_snat LENGTH('l) \<and> 2 * ?m+1 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)"
    "2*?l < max_snat LENGTH('l) \<and> ?l+1 < max_snat LENGTH('l)" using fit by arith+
  have room: "?l + 0 \<le> ?m" "?r + ?l \<le> ?m" by arith+
  note left = wscatter_bound[OF room(1) wide_left_targets[where R=R and d=d] fit, unfolded if_True mult_zero_right filled_empty]
  note right = wscatter_bound[OF room(2) wide_right_targets[where R=R and d=d] fit, unfolded if_False mult_zero_right]
  note k = filled_final[where l="?l" and r="?r" and xs="?ks", OF refl wide_array_sizes(1)]
  note o = filled_final[where l="2*?l" and r="2*?r" and xs="?os", OF distrib_left[symmetric] wide_array_sizes(3)]
  have slots: "?l < length ?K" "2*?l < length ?O" by simp_all
  note putk = upd_K[OF slots(1) k(1) K(7), of "(sorted_list_of_set R,d)"]
  note puto = upd_K[OF slots(2) o(1) K(7), of "(?l+1,sorted_list_of_set R)"]
  note alloc = spec_weaken[OF oarray_new_spec narray_new_K[OF K(10)]]
  show ?thesis unfolding wpack_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF sizes(1)])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_assertK[OF sizes(2)])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF left], hypsubst)
     apply (rule spec_bindK[OF right], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_assertK[OF sizes(3)])
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF putk], hypsubst)
     apply (rule spec_bindK[OF puto], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: k(2)[unfolded middle_kid] o(2)[unfolded middle_core])
    by arith
qed

lemmas wpack_llvm =
  llvm_costed_refinement[OF wpack_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wpack_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wpack_llvm})
  then () else error "Unexpected oracle in the construction of the wide arrays"
\<close>

end
