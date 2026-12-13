section \<open>Addressing the van Emde Boas set\<close>
theory Veb_Layout
  imports "Mikan_Batch_Grids.Separate_Grids"
begin

text \<open>A key uses w bits. The root stores only its minimum. The next
cells contain the summary and then the clusters in order. At width one
we use one word per key. The unused tail of a large node allows us to
compute every address with a fixed number of word operations.\<close>

definition vspace :: "nat \<Rightarrow> nat" where
  "vspace w = 3 * 2^w - 4"

abbreviation "vlo (w::nat) \<equiv> w div 2"
abbreviation "vhi (w::nat) \<equiv> w - vlo w"
abbreviation "vbase (w::nat) \<equiv> (2::nat)^vlo w"
abbreviation "vcount (w::nat) \<equiv> (2::nat)^vhi w"

definition vchild :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "vchild p w i = Suc p + vspace (vhi w) + i * vspace (vlo w)"

lemma vspace_one[simp]: "vspace 1 = 2"
  by (simp add: vspace_def)

lemma vbits:
  assumes "1 < w"
  shows "0 < vlo w" "0 < vhi w" "vlo w < w" "vhi w < w" "vlo w \<le> vhi w"
  using assms by arith+

lemma vpow:
  "(2::nat)^w = vcount w * vbase w"
  by (simp add: power_add[symmetric])

lemma vspace_eq:
  assumes "0 < w"
  shows "vspace w + 4 = 3*2^w"
proof -
  have "(2::nat)^1 \<le> 2^w" by (rule power_increasing) (use assms in auto)
  then show ?thesis by (simp add: vspace_def)
qed

lemma vspace_pos: "0 < w \<Longrightarrow> 0 < vspace w"
  using vspace_eq[of w] power_increasing[of 1 w "2::nat"] by (simp; arith)

lemma vlayout:
  assumes "1 < w"
  shows "1 + vspace (vhi w) + vcount w * vspace (vlo w) \<le> vspace w"
proof -
  have sz: "vcount w * vspace (vlo w) + vcount w * 4 = 3 * 2^w"
    using arg_cong[OF vspace_eq[OF vbits(1)[OF assms]], where f="\<lambda>n. vcount w * n"]
    by (simp only: distrib_left vpow[of w] mult.left_commute[of _ 3])
  have "1 \<le> vcount w" by simp
  then show ?thesis using sz vspace_eq[OF vbits(2)[OF assms]] vspace_eq[of w] assms by linarith
qed

lemma vchild_left:
  "Suc p + vspace (vhi w) \<le> vchild p w i"
  by (simp add: vchild_def)

lemma vchild_disjoint:
  assumes "i < j"
  shows "vchild p w i + vspace (vlo w) \<le> vchild p w j"
  using mult_le_mono1[OF Suc_leI[OF assms], of "vspace (vlo w)"] by (simp add: vchild_def add.assoc)

lemma vchild_inside:
  assumes "1 < w" "i < vcount w"
  shows "vchild p w i + vspace (vlo w) \<le> p + vspace w"
  using vchild_disjoint[OF assms(2), where p=p and w=w] vlayout[OF assms(1)]
  unfolding vchild_def by linarith

lemma vsum_inside:
  "1 < w \<Longrightarrow> Suc p + vspace (vhi w) \<le> p + vspace w"
  using vlayout[of w] by linarith

lemma vdepth:
  assumes "1 < w" "w \<le> (2::nat)^Suc k"
  shows "vlo w \<le> 2^k" "vhi w \<le> 2^k"
  using assms by (simp only: power_Suc; arith)+

text \<open>These sets describe the keys below the root. The caller
  takes the minimum out before forming either set.\<close>

definition vindex :: "nat \<Rightarrow> nat set \<Rightarrow> nat set" where
  "vindex w S = (\<lambda>x. x div vbase w) ` S"

definition vcluster :: "nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat set" where
  "vcluster w S i = {y. y < vbase w \<and> i * vbase w + y \<in> S}"

lemma vindex_iff:
  "i \<in> vindex w S \<longleftrightarrow> vcluster w S i \<noteq> {}"
proof
  assume "i \<in> vindex w S"
  then obtain x where x: "x \<in> S" "i = x div vbase w" unfolding vindex_def by blast
  have "x mod vbase w \<in> vcluster w S i" unfolding vcluster_def x(2) using x(1) by (simp add: div_mult_mod_eq)
  then show "vcluster w S i \<noteq> {}" by blast
next
  assume "vcluster w S i \<noteq> {}"
  then obtain y where y: "y < vbase w" "i*vbase w+y \<in> S" unfolding vcluster_def by blast
  have "(i*vbase w+y) div vbase w = i" using y(1) by (simp add: add.commute)
  then show "i \<in> vindex w S" unfolding vindex_def using y(2) by force
qed

lemma vindex_insert:
  "vindex w (insert x S) = insert (x div vbase w) (vindex w S)"
  by (simp add: vindex_def)

lemma vcluster_insert:
  "vcluster w (insert x S) i =
    (if i = x div vbase w then insert (x mod vbase w) (vcluster w S i) else vcluster w S i)"
proof -
  have eq: "i*vbase w+y = x \<longleftrightarrow> i = x div vbase w \<and> y = x mod vbase w" if "y < vbase w" for y
    by (auto simp: that add.commute div_mult_mod_eq mod_div_mult_eq)
  show ?thesis unfolding vcluster_def using eq
    by (auto split: if_splits)
qed

lemma vindex_bound:
  assumes "x < (2::nat)^w"
  shows "x div vbase w < vcount w"
  using assms unfolding div_less_iff_less_mult[OF zero_less_power, OF zero_less_numeral]
  by (simp only: vpow[of w])

lemma vindex_empty[simp]: "vindex w {} = {}"
  by (simp add: vindex_def)

lemma vcluster_empty[simp]: "vcluster w {} i = {}"
  by (simp add: vcluster_def)

subsection \<open>The array invariant of the integer set\<close>

definition vmark :: "nat \<Rightarrow> nat set \<Rightarrow> nat" where
  "vmark z S = (if S={} then z else Min S)"

abbreviation "vrest (S::nat set) \<equiv> S - {Min S}"

definition vfirst :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "vfirst z p w a = (if w=1 \<and> a!p=z then a!Suc p else a!p)"

function vrep :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat list \<Rightarrow> bool" where
  "vrep z p w S a \<longleftrightarrow>
    0 < w \<and> 2^w \<le> z \<and> p + vspace w \<le> length a \<and> S \<subseteq> {..<2^w} \<and>
    (if 1 < w then
       a!p = vmark z S \<and>
       vrep z (Suc p) (vhi w) (vindex w (vrest S)) a \<and>
       (\<forall>i<vcount w. vrep z (vchild p w i) (vlo w) (vcluster w (vrest S) i) a)
     else (\<forall>k<2. a!(p+k) = (if k\<in>S then k else z)))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(z,p,w,S,a). w)") (auto intro: vbits)

declare vrep.simps[simp del]

lemma vrep_data:
  assumes rep: "vrep z p w S a"
  shows "0 < w" "2^w \<le> z" "p + vspace w \<le> length a" "S \<subseteq> {..<2^w}"
  using rep by (subst (asm) vrep.simps; blast)+

lemma vrep_finite: "vrep z p w S a \<Longrightarrow> finite S"
  by (rule finite_subset[OF vrep_data(4) finite_lessThan])

lemma vrep_one:
  "vrep z p 1 S a \<longleftrightarrow> 2 \<le> z \<and> p+2 \<le> length a \<and> S \<subseteq> {..<2} \<and>
   a!p = (if 0\<in>S then 0 else z) \<and> a!Suc p = (if 1\<in>S then 1 else z)"
proof -
  have two: "(\<forall>k<(2::nat). P k) \<longleftrightarrow> P 0 \<and> P 1" for P
    by (auto simp: numeral_2_eq_2 less_Suc_eq)
  show ?thesis by (subst vrep.simps) (simp add: two vspace_def)
qed

lemma vrep_big:
  assumes rep: "vrep z p w S a" and w: "1 < w"
  shows "a!p = vmark z S"
    "vrep z (Suc p) (vhi w) (vindex w (vrest S)) a"
    "i < vcount w \<Longrightarrow> vrep z (vchild p w i) (vlo w) (vcluster w (vrest S) i) a"
  using rep w by (subst (asm) vrep.simps; auto)+

lemma vrep_read:
  assumes rep: "vrep z p w S a"
  shows "vfirst z p w a = vmark z S"
proof (cases "1 < w")
  case True
  then show ?thesis using vrep_big(1)[OF rep True] by (simp add: vfirst_def)
next
  case False
  have w: "w = 1" using False vrep_data(1)[OF rep] by arith
  have r: "vrep z p 1 S a" using rep unfolding w .
  have sets: "S = {} \<or> S = {0} \<or> S = {1} \<or> S = {0,1}"
    using vrep_data(4)[OF r] by (simp add: numeral_2_eq_2 lessThan_Suc; blast)
  show ?thesis using sets r unfolding w
    by (elim disjE) (auto simp: vrep_one[unfolded One_nat_def] vfirst_def vmark_def)
qed

lemma vrep_min:
  assumes rep: "vrep z p w S a" and ne: "S \<noteq> {}"
  shows "vfirst z p w a \<in> S" "vfirst z p w a < 2^w" "vfirst z p w a < z"
proof -
  have mem: "vfirst z p w a \<in> S"
    using Min_in[OF vrep_finite[OF rep] ne] by (simp add: vrep_read[OF rep] vmark_def ne)
  then have lt: "vfirst z p w a < 2^w" using vrep_data(4)[OF rep] by auto
  show "vfirst z p w a \<in> S" "vfirst z p w a < 2^w" "vfirst z p w a < z"
    using mem lt vrep_data(2)[OF rep] by auto
qed

lemma vrep_empty_iff:
  "vrep z p w S a \<Longrightarrow> vfirst z p w a = z \<longleftrightarrow> S = {}"
  using vrep_min(3)[of z p w S a] by (cases "S={}") (auto simp: vrep_read vmark_def)

lemma vrep_init:
  assumes pos: "0 < w" and top: "2^w \<le> z" and fit: "p + vspace w \<le> length a"
    and init: "\<And>q. p \<le> q \<Longrightarrow> q < p + vspace w \<Longrightarrow> a!q=z"
  shows "vrep z p w {} a"
  using pos top fit init
proof (induction w arbitrary: p rule: less_induct)
  case (less w)
  show ?case
  proof (cases "1 < w")
    case False
    have w: "w = 1" using False less.prems(1) by simp
    show ?thesis using less.prems unfolding w by (simp add: vspace_def vrep_one[unfolded One_nat_def])
  next
    case True
    note b = vbits[OF True]
    have lim: "2^k \<le> z" if "k < w" for k
      by (rule order_trans[OF power_increasing _]) (use that less.prems(2) in auto)
    have head: "a!p=z" by (rule less.prems(4)) (use vspace_pos[OF less.prems(1)] in auto)
    have sum: "vrep z (Suc p) (vhi w) {} a"
      by (rule less.IH[OF b(4,2) lim[OF b(4)]])
        (use vsum_inside[OF True, of p] less.prems in auto)
    have kids: "vrep z (vchild p w i) (vlo w) {} a" if "i<vcount w" for i
      by (rule less.IH[OF b(3,1) lim[OF b(3)]])
        (use vchild_inside[OF True that, of p] vchild_left[of p w i] less.prems in auto)
    show ?thesis by (subst vrep.simps) (use less.prems True head sum kids in \<open>simp add: vmark_def\<close>)
  qed
qed

text \<open>A node can be changed independently of its siblings. The
  proof also covers unused space at the end of a node.\<close>

definition vframe :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "vframe p w a b \<longleftrightarrow> length a = length b \<and>
      (\<forall>q. q < p \<or> p + vspace w \<le> q \<longrightarrow> a!q=b!q)"

lemma vframe_refl[simp]: "vframe p w a a" by (simp add: vframe_def)

lemma vframe_length: "vframe p w a b \<Longrightarrow> length b = length a"
  unfolding vframe_def by simp

lemma vframe_trans: "vframe p w a b \<Longrightarrow> vframe p w b c \<Longrightarrow> vframe p w a c"
  unfolding vframe_def by auto

lemma vframe_lift:
  assumes "vframe q h a b" "p \<le> q" "q + vspace h \<le> p + vspace w"
  shows "vframe p w a b"
  using assms unfolding vframe_def by (meson le_trans not_le)

lemma vframe_change:
  assumes "p \<le> q" "q < p + vspace w"
  shows "vframe p w a (a[q:=x])"
  using assms unfolding vframe_def by (auto simp: nth_list_update)

lemma vrep_cong:
  assumes rep: "vrep z p w S a" and len: "length a = length b"
    and eq: "\<And>q. p \<le> q \<Longrightarrow> q < p + vspace w \<Longrightarrow> a!q=b!q"
  shows "vrep z p w S b"
  using rep eq
proof (induction w arbitrary: p S rule: less_induct)
  case (less w)
  note data = vrep_data[OF less.prems(1)]
  note eq = less.prems(2)
  show ?case
  proof (cases "1<w")
    case False
    then have w: "w=1" using data(1) by simp
    show ?thesis using less.prems(1) eq[of p] eq[of "Suc p"] len
      unfolding w vrep_one vspace_one by simp
  next
    case True
    note big = vrep_big[OF less.prems(1) True]
    have head: "b!p = vmark z S" using eq[of p] big(1) vspace_pos[OF data(1)] by simp
    have sum: "vrep z (Suc p) (vhi w) (vindex w (vrest S)) b"
      by (rule less.IH[OF vbits(4)[OF True] big(2)], rule eq)
         (use vsum_inside[OF True, of p] in auto)
    have kids: "vrep z (vchild p w i) (vlo w) (vcluster w (vrest S) i) b"
      if i: "i < vcount w" for i
      by (rule less.IH[OF vbits(3)[OF True] big(3)[OF i]], rule eq)
         (use vchild_left[of p w i] vchild_inside[OF True i, of p] in auto)
    show ?thesis by (subst vrep.simps) (use True data len head sum kids in auto)
  qed
qed

lemma vrep_frame:
  assumes "vrep z p w S a" "vframe q h a b" "p + vspace w \<le> q \<or> q + vspace h \<le> p"
  shows "vrep z p w S b"
  by (rule vrep_cong[OF assms(1)]) (use assms(2,3) in \<open>auto simp: vframe_def\<close>)

end
