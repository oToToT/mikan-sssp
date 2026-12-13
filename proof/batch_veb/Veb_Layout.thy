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

end
