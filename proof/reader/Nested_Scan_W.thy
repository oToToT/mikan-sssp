section \<open>Two peel widths with four forward cursors\<close>
theory Nested_Scan_W
  imports Nested_Seed
begin

type_synonym wquad = "(nat \<times> nat) \<times> (nat \<times> nat) \<times> (nat \<times> nat) \<times> (nat \<times> nat)"
abbreviation "wquad_assn TY \<equiv> wpair_assn TY \<times>\<^sub>a wpair_assn TY \<times>\<^sub>a wpair_assn TY \<times>\<^sub>a wpair_assn TY"

definition wseek :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat
    \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wseek TY mass pts D S i p = doN {
      r \<leftarrow> wrad TY D S i;
      wadv TY mass pts r p }"

definition wnext4 :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wquad \<Rightarrow> (wquad,ecost) nrest" where
  "wnext4 TY mass pts D S g i x = (case x of (a,b,c,d) \<Rightarrow> doN {
     ASSERT (i+1 < max_snat LENGTH('l) \<and> i+g < max_snat LENGTH('l));
     u \<leftarrow> wsubz i g;
     v \<leftarrow> SPECc2 ''add'' (+) i 1;
     w \<leftarrow> SPECc2 ''add'' (+) i g;
     a' \<leftarrow> wseek TY mass pts D S u a;
     b' \<leftarrow> wseek TY mass pts D S i b;
     c' \<leftarrow> wseek TY mass pts D S v c;
     d' \<leftarrow> wseek TY mass pts D S w d;
     RETURN (a',b',c',d') })"

definition wquad_test :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wquad \<Rightarrow> (bool,ecost) nrest" where
  "wquad_test TY bt L T g x = (case x of ((p,a),(q,b),(r,c),(s,d)) \<Rightarrow> doN {
     df \<leftarrow> wdtab bt T b;
     ASSERT (24 < max_snat LENGTH('l) \<and> 12 < max_snat LENGTH('l)
       \<and> 24*L < max_snat LENGTH('l) \<and> 12*L < max_snat LENGTH('l)
       \<and> b*df < max_snat LENGTH('l) \<and> df*g < max_snat LENGTH('l) \<and> b*(df*g) < max_snat LENGTH('l));
     skin \<leftarrow> wsubz c b;
     peel \<leftarrow> wsubz d a;
     l24 \<leftarrow> SPECc2 ''mul'' (*) 24 L;
     l12 \<leftarrow> SPECc2 ''mul'' (*) 12 L;
     bd \<leftarrow> SPECc2 ''mul'' (*) b df;
     dg \<leftarrow> SPECc2 ''mul'' (*) df g;
     bdg \<leftarrow> SPECc2 ''mul'' (*) b dg;
     z \<leftarrow> wdivz bd l24;
     y \<leftarrow> wdivz bdg l12;
     t \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) skin z;
     u \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) peel y;
     SPECc2 ''and'' (\<and>) t u })"

sepref_register "wseek TYPE('l::len2)" "wnext4 TYPE('l::len2)" "wquad_test TYPE('l::len2)"

sepref_def wseek_impl is "uncurry5 (PR_CONST (wseek TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpair_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpair_assn TYPE('l)"
  unfolding PR_CONST_def wseek_def by sepref_solver

sepref_def wnext4_impl is "uncurry6 (PR_CONST (wnext4 TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wquad_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wquad_assn TYPE('l)"
  unfolding PR_CONST_def wnext4_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wquad_test_impl is "uncurry4 (PR_CONST (wquad_test TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wquad_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wquad_test_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context rreader
begin

abbreviation "cursor i \<equiv> (ct i,wt i)"
abbreviation "quad g i \<equiv> (cursor (i-g), cursor i, cursor (Suc i), cursor (i+g))"
abbreviation "visits g i \<equiv> ct (i-g) + ct i + ct (Suc i) + ct (i+g)"

lemma visits_mono: "i \<le> j \<Longrightarrow> visits g i \<le> visits g j" by (intro add_le_mono ct_mono) simp_all
lemma visits_bound: "visits g i \<le> 4*q"
  using cnt_le[of ps "rad (i-g)"] cnt_le[of ps "rad i"] cnt_le[of ps "rad (Suc i)"] cnt_le[of ps "rad (i+g)"] by arith

end

context cap_word_reader
begin

lemma seek_bounds:
  assumes "i \<le> 4*G*n"
  shows "D*i < max_snat LENGTH('l)" "i < max_snat LENGTH('l)"
proof -
  have le: "i \<le> 4*G*Suc n" using assms by simp
  show "D*i < max_snat LENGTH('l)" "i < max_snat LENGTH('l)"
    using le mult_le_mono2[OF le, of D] sizes(3,4) bm by arith+
qed

lemma seek:
  assumes i: "i \<le> 4*G*n" and p: "p \<le> ct i" and s: "s = vol_pts mass (take p ps)"
  shows "wseek TYPE('l) mass pts D S i (p,s) \<le> capped_word (cursor i) (6*(ct i-p)+4)"
proof -
  note A = adv_spec[OF p s]
  have pq: "p \<le> q" by (rule order_trans[OF p cnt_le])
  note W = simr_mono[OF wadv_simr[OF records indices pq s sizes(1,2) bm] cursor_le]
  have adv: "wadv TYPE('l) mass pts (rad i) (p,s) \<le> capped_word (cursor i) (6*(ct i-p)+3)"
    by (rule spec_moreK[OF W[unfolded simr_def] A(2), unfolded A(1)])
  show ?thesis unfolding wseek_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF cpass_rad[OF seek_bounds(1)[OF i]]], hypsubst)
     apply (rule adv)
    by arith
qed

lemma quad_test:
  assumes g: "g \<le> G"
  shows "wquad_test TYPE('l) bt L T g (quad g i) \<le> capped_word (band_cut_test L T g wt i) 13"
proof -
  have u: "g \<le> B" using g sizes(3) unfolding mult_Suc_right by arith
  have s: "wt i \<le> B" by (rule order_trans[OF wt_le sizes(2)])
  have d: "dtab bt T (wt i) \<le> B" by (rule order_trans[OF dtab_le sizes(5)])
  have ti: "T div wt i < length bt" by (rule le_less_trans[OF div_le_dividend table])
  show ?thesis unfolding wquad_test_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF cpass_tab[OF ti]], hypsubst)
     apply (rule spec_assertK, use fits(4) fL fits(2)[OF s d] fits(2)[OF d u] fits(3)[OF s d u] in arith)
     apply (rule spec_bindK[OF cpass_sub], hypsubst)+
     apply (rule spec_bindK[OF cpass_mul], hypsubst)+
     apply (rule spec_bindK[OF cpass_div], hypsubst)+
     apply (rule spec_bindK[OF cpass_cmp], hypsubst)+
     apply (rule spec_postK[OF cpass_and], simp only: deficit_tab band_cut_test_def dy_shell_def)
    by simp
qed

end

abbreviation "empty4 \<equiv> ((0,0),(0,0),(0,0),(0,0)) :: wquad"

context cap_word_reader
begin

lemma next4:
  assumes g: "0 < g" and inrange: "i+g \<le> 4*G*n"
    and s0: "wseek TYPE('l) mass pts D S (i-g) a \<le> capped_word (cursor (i-g)) t0"
    and s1: "wseek TYPE('l) mass pts D S i b \<le> capped_word (cursor i) t1"
    and s2: "wseek TYPE('l) mass pts D S (Suc i) c \<le> capped_word (cursor (Suc i)) t2"
    and s3: "wseek TYPE('l) mass pts D S (i+g) d \<le> capped_word (cursor (i+g)) t3"
  shows "wnext4 TYPE('l) mass pts D S g i (a,b,c,d) \<le> capped_word (quad g i) (t0+t1+t2+t3+3)"
  unfolding wnext4_def prod.case
  apply (rule spec_moreK)
   apply (rule spec_assertK, use seek_bounds(2)[OF inrange] g in arith)
   apply (rule spec_bindK[OF cpass_sub], hypsubst)
   apply (rule spec_bindK[OF cpass_add], hypsubst)+
   apply (simp only: add_Suc_right add_0_right One_nat_def)
   apply (rule spec_bindK[OF s0], hypsubst)
   apply (rule spec_bindK[OF s1], hypsubst)
   apply (rule spec_bindK[OF s2], hypsubst)
   apply (rule spec_bindK[OF s3], hypsubst)
   apply (rule spec_retK[where n=0], rule refl)
  by arith

lemma next4_first:
  assumes g: "0 < g" and inrange: "i+g \<le> 4*G*n"
  shows "wnext4 TYPE('l) mass pts D S g i empty4 \<le> capped_word (quad g i) (6*visits g i+19)"
proof -
  have st: "wseek TYPE('l) mass pts D S j (0,0) \<le> capped_word (cursor j) (6*(ct j-0)+4)"
    if "j \<le> i+g" for j
    by (rule seek[OF order_trans[OF that inrange] zero_le]) (simp add: vol_pts_def)
  show ?thesis
    apply (rule spec_moreK)
     apply (rule next4[OF g inrange st st st st]; use g in arith)
    by arith
qed

lemma next4_step:
  assumes g: "0 < g" and inrange: "Suc i+g \<le> 4*G*n"
  shows "wnext4 TYPE('l) mass pts D S g (Suc i) (quad g i) \<le>
    capped_word (quad g (Suc i)) (6*(visits g (Suc i)-visits g i)+19)"
proof -
  have st: "wseek TYPE('l) mass pts D S j (cursor h) \<le> capped_word (cursor j) (6*(ct j-ct h)+4)"
    if "j \<le> Suc i+g" "h \<le> j" for h j
    by (rule seek[OF order_trans[OF that(1) inrange] ct_mono[OF that(2)] at_ct])
  have x: "ct (i-g) \<le> ct (Suc i-g)" "ct i \<le> ct (Suc i)" "ct (Suc i) \<le> ct (Suc (Suc i))" "ct (i+g) \<le> ct (Suc i+g)"
    by (rule ct_mono, simp)+
  have le_add_diff_inverse: "m \<le> j \<Longrightarrow> m + (j-m) = j" for m j :: nat by arith
  have y: "visits g i \<le> visits g (Suc i)" by (rule visits_mono) simp
  show ?thesis
    apply (rule spec_moreK)
     apply (rule next4[OF g inrange st st st st]; use g in arith)
    using le_add_diff_inverse[OF x(1)] le_add_diff_inverse[OF x(2)]
      le_add_diff_inverse[OF x(3)] le_add_diff_inverse[OF x(4)]
      le_add_diff_inverse[OF y]
    by linarith
qed

end

end
