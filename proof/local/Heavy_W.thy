section \<open>Constructing a heavy node at a given grid width\<close>
theory Heavy_W
  imports Fine_Pick_W
begin

subsection \<open>Positions of the records\<close>

text \<open>Record \<open>i\<close> of a search writes \<open>i + 1\<close> at its vertex; the second pass writes zeros back.\<close>

definition wpwb :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wpwb TY pts i a = doN {
     (k, v) \<leftarrow> mop_dnth pts i;
     ASSERT (i + 1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''add'' (+) i 1;
     mop_array_upd a v j }"

definition wpcb :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wpcb pts i a = doN { (k, v) \<leftarrow> mop_dnth pts i; mop_array_upd a v 0 }"

definition wposw :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wposw TY pts a = doN { n \<leftarrow> mop_dlen pts; wfor TY 0 n (wpwb TY pts) a }"

definition wposc :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wposc TY pts a = doN { n \<leftarrow> mop_dlen pts; wfor TY 0 n (wpcb pts) a }"

sepref_register "wpwb TYPE('l::len2)" wpcb "wposw TYPE('l::len2)" "wposc TYPE('l::len2)"

sepref_def wpwb_impl is "uncurry2 (PR_CONST (wpwb TYPE('l::len2)))"
  :: "(bkt_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wpwb_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpcb_impl is "uncurry2 wpcb"
  :: "(bkt_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding wpcb_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wposw_impl is "uncurry (PR_CONST (wposw TYPE('l::len2)))"
  :: "(bkt_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wposw_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wposc_impl is "uncurry (PR_CONST (wposc TYPE('l::len2)))"
  :: "(bkt_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wposc_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The filters\<close>

text \<open>Every set of the heavy node is a filter of the piece by a test on the two positions
  \<open>x = pa ! v\<close> and \<open>y = qa ! v\<close>: \<open>inpos\<close> literals with thresholds, a literal dropped by a
  flag or by a zero threshold.\<close>

definition hpred :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "hpred wx a b wy c e x y \<longleftrightarrow> (\<not> wx \<or> (0 < x \<and> x \<le> a)) \<and> \<not> (0 < x \<and> x \<le> b)
     \<and> (\<not> wy \<or> (0 < y \<and> y \<le> c)) \<and> \<not> (0 < y \<and> y \<le> e)"

definition winp :: "nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "winp x a = doN {
     p \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 x;
     q \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) x a;
     SPECc2 ''and'' (\<and>) p q }"

definition whpred :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "whpred wx a b wy c e x y = doN {
     l1 \<leftarrow> winp x a;
     n1 \<leftarrow> SPECc1 ''add'' Not wx;
     t1 \<leftarrow> SPECc2 ''or'' (\<or>) n1 l1;
     l2 \<leftarrow> winp x b;
     t2 \<leftarrow> SPECc1 ''add'' Not l2;
     l3 \<leftarrow> winp y c;
     n3 \<leftarrow> SPECc1 ''add'' Not wy;
     t3 \<leftarrow> SPECc2 ''or'' (\<or>) n3 l3;
     l4 \<leftarrow> winp y e;
     t4 \<leftarrow> SPECc1 ''add'' Not l4;
     u \<leftarrow> SPECc2 ''and'' (\<and>) t1 t2;
     w \<leftarrow> SPECc2 ''and'' (\<and>) t3 t4;
     SPECc2 ''and'' (\<and>) u w }"

definition wfb :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wfb TY Ps pa qa wx a b wy c e i acc = doN {
     v \<leftarrow> mop_array_nth Ps i;
     x \<leftarrow> mop_array_nth pa v;
     y \<leftarrow> mop_array_nth qa v;
     t \<leftarrow> whpred wx a b wy c e x y;
     MIf t (doN { ASSERT (length acc + length acc + 1 < max_snat LENGTH('l)); mop_dpush acc v }) (RETURN acc) }"

definition wfilt :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "wfilt TY Ps np pa qa wx a b wy c e = doN {
     acc \<leftarrow> mop_dempty (snat_assn' TY) TY;
     wfor TY 0 np (wfb TY Ps pa qa wx a b wy c e) acc }"

sepref_register winp whpred "wfb TYPE('l::len2)" "wfilt TYPE('l::len2)"

sepref_def winp_impl is "uncurry winp"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding winp_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def whpred_impl is "uncurry7 whpred"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn"
  unfolding whpred_def
  by sepref

sepref_def wfb_impl is "uncurry10 (PR_CONST (wfb TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wfb_def
  by sepref

sepref_def wfilt_impl is "uncurry9 (PR_CONST (wfilt TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wfilt_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>The set \<open>k3\<close> is both a child and an outer piece of the node, so it is built twice.\<close>

definition wfilt2 :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> (nat list \<times> nat list, ecost) nrest" where
  "wfilt2 TY Ps np pa qa wx a b wy c e = doN {
     x \<leftarrow> wfilt TY Ps np pa qa wx a b wy c e;
     y \<leftarrow> wfilt TY Ps np pa qa wx a b wy c e;
     RETURN (x, y) }"

sepref_register "wfilt2 TYPE('l::len2)"

sepref_def wfilt2_impl is "uncurry9 (PR_CONST (wfilt2 TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a vs_assn TYPE('l) \<times>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wfilt2_def
  by sepref

subsection \<open>The radii and the thresholds\<close>

definition wrads :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat, ecost) nrest" where
  "wrads TY D hw hs i j = doN {
     ASSERT (i + 1 < max_snat LENGTH('l) \<and> j + 1 < max_snat LENGTH('l));
     ri \<leftarrow> whvr TY D hs i;
     i1 \<leftarrow> SPECc2 ''add'' (+) i 1;
     ri1 \<leftarrow> whvr TY D hs i1;
     ASSERT (ri + hw < max_snat LENGTH('l));
     rih \<leftarrow> SPECc2 ''add'' (+) ri hw;
     ril \<leftarrow> wsubz ri hw;
     rj \<leftarrow> whvr TY D hs j;
     j1 \<leftarrow> SPECc2 ''add'' (+) j 1;
     rj1 \<leftarrow> whvr TY D hs j1;
     ASSERT (rj + hw < max_snat LENGTH('l));
     rjh \<leftarrow> SPECc2 ''add'' (+) rj hw;
     rjl \<leftarrow> wsubz rj hw;
     RETURN (hw, ri, ri1, rih, ril, rj, rj1, rjh, rjl) }"

definition wsel :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wsel hw r c = doN { b \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) hw r; MIf b (RETURN c) (RETURN 0) }"

sepref_register "wrads TYPE('l::len2)" wsel

sepref_def wrads_impl is "uncurry4 (PR_CONST (wrads TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)
      \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)
      \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wrads_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsel_impl is "uncurry2 wsel"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding wsel_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_register mop_oarray_new mop_oarray_upd

subsection \<open>Nodes\<close>

text \<open>A node of \<open>Heavy_RAM\<close> without its piece: the children as an ownership array of vertex
  lists with their budgets, the numbers \<open>t\<close> and \<open>bi\<close>, the outer pieces as an ownership array
  of vertex lists with a tag (\<open>0\<close> for none, \<open>k + 1\<close> for core \<open>k\<close>), and the numbers \<open>w\<close> and
  \<open>bo\<close>.\<close>

type_synonym wnode = "(nat list \<times> nat) option list \<times> nat \<times> nat \<times> (nat \<times> nat list) option list \<times> nat \<times> nat"

abbreviation wnode_assn :: "'l::len2 itself \<Rightarrow> wnode \<Rightarrow> _ \<Rightarrow> assn" where
  "wnode_assn TY \<equiv> eoarray_assn (vs_assn TY \<times>\<^sub>a snat_assn' TY) \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY
     \<times>\<^sub>a eoarray_assn (snat_assn' TY \<times>\<^sub>a vs_assn TY) \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

definition wnode :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (wnode, ecost) nrest" where
  "wnode TY D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3' = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 5 < max_snat LENGTH('l)
       \<and> 128 < max_snat LENGTH('l) \<and> 512 < max_snat LENGTH('l) \<and> 128 * hs < max_snat LENGTH('l) \<and> 512 * h < max_snat LENGTH('l));
     ht0 \<leftarrow> wdivz D hs;
     ASSERT (ht0 + 1 < max_snat LENGTH('l));
     ht \<leftarrow> SPECc2 ''add'' (+) ht0 1;
     bi \<leftarrow> SPECc2 ''mul'' (*) 128 hs;
     bo \<leftarrow> SPECc2 ''mul'' (*) 512 h;
     d2 \<leftarrow> wdivz d 2;
     ks \<leftarrow> mop_oarray_new 3;
     ks \<leftarrow> mop_oarray_upd ks 0 (k1, d);
     ks \<leftarrow> mop_oarray_upd ks 1 (k2, d2);
     ks \<leftarrow> mop_oarray_upd ks 2 (k3, d);
     os \<leftarrow> mop_oarray_new 5;
     os \<leftarrow> mop_oarray_upd os 0 (1, o1);
     os \<leftarrow> mop_oarray_upd os 1 (0, o2);
     os \<leftarrow> mop_oarray_upd os 2 (2, o3);
     os \<leftarrow> mop_oarray_upd os 3 (0, o4);
     os \<leftarrow> mop_oarray_upd os 4 (3, k3');
     RETURN (ks, ht, bi, os, hw, bo) }"

sepref_register "wnode TYPE('l::len2)"

sepref_def wnode_impl is "uncurry12 (PR_CONST (wnode TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d
      *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d
      *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wnode_assn TYPE('l)"
  unfolding PR_CONST_def wnode_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The sets of the heavy node\<close>

definition whsets :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (wnode \<times> nat list \<times> nat list, ecost) nrest" where
  "whsets TY mass D d g h hs bandw Ps np T pts qts pa qa = doN {
     i \<leftarrow> wpick TY mass pts D g h hs T;
     j \<leftarrow> wpick TY mass qts D g h hs T;
     pa \<leftarrow> wposw TY pts pa;
     qa \<leftarrow> wposw TY qts qa;
     (hw, ri, ri1, rih, ril, rj, rj1, rjh, rjl) \<leftarrow> wrads TY D bandw hs i j;
     (coc, x1) \<leftarrow> wadv TY mass pts ri (0, 0);
     (cop, x2) \<leftarrow> wadv TY mass pts ri1 (0, 0);
     (cph, x3) \<leftarrow> wadv TY mass pts rih (0, 0);
     (cpl, x4) \<leftarrow> wadv TY mass pts ril (0, 0);
     (cic, x5) \<leftarrow> wadv TY mass qts rj (0, 0);
     (cip, x6) \<leftarrow> wadv TY mass qts rj1 (0, 0);
     (cqh, x7) \<leftarrow> wadv TY mass qts rjh (0, 0);
     (cql, x8) \<leftarrow> wadv TY mass qts rjl (0, 0);
     nl \<leftarrow> wsel hw ri cpl;
     ml \<leftarrow> wsel hw rj cql;
     k1 \<leftarrow> wfilt TY Ps np pa qa True cop 0 False 0 cic;
     k2 \<leftarrow> wfilt TY Ps np pa qa True cop 0 True cip 0;
     (k3, k3') \<leftarrow> wfilt2 TY Ps np pa qa False 0 coc False 0 0;
     o1 \<leftarrow> wfilt TY Ps np pa qa True coc 0 False 0 cic;
     o2 \<leftarrow> wfilt TY Ps np pa qa True coc 0 True cqh ml;
     o3 \<leftarrow> wfilt TY Ps np pa qa True coc 0 True cic 0;
     o4 \<leftarrow> wfilt TY Ps np pa qa True cph nl False 0 0;
     pa \<leftarrow> wposc TY pts pa;
     qa \<leftarrow> wposc TY qts qa;
     nd \<leftarrow> wnode TY D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3';
     RETURN (nd, pa, qa) }"

sepref_register "whsets TYPE('l::len2)"

sepref_def whsets_impl is "uncurry13 (PR_CONST (whsets TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a array_assn (snat_assn' TYPE('l)) \<times>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def whsets_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>Positions\<close>

definition blk_pw :: "(char list, nat) acost" where
  "blk_pw = mop_array_nth_cost + cost ''add'' 1 + mop_array_upd_cost"

definition blk_pc :: "(char list, nat) acost" where
  "blk_pc = mop_array_nth_cost + mop_array_upd_cost"

lemma wfR2_blk_pw: "wfR2 blk_pw" unfolding blk_pw_def by simp
lemma wfR2_blk_pc: "wfR2 blk_pc" unfolding blk_pc_def by simp

lemma wpwb_spec:
  assumes i: "i < length pts" and v: "snd (pts ! i) < length a" and f: "i + 1 < max_snat LENGTH('l::len2)"
  shows "wpwb TYPE('l) pts i a \<le> SPECT (emb (\<lambda>r. r = a[snd (pts ! i) := Suc i]) (lift_acost blk_pw))"
  unfolding wpwb_def mop_dnth_def SPECc2_def mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_pw_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?)
    | ((((elim Pair_inject)+)?, (hypsubst+)?, use i v f in simp); fail))+
  done

lemma wpcb_spec:
  assumes i: "i < length pts" and v: "snd (pts ! i) < length a"
  shows "wpcb pts i a \<le> SPECT (emb (\<lambda>r. r = a[snd (pts ! i) := 0]) (lift_acost blk_pc))"
  unfolding wpcb_def mop_dnth_def SPECc2_def mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_pc_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?)
    | ((((elim Pair_inject)+)?, (hypsubst+)?, use i v in simp); fail))+
  done

lemma fold_pos_len: "length (fold (\<lambda>j a. a[snd (ps ! j) := f j]) xs pa) = length pa"
  by (induction xs arbitrary: pa) simp_all

lemma wposw_eq: "wposw TYPE('l::len2) pts a = wfor TYPE('l) 0 (length pts) (wpwb TYPE('l) pts) a"
  unfolding wposw_def mop_dlen_bind ..

lemma wposc_eq: "wposc TYPE('l::len2) pts a = wfor TYPE('l) 0 (length pts) (wpcb pts) a"
  unfolding wposc_def mop_dlen_bind ..

lemma wposw_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length pa" and n: "length pts < max_snat LENGTH('l::len2)"
    and K: "blk_pw + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (rposw ps pa) (wposw TYPE('l) pts pa)"
proof -
  let ?f = "\<lambda>j a. a[snd (ps ! j) := Suc j]"
  let ?xs = "[0..<length ps]"
  have e: "simr (=) K (rposw ps pa) (wposw TYPE('l) pts pa) \<longleftrightarrow> simr (=) K (tfoldl 4 ?f ?xs pa) (wposw TYPE('l) pts pa)"
    by (rule simr_cong) (simp_all add: tfoldl_parts posw_def)
  have lp: "length ps = length pts" using P by simp
  have T: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 4 ?f ?xs pa) (wfor TYPE('l) 0 (length ?xs) (wpwb TYPE('l) pts) pa)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length ?xs < max_snat LENGTH('l)" using n lp by simp
    show "pa = pa" "True" by simp_all
    show "wfR2 blk_pw" by (rule wfR2_blk_pw)
    show "blk_pw + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K" by (rule K(1), rule K(2))
  next
    fix i t assume i: "i < length ?xs" and t: "t = fold ?f (take i ?xs) pa"
    have il: "i < length pts" using i lp by simp
    have sn: "snd (ps ! i) = snd (pts ! i)" using P il by (simp add: hrec_def)
    have v: "snd (pts ! i) < length t" using V il t fold_pos_len[of ps Suc "take i ?xs" pa] by simp
    have f: "i + 1 < max_snat LENGTH('l)" using il n by simp
    show "wpwb TYPE('l) pts i t \<le> SPECT (emb (\<lambda>t'. t' = ?f (?xs ! i) (fold ?f (take i ?xs) pa) \<and> True) (lift_acost blk_pw))"
      using wpwb_spec[OF il v f] t i sn by simp
  qed
  show ?thesis unfolding e unfolding wposw_eq lp[symmetric] using simr_rel[OF T, of "(=)"] by simp
qed

lemma wposc_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length pa" and n: "length pts < max_snat LENGTH('l::len2)"
    and K: "blk_pc + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (rposc ps pa) (wposc TYPE('l) pts pa)"
proof -
  let ?f = "\<lambda>j a. a[snd (ps ! j) := (0::nat)]"
  let ?xs = "[0..<length ps]"
  have e: "simr (=) K (rposc ps pa) (wposc TYPE('l) pts pa) \<longleftrightarrow> simr (=) K (tfoldl 4 ?f ?xs pa) (wposc TYPE('l) pts pa)"
    by (rule simr_cong) (simp_all add: tfoldl_parts posc_def)
  have lp: "length ps = length pts" using P by simp
  have T: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 4 ?f ?xs pa) (wfor TYPE('l) 0 (length ?xs) (wpcb pts) pa)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length ?xs < max_snat LENGTH('l)" using n lp by simp
    show "pa = pa" "True" by simp_all
    show "wfR2 blk_pc" by (rule wfR2_blk_pc)
    show "blk_pc + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K" by (rule K(1), rule K(2))
  next
    fix i t assume i: "i < length ?xs" and t: "t = fold ?f (take i ?xs) pa"
    have il: "i < length pts" using i lp by simp
    have sn: "snd (ps ! i) = snd (pts ! i)" using P il by (simp add: hrec_def)
    have v: "snd (pts ! i) < length t" using V il t fold_pos_len[of ps "\<lambda>_. 0" "take i ?xs" pa] by simp
    show "wpcb pts i t \<le> SPECT (emb (\<lambda>t'. t' = ?f (?xs ! i) (fold ?f (take i ?xs) pa) \<and> True) (lift_acost blk_pc))"
      using wpcb_spec[OF il v] t i sn by simp
  qed
  show ?thesis unfolding e unfolding wposc_eq lp[symmetric] using simr_rel[OF T, of "(=)"] by simp
qed

subsection \<open>Filters\<close>

definition blk_hp :: "(char list, nat) acost" where
  "blk_hp = cost ''icmp_slt'' 4 + cost ''icmp_sle'' 4 + cost ''and'' 7 + cost ''add'' 4 + cost ''or'' 2"

definition blk_fb :: "(char list, nat) acost" where
  "blk_fb = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + blk_hp + cost ''if'' 1 + dpush_acost"

lemma wfR2_blk_fb: "wfR2 blk_fb"
  unfolding blk_fb_def blk_hp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wfb_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length pa" "Ps ! i < length qa"
    and f: "length acc + length acc + 1 < max_snat LENGTH('l::len2)"
  shows "wfb TYPE('l) Ps pa qa wx a b wy c e i acc \<le> SPECT (emb (\<lambda>r. r = (if hpred wx a b wy c e (pa ! (Ps ! i)) (qa ! (Ps ! i))
      then acc @ [Ps ! i] else acc)) (lift_acost blk_fb))"
  unfolding wfb_def whpred_def winp_def SPECc1_def SPECc2_def mop_array_nth_def mop_list_get_def mop_dpush_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto simp: hpred_def; fail),
      (unfold blk_fb_def blk_hp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def costmult_add_distrib
        costmult_cost lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
    | (use i v f in simp; fail))+
  done

abbreviation hfilt :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "hfilt wx a b wy c e pa qa Ps \<equiv> filter (\<lambda>v. hpred wx a b wy c e (pa ! v) (qa ! v)) Ps"

abbreviation "fcost np \<equiv> cost'_narray_new 0 + (np *m (blk_fb + for_it_cost) + for_exit_cost)"

lemma wfilt_spec:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
    and f: "np + np + 1 < max_snat LENGTH('l)"
  shows "wfilt TYPE('l) Ps np pa qa wx a b wy c e \<le> SPECT (emb (\<lambda>r. r = hfilt wx a b wy c e pa qa Ps) (lift_acost (fcost np)))"
proof -
  let ?P = "\<lambda>v. hpred wx a b wy c e (pa ! v) (qa ! v)"
  have W: "wfor TYPE('l) 0 np (wfb TYPE('l) Ps pa qa wx a b wy c e) []
      \<le> SPECT (emb (\<lambda>r. r = filter ?P (take np Ps)) (lift_acost (sum_list (map (\<lambda>i. blk_fb + for_it_cost) [0..<np]) + for_exit_cost)))"
  proof (rule wfor_rule[where I = "\<lambda>i acc. acc = filter ?P (take i Ps)" and C = "\<lambda>_. blk_fb"])
    show "0 \<le> np" "np < max_snat LENGTH('l)" using np by simp_all
    show "[] = filter ?P (take 0 Ps)" by simp
    show "wfR2 blk_fb" for i :: nat by (rule wfR2_blk_fb)
  next
    fix i acc assume i: "0 \<le> i" "i < np" and I: "acc = filter ?P (take i Ps)"
    have il: "i < length Ps" using i np by simp
    have "length acc \<le> length (take i Ps)" using I length_filter_le[of ?P "take i Ps"] by simp
    then have l: "length acc \<le> np" using il np(1) by simp
    have ff: "length acc + length acc + 1 < max_snat LENGTH('l)" using l f by linarith
    have v: "Ps ! i < length pa" "Ps ! i < length qa" using V il by simp_all
    have fe: "filter ?P (take (Suc i) Ps) = (if ?P (Ps ! i) then acc @ [Ps ! i] else acc)"
      using I il by (simp add: take_Suc_conv_app_nth)
    show "wfb TYPE('l) Ps pa qa wx a b wy c e i acc \<le> SPECT (emb (\<lambda>acc'. acc' = filter ?P (take (Suc i) Ps)) (lift_acost blk_fb))"
      unfolding fe by (rule wfb_spec[OF il v ff])
  qed
  have W': "wfor TYPE('l) 0 np (wfb TYPE('l) Ps pa qa wx a b wy c e) []
      \<le> SPECT (emb (\<lambda>r. r = filter ?P Ps) (lift_acost (np *m (blk_fb + for_it_cost) + for_exit_cost)))"
    using W np(1) by (simp add: sum_list_const_acost)
  show ?thesis unfolding wfilt_def mop_dempty_def
    by (rule spec_bind[where P = "\<lambda>ys. ys = []"]) (simp_all add: W')
qed

lemma wfilt_simr:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
    and f: "np + np + 1 < max_snat LENGTH('l)" and Q: "Q = hfilt wx a b wy c e pa qa Ps"
    and K: "blk_fb + for_it_cost \<le> n *m K" "cost'_narray_new 0 + for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (step (n * length Ps + 1) Q) (wfilt TYPE('l) Ps np pa qa wx a b wy c e)"
proof (rule simrI)
  show "wfilt TYPE('l) Ps np pa qa wx a b wy c e \<le> SPECT (emb (\<lambda>r. r = tval (step (n * length Ps + 1) Q)) (lift_acost (fcost np)))"
    using wfilt_spec[OF np V f] Q by simp
  have "np *m (blk_fb + for_it_cost) + (cost'_narray_new 0 + for_exit_cost) \<le> (n * np + 1) *m K"
    by (rule linear_cost[OF K])
  then show "fcost np \<le> ttime (step (n * length Ps + 1) Q) *m K" using np(1) by (simp add: add_ac)
qed

subsection \<open>The pieces of the node\<close>

definition blk_rd :: "(char list, nat) acost" where
  "blk_rd = blk_wr + blk_wr + blk_wr + blk_wr + cost ''add'' 4 + blk_sz + blk_sz"

definition blk_sl :: "(char list, nat) acost" where "blk_sl = cost ''icmp_sle'' 1 + cost ''if'' 1"

definition blk_nd :: "(char list, nat) acost" where
  "blk_nd = blk_dz + cost ''add'' 1 + cost ''mul'' 2 + blk_dz + cost'_narray_new 3 + cost'_narray_new 5
     + 8 *m mop_array_upd_cost"

lemma wrads_spec:
  assumes A: "Suc i < max_snat LENGTH('l::len2)" "Suc j < max_snat LENGTH('l)"
    "hs + Suc i < max_snat LENGTH('l)" "D * (hs + Suc i) < max_snat LENGTH('l)"
    "hs + Suc j < max_snat LENGTH('l)" "D * (hs + Suc j) < max_snat LENGTH('l)"
    "hvr D hs i + bandw < max_snat LENGTH('l)" "hvr D hs j + bandw < max_snat LENGTH('l)"
  shows "wrads TYPE('l) D bandw hs i j \<le> SPECT (emb (\<lambda>r. r = (bandw, hvr D hs i, hvr D hs (Suc i),
      hvr D hs i + bandw, hvr D hs i - bandw, hvr D hs j, hvr D hs (Suc j),
      hvr D hs j + bandw, hvr D hs j - bandw)) (lift_acost blk_rd))"
proof -
  have di: "D * (hs + i) \<le> D * (hs + Suc i)" "D * (hs + j) \<le> D * (hs + Suc j)" by (intro mult_le_mono2; simp)+
  have Wi: "whvr TYPE('l) D hs i \<le> SPECT (emb (\<lambda>r. r = hvr D hs i) (lift_acost blk_wr))"
    by (rule whvr_spec) (use A di in linarith)+
  have Wj: "whvr TYPE('l) D hs j \<le> SPECT (emb (\<lambda>r. r = hvr D hs j) (lift_acost blk_wr))"
    by (rule whvr_spec) (use A di in linarith)+
  have Wi1: "whvr TYPE('l) D hs (i + 1) \<le> SPECT (emb (\<lambda>r. r = hvr D hs (Suc i)) (lift_acost blk_wr))"
    using whvr_spec[of hs "Suc i" D] A by simp
  have Wj1: "whvr TYPE('l) D hs (j + 1) \<le> SPECT (emb (\<lambda>r. r = hvr D hs (Suc j)) (lift_acost blk_wr))"
    using whvr_spec[of hs "Suc j" D] A by simp
  show ?thesis
    unfolding wrads_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF Wi])
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF Wi1])
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF wsubz_spec])
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF Wj])
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF Wj1])
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF wsubz_spec])
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, (auto; fail), (unfold blk_rd_def blk_wr_def blk_dz_def blk_sz_def lift_acost_propagate lift_acost_cost)?,
        sc_solve, (simp add: sym_cost_simps lift_acost_zero)?) | (use A in simp; fail))+
    done
qed

lemma wsel_spec: "wsel hw r c \<le> SPECT (emb (\<lambda>x. x = (if hw \<le> r then c else 0)) (lift_acost blk_sl))"
  unfolding wsel_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_sl_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (simp; fail))+
  done

lemma wnode_spec:
  assumes A: "512 < max_snat LENGTH('l::len2)" "128 * hs < max_snat LENGTH('l)" "512 * h < max_snat LENGTH('l)"
    "D div hs + 1 < max_snat LENGTH('l)"
  shows "wnode TYPE('l) D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3' \<le> SPECT (emb (\<lambda>r. r =
      ([Some (k1, d), Some (k2, d div 2), Some (k3, d)], Suc (D div hs), 128 * hs,
       [Some (1, o1), Some (0, o2), Some (2, o3), Some (0, o4), Some (3, k3')], hw, 512 * h)) (lift_acost blk_nd))"
proof -
  have r: "replicate 3 None = [None, None, None]" "replicate 5 None = [None, None, None, None, None]"
    by (simp_all add: numeral_3_eq_3 eval_nat_numeral)
  show ?thesis
  unfolding wnode_def SPECc2_def mop_oarray_new_def mop_olist_new_def mop_oarray_upd_def mop_eo_set_def r
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (simp; fail), (unfold blk_nd_def blk_dz_def costmult_add_distrib costmult_cost
        lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
    | (use A in simp; fail))+
  done
qed

lemma wfilt2_simr:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
    and f: "np + np + 1 < max_snat LENGTH('l)" and Q: "Q = hfilt wx a b wy c e pa qa Ps"
    and K: "blk_fb + for_it_cost \<le> 4 *m K" "cost'_narray_new 0 + for_exit_cost \<le> 1 *m K"
  shows "simr (\<lambda>y k. y = (k, k)) K (step (8 * length Ps + 2) Q) (wfilt2 TYPE('l) Ps np pa qa wx a b wy c e)"
proof -
  have eq: "simr (\<lambda>y k. y = (k, k)) K (step (8 * length Ps + 2) Q) (wfilt2 TYPE('l) Ps np pa qa wx a b wy c e)
      \<longleftrightarrow> simr (\<lambda>y k. y = (k, k)) K (do { x \<leftarrow> step (4 * length Ps + 1) Q; y \<leftarrow> step (4 * length Ps + 1) Q; tret x })
        (wfilt2 TYPE('l) Ps np pa qa wx a b wy c e)"
    by (rule simr_cong) simp_all
  note W = wfilt_simr[OF np V f Q K]
  show ?thesis unfolding eq unfolding wfilt2_def
    apply (rule simr_bind[OF W])
    apply (simp only: tick_simps)
    apply hypsubst
    apply (rule simr_bind[OF W])
    apply (simp only: tick_simps)
    apply hypsubst
    by (rule simr_ret) simp
qed

subsection \<open>The sets of the node\<close>

definition tagab :: "nat \<Rightarrow> nat option" where "tagab k = (if k = 0 then None else Some (k - 1))"

definition wnab :: "nat list \<Rightarrow> wnode \<Rightarrow> rnode" where
  "wnab Ps x = (case x of (ks, t, bi, os, w, bo) \<Rightarrow>
     RNode Ps (map the ks) t bi (map (\<lambda>z. (tagab (fst (the z)), snd (the z))) os) w bo)"

definition hab :: "nat list \<Rightarrow> wnode \<times> nat list \<times> nat list \<Rightarrow> rnode \<times> nat list \<times> nat list" where
  "hab Ps x = (case x of (nd, pa, qa) \<Rightarrow> (wnab Ps nd, pa, qa))"

text \<open>\<open>rhsets\<close> with the band constants passed in, the pick grouped, the radii in one step,
  and the filters written as \<open>hfilt\<close>; the core \<open>k3\<close> is filtered twice, once for each place
  the node keeps it.\<close>

definition ghsets :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> helem list
    \<Rightarrow> helem list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (rnode \<times> nat list \<times> nat list) tick" where
  "ghsets mass Ps D d g h hs bandw T ps qs pa qa = do {
     i \<leftarrow> gpick mass ps D g h hs T;
     j \<leftarrow> gpick mass qs D g h hs T;
     pa1 \<leftarrow> rposw ps pa;
     qa1 \<leftarrow> rposw qs qa;
     (hw, ri, ri1, rih, ril, rj, rj1, rjh, rjl) \<leftarrow> step 9 (bandw, hvr D hs i, hvr D hs (Suc i),
        hvr D hs i + bandw, hvr D hs i - bandw, hvr D hs j, hvr D hs (Suc j),
        hvr D hs j + bandw, hvr D hs j - bandw);
     coc \<leftarrow> adv mass ps ri (0, 0);
     cop \<leftarrow> adv mass ps ri1 (0, 0);
     cph \<leftarrow> adv mass ps rih (0, 0);
     cpl \<leftarrow> adv mass ps ril (0, 0);
     cic \<leftarrow> adv mass qs rj (0, 0);
     cip \<leftarrow> adv mass qs rj1 (0, 0);
     cqh \<leftarrow> adv mass qs rjh (0, 0);
     cql \<leftarrow> adv mass qs rjl (0, 0);
     nl \<leftarrow> step 4 (if hw \<le> ri then fst cpl else 0);
     ml \<leftarrow> step 4 (if hw \<le> rj then fst cql else 0);
     k1 \<leftarrow> step (8 * length Ps + 1) (hfilt True (fst cop) 0 False 0 (fst cic) pa1 qa1 Ps);
     k2 \<leftarrow> step (8 * length Ps + 1) (hfilt True (fst cop) 0 True (fst cip) 0 pa1 qa1 Ps);
     k3 \<leftarrow> step (8 * length Ps + 2) (hfilt False 0 (fst coc) False 0 0 pa1 qa1 Ps);
     o1 \<leftarrow> step (8 * length Ps + 1) (hfilt True (fst coc) 0 False 0 (fst cic) pa1 qa1 Ps);
     o2 \<leftarrow> step (12 * length Ps + 1) (hfilt True (fst coc) 0 True (fst cqh) ml pa1 qa1 Ps);
     o3 \<leftarrow> step (8 * length Ps + 1) (hfilt True (fst coc) 0 True (fst cic) 0 pa1 qa1 Ps);
     o4 \<leftarrow> step (8 * length Ps + 1) (hfilt True (fst cph) nl False 0 0 pa1 qa1 Ps);
     pa2 \<leftarrow> rposc ps pa1;
     qa2 \<leftarrow> rposc qs qa1;
     nd \<leftarrow> step 1 (RNode Ps [(k1, d), (k2, d div 2), (k3, d)] (Suc (D div hs)) (128 * hs)
        [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512 * h));
     tret (nd, pa2, qa2) }"

lemma tval_rposw: "tval (rposw ps pa) = posw ps (length ps) pa" by simp
lemma tval_rposc: "tval (rposc ps pa) = posc ps (length ps) pa" by simp
lemma posw_len [simp]: "length (posw ps n pa) = length pa" unfolding posw_def using fold_pos_len[of ps Suc] by simp
lemma posc_len [simp]: "length (posc ps n pa) = length pa" unfolding posc_def using fold_pos_len[of ps "\<lambda>_. 0::nat"] by simp

lemma hvr_le: "i \<le> hs \<Longrightarrow> 0 < hs \<Longrightarrow> hvr D hs i \<le> 2 * D"
proof -
  assume i: "i \<le> hs" and h: "0 < hs"
  have "D * (hs + i) div hs \<le> D * (2 * hs) div hs" using i by (intro div_le_mono mult_le_mono2) simp
  also have "\<dots> = 2 * D" using h by simp
  finally show ?thesis by (simp add: hvr_def)
qed

definition wnode_full :: "wnode \<Rightarrow> bool" where
  "wnode_full nd \<longleftrightarrow> (case nd of (ks,t,bi,os,w,bo) \<Rightarrow> None \<notin> set ks \<and> None \<notin> set os)"

lemma wnode_full_simr:
  assumes A: "512 < max_snat LENGTH('l::len2)" "128 * hs < max_snat LENGTH('l)" "512 * h < max_snat LENGTH('l)"
    "D div hs + 1 < max_snat LENGTH('l)" and K: "blk_nd \<le> K"
  shows "simr (\<lambda>nd rn. rn = wnab Ps nd \<and> wnode_full nd) K (step 1 (RNode Ps [(k1, d), (k2, d div 2), (k3, d)] (Suc (D div hs)) (128 * hs)
        [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512 * h)))
      (wnode TYPE('l) D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3)"
proof (rule simr_step)
  show "wnode TYPE('l) D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3 \<le> SPECT (emb (\<lambda>r. RNode Ps [(k1, d), (k2, d div 2), (k3, d)]
      (Suc (D div hs)) (128 * hs) [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512 * h) = wnab Ps r \<and> wnode_full r)
      (lift_acost blk_nd))"
    by (rule emb_pred_mono[OF wnode_spec[OF A]]) (simp add: wnab_def tagab_def wnode_full_def)
  show "blk_nd \<le> 1 *m K" using K by simp
qed

lemma whsets_full_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" "qs = map hrec qts"
    and V: "\<forall>x\<in>set pts. snd x < length mass" "\<forall>x\<in>set qts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "length qs \<le> B" "vol_pts mass qs \<le> B" "B < max_snat LENGTH('l::len2)"
    and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
      "4 * g < max_snat LENGTH('l)" "128 * hs < max_snat LENGTH('l)" "512 * h < max_snat LENGTH('l)"
    and bandw: "bandw \<le> D"
    and hs: "hs = 4 * g * h" and g1: "1 \<le> g" and h1: "1 \<le> h"
    and pa: "\<forall>x\<in>set pts. snd x < length pa" and qa: "\<forall>x\<in>set qts. snd x < length qa"
    and np: "np = length Ps" "np + np + 1 < max_snat LENGTH('l)" and VP: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
    and K: "Ka \<le> K" "2 *m Kpass \<le> K" "blk_pw + for_it_cost \<le> K" "blk_pc + for_it_cost \<le> K" "for_exit_cost \<le> K"
      "blk_rd \<le> K" "blk_sl \<le> K" "blk_fb + for_it_cost \<le> K" "cost'_narray_new 0 + for_exit_cost \<le> K" "blk_nd \<le> K"
    and run: "peel_widths g h"
  shows "simr (\<lambda>r v. v = hab Ps r \<and> wnode_full (fst r)) (K + cost ''if'' 1) (ghsets mass Ps D d g h hs bandw T ps qs pa qa)
    (whsets TYPE('l) mass D d g h hs bandw Ps np T pts qts pa qa)"
proof -
  let ?K = "K + cost ''if'' 1"
  have up: "simr R K p q \<Longrightarrow> simr R ?K p q" for R and p :: "'x tick" and q by (erule simr_mono) (rule K_le_if)
  have hs4: "4 \<le> hs" "4 * g \<le> hs" "4 * h \<le> hs" "0 < hs" using g1 h1 hs by simp_all
  have F4: "4 < max_snat LENGTH('l)" using F(3) by linarith
  have DD: "D + D + D \<le> D * (hs + hs)"
  proof -
    have "D * 3 \<le> D * (hs + hs)" by (rule mult_le_mono2) (use hs4(1) in linarith)
    moreover have "D + D + D = D * 3" by simp
    ultimately show ?thesis by linarith
  qed
  have lp: "length pts < max_snat LENGTH('l)" "length qts < max_snat LENGTH('l)" using B P by simp_all
  interpret Run: peel_widths g h by (rule run)
  note PK = Run.wpick_simr[OF P(1) V(1) B(1,2,5) F(1-3) hs K(2)]
  note QK = Run.wpick_simr[OF P(2) V(2) B(3,4,5) F(1-3) hs K(2)]
  have K4: "blk_pw + for_it_cost \<le> 4 *m K" "blk_pc + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
    using le_nK[OF K(3), of 4] le_nK[OF K(4), of 4] K(5) by simp_all
  have RD: "simr (=) K (step 9 (bandw, hvr D hs i, hvr D hs (Suc i), hvr D hs i + bandw, hvr D hs i - bandw,
      hvr D hs j, hvr D hs (Suc j), hvr D hs j + bandw, hvr D hs j - bandw)) (wrads TYPE('l) D bandw hs i j)"
    if i: "i < hs" and j: "j < hs" for i j
  proof (rule simr_step[where R = "(=)", OF wrads_spec])
    have di: "D * (hs + Suc i) \<le> D * (hs + hs)" "D * (hs + Suc j) \<le> D * (hs + hs)" using i j by (intro mult_le_mono2; simp)+
    have hv: "hvr D hs i \<le> 2 * D" "hvr D hs j \<le> 2 * D" using i j hs4(4) by (intro hvr_le; simp)+
    show "Suc i < max_snat LENGTH('l)" "Suc j < max_snat LENGTH('l)"
      "hs + Suc i < max_snat LENGTH('l)" "hs + Suc j < max_snat LENGTH('l)" using i j hs4 F(2) by linarith+
    show "D * (hs + Suc i) < max_snat LENGTH('l)" "D * (hs + Suc j) < max_snat LENGTH('l)" using di F(1) by linarith+
    show "hvr D hs i + bandw < max_snat LENGTH('l)" "hvr D hs j + bandw < max_snat LENGTH('l)"
      using hv bandw DD F(1) by linarith+
    show "blk_rd \<le> 9 *m K" by (rule le_nK[OF K(6)]) simp
  qed
  have SAp: "simr (=) K (adv mass ps r (0, 0)) (wadv TYPE('l) mass pts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(1) V(1) B(1,2,5)] K(1)])
  have SAq: "simr (=) K (adv mass qs r (0, 0)) (wadv TYPE('l) mass qts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(2) V(2) B(3,4,5)] K(1)])
  have SL: "simr (=) K (step 4 (if hw \<le> r then c else 0)) (wsel hw r c)" for hw r c
    by (rule simr_step[where R = "(=)", OF wsel_spec]) (rule le_nK[OF K(7)], simp)
  let ?pa = "posw ps (length ps) pa" and ?qa = "posw qs (length qs) qa"
  have VP1: "\<forall>v\<in>set Ps. v < length ?pa \<and> v < length ?qa" using VP by simp
  have npm: "np < max_snat LENGTH('l)" using np(2) by linarith
  have KF: "cost'_narray_new 0 + for_exit_cost \<le> 1 *m K" using K(9) by simp
  have FL: "simr (=) K (step (n * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    if n: "1 \<le> n" for n wx a b wy c e
    by (rule wfilt_simr[OF np(1) npm VP1 np(2) refl le_nK[OF K(8) n] KF])
  have FL8: "simr (=) K (step (8 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL12: "simr (=) K (step (12 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL2: "simr (\<lambda>y k. y = (k, k)) K (step (8 * length Ps + 2) (hfilt wx a b wy c e ?pa ?qa Ps))
      (wfilt2 TYPE('l) Ps np ?pa ?qa wx a b wy c e)" for wx a b wy c e
    by (rule wfilt2_simr[OF np(1) npm VP1 np(2) refl _ KF]) (rule le_nK[OF K(8)], simp)
  have WPp: "simr (=) K (rposw ps pa) (wposw TYPE('l) pts pa)" by (rule wposw_simr[OF P(1) pa lp(1) K4(1,3)])
  have WPq: "simr (=) K (rposw qs qa) (wposw TYPE('l) qts qa)" by (rule wposw_simr[OF P(2) qa lp(2) K4(1,3)])
  have pa1: "\<forall>x\<in>set pts. snd x < length ?pa" "\<forall>x\<in>set qts. snd x < length ?qa" using pa qa by simp_all
  have WCp: "simr (=) K (rposc ps ?pa) (wposc TYPE('l) pts ?pa)" by (rule wposc_simr[OF P(1) pa1(1) lp(1) K4(2,3)])
  have WCq: "simr (=) K (rposc qs ?qa) (wposc TYPE('l) qts ?qa)" by (rule wposc_simr[OF P(2) pa1(2) lp(2) K4(2,3)])
  have Dh: "D div hs + 1 < max_snat LENGTH('l)"
  proof -
    have "D div hs \<le> D" by simp
    then show ?thesis using DD F(1) F4 by linarith
  qed
  note ND = wnode_full_simr[OF F(3,5,6) Dh K(10)]
  note GL = Run.gpick_lt[OF hs]
  show ?thesis
    unfolding ghsets_def whsets_def
    apply (rule simr_bind[OF up[OF PK[of T]]])
    apply hypsubst
    apply (rule simr_bind[OF up[OF QK[of T]]])
    apply hypsubst
    apply (rule simr_bind[OF up[OF WPp]])
    apply hypsubst
    apply (rule simr_bind[OF up[OF WPq]])
    apply hypsubst
    apply (simp only: tval_rposw)
    apply (rule simr_bind[OF up[OF RD[OF GL GL]]])
    apply (simp only: tick_simps)
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SL]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF SL]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL2]], simp only: tick_simps, hypsubst, simp only: prod.case)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL12]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF WCp]], hypsubst)
    apply (rule simr_bind[OF up[OF WCq]], hypsubst)
    apply (simp only: tval_rposc)
    apply (rule simr_bind[OF up[OF ND]])
    apply (simp only: tick_simps)
    apply (rule simr_ret)
    by (simp add: hab_def)
qed

subsection \<open>The heavy node\<close>

definition Khs :: "(char list, nat) acost" where
  "Khs = Ka + (2 *m Kpass + ((blk_pw + for_it_cost) + ((blk_pc + for_it_cost)
    + (for_exit_cost + (blk_rd + (blk_sl + ((blk_fb + for_it_cost)
    + ((cost'_narray_new 0 + for_exit_cost) + blk_nd))))))))"

lemma Khs_parts: "Ka \<le> Khs" "2 *m Kpass \<le> Khs" "blk_pw + for_it_cost \<le> Khs" "blk_pc + for_it_cost \<le> Khs"
  "for_exit_cost \<le> Khs" "blk_rd \<le> Khs" "blk_sl \<le> Khs" "blk_fb + for_it_cost \<le> Khs"
  "cost'_narray_new 0 + for_exit_cost \<le> Khs" "blk_nd \<le> Khs"
  unfolding Khs_def by kh_le+

lemma wfR2_Khs: "wfR2 Khs"
  unfolding Khs_def Ka_def blk_ac_def blk_ab_def blk_wr_def blk_dz_def blk_sz_def
    blk_pw_def blk_pc_def blk_rd_def blk_sl_def blk_fb_def blk_hp_def blk_nd_def dpush_acost_def Kdyn_def
    for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult wfR2_Kpass)

end
