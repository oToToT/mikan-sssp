section \<open>Constructing a heavy node at a given grid width\<close>
theory Heavy_W
  imports "Mikan_Word_Ops.Trial_W"
begin

lemma ret_spec: "RETURNT a \<le> SPECT (emb (\<lambda>r. r = a) (lift_acost 0))"
  unfolding RETURNT_alt by (auto simp: le_fun_def emb'_def lift_acost_zero)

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

subsection \<open>Scanning for a small step of mass\<close>

text \<open>The radius \<open>hvr D hs i\<close>, and the scan \<open>gpass\<close> with the radii \<open>hvr D hs (m * i)\<close>. The
  scan state is \<open>(i, p, s, f)\<close>: the answer is \<open>Some i\<close> once the flag \<open>f\<close> is set.\<close>

definition whvr :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "whvr TY D hs i = doN {
     ASSERT (hs + i < max_snat LENGTH('l) \<and> D * (hs + i) < max_snat LENGTH('l));
     a \<leftarrow> SPECc2 ''add'' (+) hs i;
     x \<leftarrow> SPECc2 ''mul'' (*) D a;
     wdivz x hs }"

type_synonym wgs = "nat \<times> nat \<times> nat \<times> bool"

definition wgcond :: "nat \<Rightarrow> wgs \<Rightarrow> (bool, ecost) nrest" where
  "wgcond e x = (case x of (i, p, s, f) \<Rightarrow> doN {
     nf \<leftarrow> SPECc1 ''add'' Not f;
     c \<leftarrow> SPECc2 ''icmp_slt'' (<) i e;
     SPECc2 ''and'' (\<and>) nf c })"

definition wgrad :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat, ecost) nrest" where
  "wgrad TY D hs m i = doN {
     ASSERT (i + 1 < max_snat LENGTH('l) \<and> m * (i + 1) < max_snat LENGTH('l));
     i1 \<leftarrow> SPECc2 ''add'' (+) i 1;
     mi \<leftarrow> SPECc2 ''mul'' (*) m i1;
     rr \<leftarrow> whvr TY D hs mi;
     RETURN (i1, rr) }"

definition wghit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wgs, ecost) nrest" where
  "wghit th i i1 s p' s' = doN {
     d \<leftarrow> wsubz s' s;
     hit \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) d th;
     MIf hit (RETURN (i, p', s', True)) (RETURN (i1, p', s', False)) }"

definition wgbody :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wgs
    \<Rightarrow> (wgs, ecost) nrest" where
  "wgbody TY mass pts D hs m th x = (case x of (i, p, s, f) \<Rightarrow> doN {
     (i1, rr) \<leftarrow> wgrad TY D hs m i;
     (p', s') \<leftarrow> wadv TY mass pts rr (p, s);
     wghit th i i1 s p' s' })"

definition wgpass :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wgs \<Rightarrow> (wgs, ecost) nrest" where
  "wgpass TY mass pts D hs m th e x = monadic_WHILEIT (\<lambda>_. True) (wgcond e) (wgbody TY mass pts D hs m th) x"

sepref_register "whvr TYPE('l::len2)" wgcond "wgrad TYPE('l::len2)" wghit "wgbody TYPE('l::len2)" "wgpass TYPE('l::len2)"

abbreviation wgs_assn :: "'l::len2 itself \<Rightarrow> wgs \<Rightarrow> _ \<Rightarrow> assn" where
  "wgs_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a bool1_assn"

sepref_def whvr_impl is "uncurry2 (PR_CONST (whvr TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def whvr_def
  by sepref

sepref_def wgcond_impl is "uncurry wgcond"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wgs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wgcond_def
  by sepref

sepref_def wgrad_impl is "uncurry3 (PR_CONST (wgrad TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wgrad_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wghit_impl is "uncurry5 wghit"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wgs_assn TYPE('l)"
  unfolding wghit_def
  by sepref

sepref_def wgbody_impl is "uncurry6 (PR_CONST (wgbody TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wgs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wgs_assn TYPE('l)"
  unfolding PR_CONST_def wgbody_def
  by sepref

sepref_def wgpass_impl is "uncurry7 (PR_CONST (wgpass TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wgs_assn TYPE('l)"
  unfolding PR_CONST_def wgpass_def
  by sepref

subsection \<open>The pick\<close>

text \<open>The block scan over radii \<open>hvr D hs (4 g i)\<close>, then the shell scan inside the block found.\<close>

definition wpk0 :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat, ecost) nrest" where
  "wpk0 TY D g h hs T = doN {
     r0 \<leftarrow> whvr TY D hs 0;
     th \<leftarrow> wdivz T h;
     ASSERT (4 < max_snat LENGTH('l) \<and> 4 * g < max_snat LENGTH('l));
     m \<leftarrow> SPECc2 ''mul'' (*) 4 g;
     RETURN (r0, th, m) }"

definition wpk1 :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat, ecost) nrest" where
  "wpk1 TY D g hs m th k0 = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> m * k0 < max_snat LENGTH('l) \<and> m * k0 + g < max_snat LENGTH('l) \<and> 2 * g < max_snat LENGTH('l)
       \<and> 3 * g < max_snat LENGTH('l) \<and> m * k0 + 3 * g < max_snat LENGTH('l));
     mk \<leftarrow> SPECc2 ''mul'' (*) m k0;
     a \<leftarrow> SPECc2 ''add'' (+) mk g;
     ra \<leftarrow> whvr TY D hs a;
     g2 \<leftarrow> SPECc2 ''mul'' (*) 2 g;
     th2 \<leftarrow> wdivz th g2;
     g3 \<leftarrow> SPECc2 ''mul'' (*) 3 g;
     e \<leftarrow> SPECc2 ''add'' (+) mk g3;
     RETURN (a, ra, th2, e) }"

definition wpick :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat, ecost) nrest" where
  "wpick TY mass pts D g h hs T = doN {
     (r0, th, m) \<leftarrow> wpk0 TY D g h hs T;
     (p0, s0) \<leftarrow> wadv TY mass pts r0 (0, 0);
     (k0, p1, s1, f1) \<leftarrow> wgpass TY mass pts D hs m th h (0, p0, s0, False);
     MIf f1 (doN {
       (a, ra, th2, e) \<leftarrow> wpk1 TY D g hs m th k0;
       (pa, sa) \<leftarrow> wadv TY mass pts ra (0, 0);
       (j, p2, s2, f2) \<leftarrow> wgpass TY mass pts D hs 1 th2 e (a, pa, sa, False);
       MIf f2 (RETURN j) (RETURN 0) }) (RETURN 0) }"

sepref_register "wpk0 TYPE('l::len2)" "wpk1 TYPE('l::len2)" "wpick TYPE('l::len2)"

sepref_def wpk0_impl is "uncurry4 (PR_CONST (wpk0 TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpk0_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpk1_impl is "uncurry5 (PR_CONST (wpk1 TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpk1_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpick_impl is "uncurry6 (PR_CONST (wpick TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpick_def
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
  "wrads TY D h hs i j = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 4 * h < max_snat LENGTH('l) \<and> i + 1 < max_snat LENGTH('l) \<and> j + 1 < max_snat LENGTH('l));
     h4 \<leftarrow> SPECc2 ''mul'' (*) 4 h;
     hw \<leftarrow> wdivz D h4;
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

definition whsets :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (wnode \<times> nat list \<times> nat list, ecost) nrest" where
  "whsets TY mass D d g h hs Ps np T pts qts pa qa = doN {
     i \<leftarrow> wpick TY mass pts D g h hs T;
     j \<leftarrow> wpick TY mass qts D g h hs T;
     pa \<leftarrow> wposw TY pts pa;
     qa \<leftarrow> wposw TY qts qa;
     (hw, ri, ri1, rih, ril, rj, rj1, rjh, rjl) \<leftarrow> wrads TY D h hs i j;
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

sepref_def whsets_impl is "uncurry12 (PR_CONST (whsets TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a array_assn (snat_assn' TYPE('l)) \<times>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def whsets_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>A branch after a call\<close>

text \<open>A machine test whose branches simulate counted programs of at least one step each: the
  test is paid by that step at the next vector.\<close>

lemma simr_mif:
  assumes t: "f \<Longrightarrow> simr R K p1 q1" and e: "\<not> f \<Longrightarrow> simr R K p2 q2" and p: "1 \<le> ttime p1" "1 \<le> ttime p2"
  shows "simr R (K + cost ''if'' 1) (if f then p1 else p2) (MIf f q1 q2)"
proof -
  let ?p = "if f then p1 else p2"
  have S: "simr R K ?p (if f then q1 else q2)" using t e by (cases f) simp_all
  have P: "1 \<le> ttime ?p" using p by simp
  have Q: "(if f then q1 else q2) \<le> SPECT (emb (\<lambda>r. R r (tval ?p)) (lift_acost (ttime ?p *m K)))"
    using S by (simp add: simr_def)
  have M: "MIf f q1 q2 \<le> SPECT (emb (\<lambda>r. R r (tval ?p)) (lift_acost (cost ''if'' 1 + ttime ?p *m K)))"
    unfolding MIf_def lift_acost_propagate lift_acost_cost consume_emb[symmetric] one_enat_def
    by (rule consume_mono_ecost[OF order_refl Q])
  have C: "cost ''if'' 1 + ttime ?p *m K \<le> ttime ?p *m (K + cost ''if'' 1)"
    using pay_branch[OF P, of K] by (simp add: add.commute)
  show ?thesis unfolding simr_def by (rule spec_weaken[OF M C])
qed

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

subsection \<open>The scan for a small step of mass\<close>

definition gab :: "wgs \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option" where
  "gab x = (case x of (i, p, s, f) \<Rightarrow> (i, p, s, if f then Some i else None))"

text \<open>One step of \<open>gpass\<close> keeps \<open>GI\<close> and lowers the measure; the proof is the one inside
  \<open>gpass_spec\<close>.\<close>

lemma gbody_val:
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and I: "GI mass ps \<rho> \<theta> a e (i, p, s, None)"
  shows "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)))"
    "tval (gbody mass ps \<rho> \<theta> (i, p, s, None)) = (if prefix_weight mass ps (\<rho> (Suc i)) - s \<le> \<theta>
       then (i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), Some i)
       else (Suc i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), None))"
    "ttime (gbody mass ps \<rho> \<theta> (i, p, s, None)) = 13 + ttime (adv mass ps (\<rho> (Suc i)) (p, s))"
    "p \<le> length ps" "s = vol_pts mass (take p ps)" "p = cnt ps (\<rho> i)" "s = prefix_weight mass ps (\<rho> i)"
proof -
  have pk: "p = cnt ps (\<rho> i)" "s = prefix_weight mass ps (\<rho> i)" using I by (simp_all add: GI_def)
  have pc: "p \<le> cnt ps (\<rho> (Suc i))" using pk(1) cnt_mono[OF mono[of i]] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) prefix_weight_cnt by simp
  have cu: "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)))"
    using adv_spec(1)[OF pc sc] by simp
  show "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)))" by (rule cu)
  show "tval (gbody mass ps \<rho> \<theta> (i, p, s, None)) = (if prefix_weight mass ps (\<rho> (Suc i)) - s \<le> \<theta>
       then (i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), Some i)
       else (Suc i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), None))"
    by (simp add: gbody_def cu)
  show "ttime (gbody mass ps \<rho> \<theta> (i, p, s, None)) = 13 + ttime (adv mass ps (\<rho> (Suc i)) (p, s))"
    by (simp add: gbody_def cu)
  show "p \<le> length ps" using pk(1) cnt_le by simp
  show "s = vol_pts mass (take p ps)" by (rule sc)
  show "p = cnt ps (\<rho> i)" "s = prefix_weight mass ps (\<rho> i)" by (rule pk(1), rule pk(2))
qed

lemma gbody_step:
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and I: "GI mass ps \<rho> \<theta> a e x" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) x"
  shows "GI mass ps \<rho> \<theta> a e (tval (gbody mass ps \<rho> \<theta> x)) \<and>
    (\<lambda>(i, p, s, res). (e - i) + (if res = None then 1 else 0 :: nat)) (tval (gbody mass ps \<rho> \<theta> x))
      < (\<lambda>(i, p, s, res). (e - i) + (if res = None then 1 else 0)) x"
proof -
  obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
  have rn: "res = None" "i < e" using live by (simp_all add: x)
  let ?wt = "\<lambda>i. prefix_weight mass ps (\<rho> i)" and ?ct = "\<lambda>i. cnt ps (\<rho> i)"
  let ?t = "\<lambda>i. ?wt (Suc i) - ?wt i \<le> \<theta>"
  have I': "GI mass ps \<rho> \<theta> a e (i, p, s, None)" using I by (simp add: x rn)
  note G = gbody_val[OF mono I']
  have pk: "a \<le> i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j" using I' by (simp_all add: GI_def)
  have ql: "?ct (Suc i) \<le> length ps" by (rule cnt_le)
  show ?thesis
  proof (cases "?t i")
    case True
    have v: "tval (gbody mass ps \<rho> \<theta> x) = (i, ?ct (Suc i), ?wt (Suc i), Some i)" using G(2) G(7) True by (simp add: x rn)
    show ?thesis unfolding v using pk rn(2) True ql by (simp add: GI_def x rn)
  next
    case False
    have v: "tval (gbody mass ps \<rho> \<theta> x) = (Suc i, ?ct (Suc i), ?wt (Suc i), None)" using G(2) G(7) False by (simp add: x rn)
    show ?thesis unfolding v using pk rn(2) False ql by (simp add: GI_def x rn(1) less_Suc_eq Suc_le_eq Suc_diff_Suc rn(2))
  qed
qed

lemma gpass_run:
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and I0: "GI mass ps \<rho> \<theta> a e x0"
  shows "while_option (\<lambda>(i, p, s, res). res = None \<and> i < e) (\<lambda>s. tval (gbody mass ps \<rho> \<theta> s)) x0 \<noteq> None"
proof -
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  let ?I = "GI mass ps \<rho> \<theta> a e"
  have "\<exists>s'. while_option ?b (\<lambda>s. tval (gbody mass ps \<rho> \<theta> s)) x0 = Some s'"
  proof (rule wf_while_option_Some[where P = ?I])
    show "wf {(t, s). (?I s \<and> ?b s) \<and> t = tval (gbody mass ps \<rho> \<theta> s)}"
      by (rule wf_subset[OF wf_measure[of "\<lambda>(i, p, s, res). (e - i) + (if res = None then 1 else 0)"]])
        (auto dest: gbody_step[where \<rho> = \<rho>, OF mono])
    show "?I (tval (gbody mass ps \<rho> \<theta> s))" if "?I s" "?b s" for s using gbody_step[where \<rho> = \<rho>, OF mono that] by blast
  qed (rule I0)
  then show ?thesis by auto
qed

definition blk_wr :: "(char list, nat) acost" where "blk_wr = cost ''add'' 1 + cost ''mul'' 1 + blk_dz"
definition blk_gr :: "(char list, nat) acost" where "blk_gr = cost ''add'' 1 + cost ''mul'' 1 + blk_wr"
definition blk_gh :: "(char list, nat) acost" where "blk_gh = blk_sz + cost ''icmp_sle'' 1 + cost ''if'' 1"
definition blk_gc :: "(char list, nat) acost" where "blk_gc = cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1"

lemma whvr_spec:
  assumes "hs + i < max_snat LENGTH('l::len2)" "D * (hs + i) < max_snat LENGTH('l)"
  shows "whvr TYPE('l) D hs i \<le> SPECT (emb (\<lambda>r. r = hvr D hs i) (lift_acost blk_wr))"
  unfolding whvr_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  subgoal
    apply (rule emb_leI)
    subgoal by (simp add: hvr_def)
    unfolding blk_wr_def blk_dz_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  using assms by simp_all

lemma wgrad_spec:
  assumes "Suc i < max_snat LENGTH('l::len2)" "m * Suc i < max_snat LENGTH('l)" "hs + m * Suc i < max_snat LENGTH('l)"
    "D * (hs + m * Suc i) < max_snat LENGTH('l)"
  shows "wgrad TYPE('l) D hs m i \<le> SPECT (emb (\<lambda>r. r = (Suc i, hvr D hs (m * Suc i))) (lift_acost blk_gr))"
proof -
  have W: "whvr TYPE('l) D hs (m * (i + 1)) \<le> SPECT (emb (\<lambda>r. r = hvr D hs (m * Suc i)) (lift_acost blk_wr))"
    using whvr_spec[of hs "m * Suc i" D] assms by simp
  show ?thesis
    unfolding wgrad_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF W])
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule emb_leI)
      subgoal by simp
      unfolding blk_gr_def blk_wr_def blk_dz_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    using assms by simp_all
qed

lemma wghit_spec:
  "wghit th i i1 s p' s' \<le> SPECT (emb (\<lambda>r. r = (if s' - s \<le> th then (i, p', s', True) else (i1, p', s', False))) (lift_acost blk_gh))"
  unfolding wghit_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wsubz_spec])
  apply hypsubst
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_gh_def blk_sz_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (simp; fail))+
  done

lemma wgcond_spec:
  "wgcond e (i, p, s, f) \<le> SPECT [(\<not> f \<and> i < e) \<mapsto> lift_acost blk_gc]"
  unfolding wgcond_def SPECc1_def SPECc2_def prod.case blk_gc_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma emb_pred_mono: "m \<le> SPECT (emb P c) \<Longrightarrow> (\<And>r. P r \<Longrightarrow> Q r) \<Longrightarrow> m \<le> SPECT (emb Q c)"
  by (erule order_trans) (auto simp: le_fun_def emb'_def)

lemma hvr_mono: "hvr D hs (m * i) \<le> hvr D hs (m * Suc i)"
  unfolding hvr_def by (intro div_le_mono mult_le_mono2) simp

text \<open>The word-size premises of a scan over the radii \<open>hvr D hs (m i)\<close>, \<open>i \<le> e\<close>: they hold
  when \<open>m e \<le> hs\<close> and \<open>D (hs + hs)\<close> fits.\<close>

lemma wgbody_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and m: "1 \<le> m" "m * e \<le> hs" and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K"
    and I: "GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t)" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) (gab t)"
  shows "simr (\<lambda>t' s'. s' = gab t' \<and> GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t')) K
     (gbody mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> (gab t)) (wgbody TYPE('l) mass pts D hs m \<theta> t)"
proof -
  let ?\<rho> = "\<lambda>i. hvr D hs (m * i)"
  have mono: "\<And>i. ?\<rho> i \<le> ?\<rho> (Suc i)" by (rule hvr_mono)
  obtain i p s f where t: "t = (i, p, s, f)" by (metis prod_cases4)
  have h0: "\<not> f" "i < e" using live by (simp_all add: t gab_def split: if_splits)
  have gt: "gab t = (i, p, s, None)" using h0 by (simp add: t gab_def)
  have I': "GI mass ps ?\<rho> \<theta> a e (i, p, s, None)" using I gt by simp
  note G = gbody_val[where \<rho> = ?\<rho>, OF mono I']
  let ?r = "hvr D hs (m * Suc i)"
  let ?c = "cnt ps ?r" and ?w = "prefix_weight mass ps ?r"
  have mi: "m * Suc i \<le> hs" using h0(2) m(2) mult_le_mono2[of "Suc i" e m] by simp
  have im: "Suc i \<le> m * Suc i" using mult_le_mono1[OF m(1), of "Suc i"] by simp
  have f1: "Suc i < max_snat LENGTH('l)" "m * Suc i < max_snat LENGTH('l)" "hs + m * Suc i < max_snat LENGTH('l)"
    using mi im F(2) by linarith+
  have "D * (hs + m * Suc i) \<le> D * (hs + hs)" using mi by (intro mult_le_mono2) simp
  then have f2: "D * (hs + m * Suc i) < max_snat LENGTH('l)" using F(1) by linarith
  note GR = wgrad_spec[OF f1 f2]
  let ?Ta = "ttime (adv mass ps ?r (p, s))"
  have AS: "wadv TYPE('l) mass pts ?r (p, s) \<le> SPECT (emb (\<lambda>y. y = (?c, ?w)) (lift_acost (?Ta *m Ka)))"
    using wadv_simr[OF P V G(4) G(5) B, where r = ?r] G(1) by (simp add: simr_def)
  note GH = wghit_spec[of \<theta> i "Suc i" s ?c ?w]
  let ?v = "if ?w - s \<le> \<theta> then (i, ?c, ?w, True) else (Suc i, ?c, ?w, False)"
  have W: "wgbody TYPE('l) mass pts D hs m \<theta> t \<le> SPECT (emb (\<lambda>r. r = ?v) (lift_acost (blk_gr + (?Ta *m Ka + blk_gh))))"
    unfolding t wgbody_def prod.case
    apply (rule spec_bind[OF GR])
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule spec_bind[OF AS])
    apply hypsubst
    apply (simp only: prod.case)
    by (rule GH)
  have post: "tval (gbody mass ps ?\<rho> \<theta> (gab t)) = gab r \<and> GI mass ps ?\<rho> \<theta> a e (gab r)" if r: "r = ?v" for r
  proof -
    have "tval (gbody mass ps ?\<rho> \<theta> (gab t)) = gab r" using G(2) r gt by (simp add: gab_def)
    moreover have "GI mass ps ?\<rho> \<theta> a e (tval (gbody mass ps ?\<rho> \<theta> (gab t)))"
      using gbody_step[where \<rho> = ?\<rho>, OF mono I live] by blast
    ultimately show ?thesis by simp
  qed
  have W2: "wgbody TYPE('l) mass pts D hs m \<theta> t \<le> SPECT (emb (\<lambda>r. tval (gbody mass ps ?\<rho> \<theta> (gab t)) = gab r
      \<and> GI mass ps ?\<rho> \<theta> a e (gab r)) (lift_acost (blk_gr + (?Ta *m Ka + blk_gh))))"
    by (rule emb_pred_mono[OF W post])
  have Cst: "blk_gr + (?Ta *m Ka + blk_gh) \<le> ttime (gbody mass ps ?\<rho> \<theta> (gab t)) *m K"
  proof -
    have "blk_gr + (?Ta *m Ka + blk_gh) \<le> 8 *m K + (?Ta *m K + 5 *m K)"
      by (intro acost_add_mono_nat costmult_mono_right le_nK K) simp_all
    also have "\<dots> = (8 + (?Ta + 5)) *m K" by (simp only: costmult_add_left)
    also have "\<dots> = ttime (gbody mass ps ?\<rho> \<theta> (gab t)) *m K" using G(3) gt by (intro arg_cong[where f = "\<lambda>x. x *m K"]) simp
    finally show ?thesis .
  qed
  show ?thesis unfolding simr_def by (rule spec_weaken[OF W2 Cst])
qed

lemma wgpass_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and m: "1 \<le> m" "m * e \<le> hs" and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K" "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> K" and wfK: "wfR2 K"
    and I0: "GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t0)"
  shows "simr (\<lambda>t s. s = gab t \<and> GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t)) K
     (gpass mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> e (gab t0)) (wgpass TYPE('l) mass pts D hs m \<theta> e t0)"
proof -
  let ?\<rho> = "\<lambda>i. hvr D hs (m * i)"
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  have run: "while_option ?b (\<lambda>s. tval (gbody mass ps ?\<rho> \<theta> s)) (gab t0) \<noteq> None"
    by (rule gpass_run[where \<rho> = ?\<rho>, OF hvr_mono I0])
  have cond: "wgcond e t \<le> SPECT [?b (gab t) \<mapsto> lift_acost blk_gc]" for t
  proof -
    obtain i p s f where t: "t = (i, p, s, f)" by (metis prod_cases4)
    have eq: "?b (gab (i, p, s, f)) = (\<not> f \<and> i < e)" by (simp add: gab_def)
    show ?thesis unfolding t eq by (rule wgcond_spec)
  qed
  have cost: "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m K" by (rule le_nK[OF K(4)]) simp
  note T = twhile_simr[where \<alpha> = gab and W = "\<lambda>t. GI mass ps ?\<rho> \<theta> a e (gab t)" and c = 3 and b = ?b
      and f = "gbody mass ps ?\<rho> \<theta>" and cq = "wgcond e" and fq = "wgbody TYPE('l) mass pts D hs m \<theta>" and K = K,
      OF run I0 wfK cond wgbody_simr[OF P V B m F K(1-3)] cost]
  show ?thesis unfolding gpass_def wgpass_def by (rule T)
qed

subsection \<open>The pick\<close>

text \<open>The pick with its constant steps grouped as the machine computes them; \<open>rpick\<close> is this
  after three steps that name the band constants.\<close>

definition gpick :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat tick" where
  "gpick mass ps D g h hs T = do {
     (r0, th, m) \<leftarrow> step 2 (hvr D hs 0, T div h, 4 * g);
     c0 \<leftarrow> adv mass ps r0 (0, 0);
     r1 \<leftarrow> gpass mass ps (\<lambda>i. hvr D hs (m * i)) th h (gab (0, fst c0, snd c0, False));
     (case snd (snd (snd r1)) of None \<Rightarrow> step 1 0
      | Some k0 \<Rightarrow> do {
          (a, ra, th2, e) \<leftarrow> step 4 (m * k0 + g, hvr D hs (m * k0 + g), th div (2 * g), m * k0 + 3 * g);
          c1 \<leftarrow> adv mass ps ra (0, 0);
          r2 \<leftarrow> gpass mass ps (\<lambda>i. hvr D hs (1 * i)) th2 e (gab (a, fst c1, snd c1, False));
          step 1 (case snd (snd (snd r2)) of None \<Rightarrow> 0 | Some j \<Rightarrow> j) }) }"

definition blk_k0 :: "(char list, nat) acost" where "blk_k0 = blk_wr + blk_dz + cost ''mul'' 1"
definition blk_k1 :: "(char list, nat) acost" where
  "blk_k1 = cost ''mul'' 3 + cost ''add'' 2 + blk_wr + blk_dz"

lemma wpk0_spec:
  assumes "hs < max_snat LENGTH('l::len2)" "D * hs < max_snat LENGTH('l)" "4 < max_snat LENGTH('l)" "4 * g < max_snat LENGTH('l)"
  shows "wpk0 TYPE('l) D g h hs T \<le> SPECT (emb (\<lambda>r. r = (hvr D hs 0, T div h, 4 * g)) (lift_acost blk_k0))"
proof -
  have W: "whvr TYPE('l) D hs 0 \<le> SPECT (emb (\<lambda>r. r = hvr D hs 0) (lift_acost blk_wr))"
    by (rule whvr_spec) (use assms in simp_all)
  show ?thesis
    unfolding wpk0_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF W])
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF wdivz_spec])
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule emb_leI)
      subgoal by simp
      unfolding blk_k0_def blk_wr_def blk_dz_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    using assms by simp_all
qed

lemma wpk1_spec:
  assumes "3 < max_snat LENGTH('l::len2)" "m * k0 + 3 * g < max_snat LENGTH('l)" "hs + (m * k0 + g) < max_snat LENGTH('l)"
    "D * (hs + (m * k0 + g)) < max_snat LENGTH('l)"
  shows "wpk1 TYPE('l) D g hs m th k0 \<le> SPECT (emb (\<lambda>r. r = (m * k0 + g, hvr D hs (m * k0 + g), th div (2 * g), m * k0 + 3 * g))
      (lift_acost blk_k1))"
proof -
  have W: "whvr TYPE('l) D hs (m * k0 + g) \<le> SPECT (emb (\<lambda>r. r = hvr D hs (m * k0 + g)) (lift_acost blk_wr))"
    by (rule whvr_spec) (use assms in simp_all)
  show ?thesis
    unfolding wpk1_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF W])
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF wdivz_spec])
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule emb_leI)
      subgoal by simp
      unfolding blk_k1_def blk_wr_def blk_dz_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    using assms by simp_all
qed

lemma mif_ret_spec: "MIf f (RETURNT a) (RETURNT b) \<le> SPECT (emb (\<lambda>r. r = (if f then a else b)) (lift_acost (cost ''if'' 1)))"
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (simp; fail))+
  done

lemma ret_cont:
  assumes "cost ''if'' 1 \<le> K"
  shows "simr (=) K (step 1 (case snd (snd (snd (gab z))) of None \<Rightarrow> 0 | Some j \<Rightarrow> j))
    (case z of (j, p2, s2, f2) \<Rightarrow> MIf f2 (RETURN j) (RETURN 0))"
proof -
  obtain j p2 s2 f2 where zz: "z = (j, p2, s2, f2)" by (metis prod_cases4)
  have v: "(case snd (snd (snd (gab z))) of None \<Rightarrow> 0 | Some j \<Rightarrow> j) = (if f2 then j else 0)" by (simp add: zz gab_def)
  show ?thesis unfolding v unfolding zz prod.case
    by (rule simr_step[where R = "(=)", OF mif_ret_spec]) (rule le_nK[OF assms], simp)
qed

lemma pick_cont:
  fixes Y :: "nat \<Rightarrow> nat tick"
  assumes Y: "\<And>k0. k0 < e \<Longrightarrow> simr (=) K (Y k0) (Q k0)" and E: "simr (=) K (step 1 (0::nat)) (RETURN 0)"
    and t: "\<And>k. 1 \<le> ttime (Y k)" and I: "GI mass ps \<rho> \<theta> a e (gab z)"
  shows "simr (=) (K + cost ''if'' 1) (case snd (snd (snd (gab z))) of None \<Rightarrow> step 1 0 | Some k0 \<Rightarrow> Y k0)
    (case z of (k0, p1, s1, f1) \<Rightarrow> MIf f1 (Q k0) (RETURN 0))"
proof -
  obtain k0 p1 s1 f1 where zz: "z = (k0, p1, s1, f1)" by (metis prod_cases4)
  have kh: "f1 \<Longrightarrow> k0 < e" using I by (simp add: zz gab_def GI_def)
  have c: "(case snd (snd (snd (gab z))) of None \<Rightarrow> step 1 0 | Some k0 \<Rightarrow> Y k0) = (if f1 then Y k0 else step 1 0)"
    by (simp add: zz gab_def)
  show ?thesis unfolding c unfolding zz prod.case
  proof (rule simr_mif)
    show "simr (=) K (Y k0) (Q k0)" if f1 using Y[OF kh[OF that]] .
    show "simr (=) K (step 1 (0::nat)) (RETURN 0)" if "\<not> f1" by (rule E)
    show "1 \<le> ttime (Y k0)" by (rule t)
    show "1 \<le> ttime (step 1 (0::nat))" by simp
  qed
qed

lemma K_le_if: "(K :: (char list, nat) acost) \<le> K + cost ''if'' 1"
  by (rule acost_le_add_right_trans[OF acost_le_refl])

lemma wpick_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)" "4 < max_snat LENGTH('l)"
      "4 * g < max_snat LENGTH('l)"
    and hs: "hs = 4 * g * h" and g1: "1 \<le> g"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K" "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> K" "blk_k0 \<le> K"
      "blk_k1 \<le> K" "cost ''if'' 1 \<le> K" and wfK: "wfR2 K"
  shows "simr (=) (K + cost ''if'' 1) (gpick mass ps D g h hs T) (wpick TYPE('l) mass pts D g h hs T)"
proof -
  let ?K = "K + cost ''if'' 1"
  have up: "simr R K p q \<Longrightarrow> simr R ?K p q" for R and p :: "'x tick" and q by (erule simr_mono) (rule K_le_if)
  have hsD: "D * hs < max_snat LENGTH('l)" using F(1) mult_le_mono2[of hs "hs + hs" D] by linarith
  have S0: "simr (=) K (step 2 (hvr D hs 0, T div h, 4 * g)) (wpk0 TYPE('l) D g h hs T)"
    by (rule simr_step[where R = "(=)", OF wpk0_spec]) (use F hsD le_nK[OF K(5)] in simp_all)
  have SA: "simr (=) K (adv mass ps r (0, 0)) (wadv TYPE('l) mass pts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P V B] K(1)])
  have m1: "1 \<le> 4 * g" using g1 by simp
  have me: "4 * g * h \<le> hs" using hs by simp
  note G1 = wgpass_simr[OF P V B m1 me F(1,2) K(1-4) wfK]
  have m2: "1 \<le> (1::nat)" by simp
  have inner: "simr (=) K (do {
          (a, ra, th2, e) \<leftarrow> step 4 (4 * g * k0 + g, hvr D hs (4 * g * k0 + g), T div h div (2 * g), 4 * g * k0 + 3 * g);
          c1 \<leftarrow> adv mass ps ra (0, 0);
          r2 \<leftarrow> gpass mass ps (\<lambda>i. hvr D hs (1 * i)) th2 e (gab (a, fst c1, snd c1, False));
          step 1 (case snd (snd (snd r2)) of None \<Rightarrow> 0 | Some j \<Rightarrow> j) })
        (doN {
          (a, ra, th2, e) \<leftarrow> wpk1 TYPE('l) D g hs (4 * g) (T div h) k0;
          (pa, sa) \<leftarrow> wadv TYPE('l) mass pts ra (0, 0);
          (j, p2, s2, f2) \<leftarrow> wgpass TYPE('l) mass pts D hs 1 th2 e (a, pa, sa, False);
          MIf f2 (RETURN j) (RETURN 0) })" if k0: "k0 < h" for k0
  proof -
    let ?a = "4 * g * k0 + g" and ?e = "4 * g * k0 + 3 * g"
    have "4 * g * Suc k0 \<le> 4 * g * h" using k0 by (intro mult_le_mono2) simp
    then have eh: "?e \<le> hs" "?a \<le> hs" using hs by simp_all
    have "D * (hs + ?a) \<le> D * (hs + hs)" using eh by (intro mult_le_mono2) simp
    then have f4: "D * (hs + ?a) < max_snat LENGTH('l)" using F(1) by linarith
    have f3: "3 < max_snat LENGTH('l)" "?e < max_snat LENGTH('l)" "hs + ?a < max_snat LENGTH('l)"
      using F(2,3) eh by linarith+
    have S1: "simr (=) K (step 4 (?a, hvr D hs ?a, T div h div (2 * g), ?e)) (wpk1 TYPE('l) D g hs (4 * g) (T div h) k0)"
      by (rule simr_step[where R = "(=)", OF wpk1_spec[OF f3 f4]]) (rule le_nK[OF K(6)], simp)
    have me2: "1 * ?e \<le> hs" using eh by simp
    note G2 = wgpass_simr[OF P V B m2 me2 F(1,2) K(1-4) wfK]
    let ?ra = "hvr D hs ?a"
    let ?x0 = "(?a, cnt ps ?ra, prefix_weight mass ps ?ra, False)"
    have I0: "GI mass ps (\<lambda>i. hvr D hs (1 * i)) (T div h div (2 * g)) ?a ?e (gab ?x0)"
      by (simp add: gab_def GI_def cnt_le)
    have v: "(case (if f2 then Some j else None) of None \<Rightarrow> 0 | Some j \<Rightarrow> j) = (if f2 then j else (0::nat))" for f2 j
      by simp
    show ?thesis
      apply (rule simr_bind[OF S1])
      apply (simp only: tick_simps)
      apply hypsubst
      apply (simp only: prod.case)
      apply (rule simr_bind[OF SA])
      apply (simp only: adv0(1))
      apply hypsubst
      apply (simp only: prod.case fst_conv snd_conv)
      apply (rule simr_bind[OF G2[OF I0]])
      apply (elim conjE)
      apply (simp only:)
      by (rule ret_cont[OF K(7)])
  qed
  let ?r0 = "hvr D hs 0"
  let ?x0 = "(0::nat, cnt ps ?r0, prefix_weight mass ps ?r0, False)"
  have I0: "GI mass ps (\<lambda>i. hvr D hs (4 * g * i)) (T div h) 0 h (gab ?x0)"
    by (simp add: gab_def GI_def cnt_le)
  have E: "simr (=) K (step 1 (0::nat)) (RETURN 0)"
    by (rule simr_step[where R = "(=)", OF ret_spec]) (cases K, simp add: zero_acost_def less_eq_acost_def)
  show ?thesis
    unfolding gpick_def wpick_def
    apply (rule simr_bind[OF up[OF S0]])
    apply (simp only: tick_simps)
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule simr_bind[OF up[OF SA]])
    apply (simp only: adv0(1))
    apply hypsubst
    apply (simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF G1[OF I0]]])
    apply (elim conjE)
    apply (simp only:)
    apply (rule pick_cont[OF inner E])
    by simp_all

qed

subsection \<open>The pieces of the node\<close>

definition blk_rd :: "(char list, nat) acost" where
  "blk_rd = cost ''mul'' 1 + blk_dz + blk_wr + blk_wr + blk_wr + blk_wr + cost ''add'' 4 + blk_sz + blk_sz"

definition blk_sl :: "(char list, nat) acost" where "blk_sl = cost ''icmp_sle'' 1 + cost ''if'' 1"

definition blk_nd :: "(char list, nat) acost" where
  "blk_nd = blk_dz + cost ''add'' 1 + cost ''mul'' 2 + blk_dz + cost'_narray_new 3 + cost'_narray_new 5
     + 8 *m mop_array_upd_cost"

lemma wrads_spec:
  assumes A: "4 < max_snat LENGTH('l::len2)" "4 * h < max_snat LENGTH('l)" "Suc i < max_snat LENGTH('l)" "Suc j < max_snat LENGTH('l)"
    "hs + Suc i < max_snat LENGTH('l)" "D * (hs + Suc i) < max_snat LENGTH('l)"
    "hs + Suc j < max_snat LENGTH('l)" "D * (hs + Suc j) < max_snat LENGTH('l)"
    "hvr D hs i + D div (4 * h) < max_snat LENGTH('l)" "hvr D hs j + D div (4 * h) < max_snat LENGTH('l)"
  shows "wrads TYPE('l) D h hs i j \<le> SPECT (emb (\<lambda>r. r = (D div (4 * h), hvr D hs i, hvr D hs (Suc i),
      hvr D hs i + D div (4 * h), hvr D hs i - D div (4 * h), hvr D hs j, hvr D hs (Suc j),
      hvr D hs j + D div (4 * h), hvr D hs j - D div (4 * h))) (lift_acost blk_rd))"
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
    apply (rule gwp_use_spec[OF wdivz_spec])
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

lemma find_upt_lt: "List.find P [a..<e] = Some j \<Longrightarrow> j < e"
  by (auto simp: find_Some_iff)

lemma gpick_lt:
  assumes g: "1 \<le> g" and h: "1 \<le> h" and hs: "hs = 4 * g * h"
  shows "tval (gpick mass ps D g h hs T) < hs"
proof -
  let ?r1 = "\<lambda>i. hvr D hs (4 * g * i)"
  let ?c0 = "(cnt ps (hvr D hs 0), prefix_weight mass ps (hvr D hs 0))"
  have p0: "cnt ps (hvr D hs 0) = cnt ps (?r1 0)" "prefix_weight mass ps (hvr D hs 0) = prefix_weight mass ps (?r1 0)" by simp_all
  note G1 = gpass_spec(1)[where \<rho> = ?r1 and a = 0 and e = h and \<theta> = "T div h", OF hvr_mono le0 p0]
  have hs4: "4 * g \<le> hs" using h hs by simp
  show ?thesis
  proof (cases "snd (snd (snd (tval (gpass mass ps ?r1 (T div h) h (0, fst ?c0, snd ?c0, None)))))")
    case None
    then show ?thesis using hs4 g by (simp add: gpick_def adv0(1) gab_def)
  next
    case (Some k0)
    have k0: "k0 < h" using Some G1 by (auto intro: find_upt_lt)
    let ?a = "4 * g * k0 + g" and ?e = "4 * g * k0 + 3 * g"
    let ?r2 = "\<lambda>i. hvr D hs (1 * i)"
    have p1: "cnt ps (hvr D hs ?a) = cnt ps (?r2 ?a)" "prefix_weight mass ps (hvr D hs ?a) = prefix_weight mass ps (?r2 ?a)" by simp_all
    have ae: "?a \<le> ?e" by simp
    note G2 = gpass_spec(1)[where \<rho> = ?r2 and a = ?a and e = ?e and \<theta> = "T div h div (2 * g)", OF hvr_mono[where m = 1] ae p1]
    have "4 * g * Suc k0 \<le> 4 * g * h" using k0 by (intro mult_le_mono2) simp
    then have eh: "?e < hs" using hs g by simp
    let ?g2 = "gpass mass ps ?r2 (T div h div (2 * g)) ?e (?a, cnt ps (hvr D hs ?a), prefix_weight mass ps (hvr D hs ?a), None)"
    have "(case snd (snd (snd (tval ?g2))) of None \<Rightarrow> 0 | Some j \<Rightarrow> j) < hs"
    proof (cases "snd (snd (snd (tval ?g2)))")
      case None then show ?thesis using hs4 g by simp
    next
      case (Some j)
      have "j < ?e" using Some G2 by (auto intro: find_upt_lt)
      then show ?thesis using Some eh by simp
    qed
    then show ?thesis using Some by (simp add: gpick_def adv0(1) gab_def)
  qed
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

definition ghsets :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> helem list
    \<Rightarrow> helem list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (rnode \<times> nat list \<times> nat list) tick" where
  "ghsets mass Ps D d g h hs T ps qs pa qa = do {
     i \<leftarrow> gpick mass ps D g h hs T;
     j \<leftarrow> gpick mass qs D g h hs T;
     pa1 \<leftarrow> rposw ps pa;
     qa1 \<leftarrow> rposw qs qa;
     (hw, ri, ri1, rih, ril, rj, rj1, rjh, rjl) \<leftarrow> step 9 (D div (4 * h), hvr D hs i, hvr D hs (Suc i),
        hvr D hs i + D div (4 * h), hvr D hs i - D div (4 * h), hvr D hs j, hvr D hs (Suc j),
        hvr D hs j + D div (4 * h), hvr D hs j - D div (4 * h));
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
    and hs: "hs = 4 * g * h" and g1: "1 \<le> g" and h1: "1 \<le> h"
    and pa: "\<forall>x\<in>set pts. snd x < length pa" and qa: "\<forall>x\<in>set qts. snd x < length qa"
    and np: "np = length Ps" "np + np + 1 < max_snat LENGTH('l)" and VP: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K" "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> K" "blk_k0 \<le> K"
      "blk_k1 \<le> K" "cost ''if'' 1 \<le> K" "blk_pw + for_it_cost \<le> K" "blk_pc + for_it_cost \<le> K" "for_exit_cost \<le> K"
      "blk_rd \<le> K" "blk_sl \<le> K" "blk_fb + for_it_cost \<le> K" "cost'_narray_new 0 + for_exit_cost \<le> K" "blk_nd \<le> K"
    and wfK: "wfR2 K"
  shows "simr (\<lambda>r v. v = hab Ps r \<and> wnode_full (fst r)) (K + cost ''if'' 1) (ghsets mass Ps D d g h hs T ps qs pa qa)
    (whsets TYPE('l) mass D d g h hs Ps np T pts qts pa qa)"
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
  note PK = wpick_simr[OF P(1) V(1) B(1,2,5) F(1,2) F4 F(4) hs g1 K(1-7) wfK]
  note QK = wpick_simr[OF P(2) V(2) B(3,4,5) F(1,2) F4 F(4) hs g1 K(1-7) wfK]
  have K4: "blk_pw + for_it_cost \<le> 4 *m K" "blk_pc + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
    using le_nK[OF K(8), of 4] le_nK[OF K(9), of 4] K(10) by simp_all
  have RD: "simr (=) K (step 9 (D div (4 * h), hvr D hs i, hvr D hs (Suc i), hvr D hs i + D div (4 * h), hvr D hs i - D div (4 * h),
      hvr D hs j, hvr D hs (Suc j), hvr D hs j + D div (4 * h), hvr D hs j - D div (4 * h))) (wrads TYPE('l) D h hs i j)"
    if i: "i < hs" and j: "j < hs" for i j
  proof (rule simr_step[where R = "(=)", OF wrads_spec])
    have di: "D * (hs + Suc i) \<le> D * (hs + hs)" "D * (hs + Suc j) \<le> D * (hs + hs)" using i j by (intro mult_le_mono2; simp)+
    have hv: "hvr D hs i \<le> 2 * D" "hvr D hs j \<le> 2 * D" using i j hs4(4) by (intro hvr_le; simp)+
    have dv: "D div (4 * h) \<le> D" by simp
    show "4 * h < max_snat LENGTH('l)" "Suc i < max_snat LENGTH('l)" "Suc j < max_snat LENGTH('l)"
      "hs + Suc i < max_snat LENGTH('l)" "hs + Suc j < max_snat LENGTH('l)" using i j hs4 F(2) by linarith+
    show "D * (hs + Suc i) < max_snat LENGTH('l)" "D * (hs + Suc j) < max_snat LENGTH('l)" using di F(1) by linarith+
    show "hvr D hs i + D div (4 * h) < max_snat LENGTH('l)" "hvr D hs j + D div (4 * h) < max_snat LENGTH('l)"
      using hv dv DD F(1) by linarith+
    show "4 < max_snat LENGTH('l)" by (rule F4)
    show "blk_rd \<le> 9 *m K" by (rule le_nK[OF K(11)]) simp
  qed
  have SAp: "simr (=) K (adv mass ps r (0, 0)) (wadv TYPE('l) mass pts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(1) V(1) B(1,2,5)] K(1)])
  have SAq: "simr (=) K (adv mass qs r (0, 0)) (wadv TYPE('l) mass qts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(2) V(2) B(3,4,5)] K(1)])
  have SL: "simr (=) K (step 4 (if hw \<le> r then c else 0)) (wsel hw r c)" for hw r c
    by (rule simr_step[where R = "(=)", OF wsel_spec]) (rule le_nK[OF K(12)], simp)
  let ?pa = "posw ps (length ps) pa" and ?qa = "posw qs (length qs) qa"
  have VP1: "\<forall>v\<in>set Ps. v < length ?pa \<and> v < length ?qa" using VP by simp
  have npm: "np < max_snat LENGTH('l)" using np(2) by linarith
  have KF: "cost'_narray_new 0 + for_exit_cost \<le> 1 *m K" using K(14) by simp
  have FL: "simr (=) K (step (n * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    if n: "1 \<le> n" for n wx a b wy c e
    by (rule wfilt_simr[OF np(1) npm VP1 np(2) refl le_nK[OF K(13) n] KF])
  have FL8: "simr (=) K (step (8 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL12: "simr (=) K (step (12 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL2: "simr (\<lambda>y k. y = (k, k)) K (step (8 * length Ps + 2) (hfilt wx a b wy c e ?pa ?qa Ps))
      (wfilt2 TYPE('l) Ps np ?pa ?qa wx a b wy c e)" for wx a b wy c e
    by (rule wfilt2_simr[OF np(1) npm VP1 np(2) refl _ KF]) (rule le_nK[OF K(13)], simp)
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
  note ND = wnode_full_simr[OF F(3,5,6) Dh K(15)]
  note GL = gpick_lt[OF g1 h1 hs]
  show ?thesis
    unfolding ghsets_def whsets_def
    apply (rule simr_bind[OF PK[of T]])
    apply hypsubst
    apply (rule simr_bind[OF QK[of T]])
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
  "Khs = Ka + (blk_gr + (blk_gh + ((blk_gc + cost ''if'' 1 + cost ''call'' 1) + (blk_k0 + (blk_k1 + (cost ''if'' 1
     + ((blk_pw + for_it_cost) + ((blk_pc + for_it_cost) + (for_exit_cost + (blk_rd + (blk_sl + ((blk_fb + for_it_cost)
     + ((cost'_narray_new 0 + for_exit_cost) + blk_nd)))))))))))))"

lemma Khs_parts: "Ka \<le> Khs" "blk_gr \<le> Khs" "blk_gh \<le> Khs" "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> Khs"
  "blk_k0 \<le> Khs" "blk_k1 \<le> Khs" "cost ''if'' 1 \<le> Khs" "blk_pw + for_it_cost \<le> Khs" "blk_pc + for_it_cost \<le> Khs"
  "for_exit_cost \<le> Khs" "blk_rd \<le> Khs" "blk_sl \<le> Khs" "blk_fb + for_it_cost \<le> Khs"
  "cost'_narray_new 0 + for_exit_cost \<le> Khs" "blk_nd \<le> Khs"
  unfolding Khs_def by kh_le+

lemma wfR2_Khs: "wfR2 Khs"
  unfolding Khs_def Ka_def blk_ac_def blk_ab_def blk_gr_def blk_wr_def blk_dz_def blk_gh_def blk_sz_def blk_gc_def blk_k0_def
    blk_k1_def blk_pw_def blk_pc_def blk_rd_def blk_sl_def blk_fb_def blk_hp_def blk_nd_def dpush_acost_def Kdyn_def
    for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

end
