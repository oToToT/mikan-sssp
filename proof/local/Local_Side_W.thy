section \<open>Computing a clipped side layout on the word machine\<close>
theory Local_Side_W
  imports Side_RAM "Mikan_Reader.Grid_Gate_W"
begin

hide_const (open) Correctness.cost
sepref_register mop_oarray_free mop_oarray_new mop_oarray_extract mop_oarray_upd

definition wmin :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wmin TY a n = doN { c \<leftarrow> SPECc2 ''icmp_slt'' (<) a n; MIf c (RETURN a) (RETURN n) }"

sepref_register "wmin TYPE('l::len2)"

sepref_def wmin_impl is "uncurry (PR_CONST (wmin TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wmin_def
  by sepref_solver

subsection \<open>The cut lists into the buckets\<close>

definition wrb :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list, ecost) nrest" where
  "wrb TY pts j i bk = doN { (k, v) \<leftarrow> mop_dnth pts i; (bk, _) \<leftarrow> wbpush TY v j bk; RETURN bk }"

definition wcutb :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wcutb TY j c bk = (case c of (out, pts, a, b, c1, c2) \<Rightarrow> doN {
     n \<leftarrow> mop_dlen pts;
     ha \<leftarrow> wmin TY a n;
     bk \<leftarrow> wfor TY 0 ha (wrb TY pts j) bk;
     ASSERT (j + 2 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     j1 \<leftarrow> SPECc2 ''add'' (+) j 1;
     hb \<leftarrow> wmin TY b n;
     bk \<leftarrow> wfor TY 0 hb (wrb TY pts j1) bk;
     j2 \<leftarrow> SPECc2 ''add'' (+) j 2;
     hz \<leftarrow> wmin TY c2 n;
     lz \<leftarrow> wmin TY c1 hz;
     bk \<leftarrow> wfor TY lz hz (wrb TY pts j2) bk;
     wforget pts;
     RETURN bk })"

definition wdmb :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut option list \<times> nat list option list
    \<Rightarrow> (wcut option list \<times> nat list option list, ecost) nrest" where
  "wdmb TY c x = (case x of (cs, bk) \<Rightarrow> doN {
     (z, cs) \<leftarrow> mop_oarray_extract cs c;
     ASSERT (3 * c < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''mul'' (*) 3 c;
     bk \<leftarrow> wcutb TY j z bk;
     RETURN (cs, bk) })"

definition wdmk :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list, ecost) nrest" where
  "wdmk TY k cs bk = doN {
     (cs, bk) \<leftarrow> wfor TY 0 k (wdmb TY) (cs, bk);
     mop_oarray_free cs;
     RETURN bk }"

sepref_register "wdmb TYPE('l::len2)"

sepref_def wdmb_impl is "uncurry (PR_CONST (wdmb TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdmb_def wcutb_def wrb_def wbpush_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>The sorted lists\<close>

definition wdoj :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wdoj TY l v q out = doN { j \<leftarrow> mop_dnth l q; (out, _) \<leftarrow> wbpush TY j v out; RETURN out }"

definition wdob :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list option list \<times> nat list option list
    \<Rightarrow> (nat list option list \<times> nat list option list, ecost) nrest" where
  "wdob TY Ps i x = (case x of (bk, out) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth Ps i;
     (l, bk) \<leftarrow> mop_oarray_extract bk v;
     n \<leftarrow> mop_dlen l;
     out \<leftarrow> wfor TY 0 n (wdoj TY l v) out;
     bk \<leftarrow> mop_oarray_upd bk v l;
     RETURN (bk, out) })"

definition wdist :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list \<times> nat list option list, ecost) nrest" where
  "wdist TY Ps np m3 bk = doN {
     out \<leftarrow> wonew TY m3;
     (bk, out) \<leftarrow> wfor TY 0 np (wdob TY Ps) (bk, out);
     (bk, _) \<leftarrow> wfor TY 0 np (wclb TY Ps) (bk, 0);
     RETURN (out, bk) }"

sepref_register "wdob TYPE('l::len2)" "wdist TYPE('l::len2)"

sepref_def wdob_impl is "uncurry2 (PR_CONST (wdob TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdob_def wdoj_def wbpush_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wdist_impl is "uncurry3 (PR_CONST (wdist TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdist_def wonew_def wonb_def wclb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>The node of a side\<close>

text \<open>Cut \<open>c\<close> owns the lists \<open>3c\<close>, \<open>3c + 1\<close> and \<open>3c + 2\<close> of the sorted lists: its
  outer piece, its ball and its band. They move into the node's arrays: the ball becomes
  child \<open>c\<close> on the outer side and child \<open>m - c\<close> on the inner side, the order of \<open>rkids\<close> in
  \<open>Side_RAM\<close>, and the outer piece and the band become two outputs; the rest \<open>R\<close> comes in
  two copies.\<close>

type_synonym wsn = "nat list option list \<times> (nat list \<times> nat) option list \<times> (nat \<times> nat list) option list"

definition wsnb :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wsn \<Rightarrow> (wsn, ecost) nrest" where
  "wsnb TY sd m d c x = (case x of (out, ks, os) \<Rightarrow> doN {
     ASSERT (3 * c + 2 < max_snat LENGTH('l) \<and> 2 * m + 1 < max_snat LENGTH('l) \<and> c < m
       \<and> 2 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''mul'' (*) 3 c;
     (A, out) \<leftarrow> mop_oarray_extract out j;
     j1 \<leftarrow> SPECc2 ''add'' (+) j 1;
     (B, out) \<leftarrow> mop_oarray_extract out j1;
     j2 \<leftarrow> SPECc2 ''add'' (+) j 2;
     (Z, out) \<leftarrow> mop_oarray_extract out j2;
     MIf sd
       (doN {
          ks \<leftarrow> mop_oarray_upd ks c (B, d);
          q \<leftarrow> SPECc2 ''mul'' (*) 2 c;
          c1 \<leftarrow> SPECc2 ''add'' (+) c 1;
          os \<leftarrow> mop_oarray_upd os q (c1, A);
          q1 \<leftarrow> SPECc2 ''add'' (+) q 1;
          os \<leftarrow> mop_oarray_upd os q1 (0, Z);
          RETURN (out, ks, os) })
       (doN {
          mc \<leftarrow> SPECc2 ''sub'' (-) m c;
          ks \<leftarrow> mop_oarray_upd ks mc (B, d);
          q \<leftarrow> SPECc2 ''mul'' (*) 2 mc;
          mc1 \<leftarrow> SPECc2 ''add'' (+) mc 1;
          os \<leftarrow> mop_oarray_upd os q (mc1, A);
          q1 \<leftarrow> SPECc2 ''sub'' (-) q 1;
          os \<leftarrow> mop_oarray_upd os q1 (0, Z);
          RETURN (out, ks, os) }) })"

sepref_register "wsnb TYPE('l::len2)"

sepref_def wsnb_impl is "uncurry4 (PR_CONST (wsnb TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bk_assn TYPE('l) \<times>\<^sub>a eoarray_assn (vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))
          \<times>\<^sub>a eoarray_assn (snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a eoarray_assn (vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))
          \<times>\<^sub>a eoarray_assn (snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l))"
  unfolding PR_CONST_def wsnb_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>The layout\<close>

definition wbfb :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wbfb TY Ps a i acc = doN {
     v \<leftarrow> mop_array_nth Ps i;
     t \<leftarrow> mop_array_nth a v;
     MIf t (doN { ASSERT (length acc + length acc + 1 < max_snat LENGTH('l)); mop_dpush acc v }) (RETURN acc) }"

definition wbfilt :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (nat list, ecost) nrest" where
  "wbfilt TY Ps np a = doN { acc \<leftarrow> mop_dempty (snat_assn' TY) TY; wfor TY 0 np (wbfb TY Ps a) acc }"

definition wenode :: "'l::len2 itself \<Rightarrow> (wnode, ecost) nrest" where
  "wenode TY = doN {
     ks \<leftarrow> mop_oarray_new 0;
     os \<leftarrow> mop_oarray_new 0;
     RETURN (ks, 1, 0, os, 0, 0) }"

sepref_register "wbfb TYPE('l::len2)" "wbfilt TYPE('l::len2)" "wenode TYPE('l::len2)"

sepref_def wbfb_impl is "uncurry3 (PR_CONST (wbfb TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wbfb_def
  by sepref_solver

sepref_def wbfilt_impl is "uncurry2 (PR_CONST (wbfilt TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      \<rightarrow>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wbfilt_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wenode_impl is "uncurry0 (PR_CONST (wenode TYPE('l::len2)))"
  :: "unit_assn\<^sup>k \<rightarrow>\<^sub>a wnode_assn TYPE('l::len2)"
  unfolding PR_CONST_def wenode_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>Pushing onto the buckets\<close>

definition bpush :: "nat \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "bpush j l bk = fold (\<lambda>v a. a[v := a ! v @ [j]]) l bk"

lemma bpush_snoc: "bpush j (l @ [v]) bk = (bpush j l bk)[v := bpush j l bk ! v @ [j]]"
  by (simp add: bpush_def)

lemma bpush_length [simp]: "length (bpush j l bk) = length bk"
  unfolding bpush_def by (induction l arbitrary: bk) simp_all

lemma bpush_nth:
  assumes "distinct l" "set l \<subseteq> {..<length bk}" "u < length bk"
  shows "bpush j l bk ! u = (if u \<in> set l then bk ! u @ [j] else bk ! u)"
  using assms
proof (induction l arbitrary: bk)
  case Nil then show ?case by (simp add: bpush_def)
next
  case (Cons v l)
  have v: "v < length bk" "v \<notin> set l" "distinct l" using Cons.prems by auto
  have IH: "bpush j l (bk[v := bk ! v @ [j]]) ! u = (if u \<in> set l then bk[v := bk ! v @ [j]] ! u @ [j] else bk[v := bk ! v @ [j]] ! u)"
    using Cons.IH[OF v(3)] Cons.prems by auto
  show ?case using IH v Cons.prems(3) by (cases "u = v") (auto simp: bpush_def)
qed

fun dist_fw :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "dist_fw j [] bk = bk"
| "dist_fw j (l # Ls) bk = dist_fw (Suc j) Ls (bpush j l bk)"

lemma dist_fw_length [simp]: "length (dist_fw j Ls bk) = length bk"
  by (induction Ls arbitrary: j bk) simp_all

lemma dist_fw_append: "dist_fw j (Ls1 @ Ls2) bk = dist_fw (j + length Ls1) Ls2 (dist_fw j Ls1 bk)"
  by (induction Ls1 arbitrary: j bk) simp_all

lemma dist_fw_nth:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" and v: "v < length bk"
  shows "dist_fw j Ls bk ! v = bk ! v @ map (\<lambda>i. j + i) (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls])"
using assms(1) v proof (induction Ls arbitrary: j bk)
  case Nil then show ?case by simp
next
  case (Cons l Ls)
  let ?b = "bpush j l bk"
  have p: "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length ?b}" "distinct l" "set l \<subseteq> {..<length bk}"
    using Cons.prems by auto
  have IH: "dist_fw (Suc j) Ls ?b ! v = ?b ! v @ map (\<lambda>i. Suc j + i) (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls])"
    using Cons.IH[OF p(1)] Cons.prems(2) by simp
  have up: "[0..<Suc (length Ls)] = 0 # map Suc [0..<length Ls]" by (simp add: upt_conv_Cons map_Suc_upt)
  have fm: "filter (\<lambda>i. v \<in> set ((l # Ls) ! i)) (map Suc [0..<length Ls]) =
      map Suc (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls])"
    by (simp add: filter_map comp_def)
  have mm: "map (\<lambda>i. j + i) (map Suc xs) = map (\<lambda>i. Suc j + i) xs" for xs :: "nat list" by simp
  have B: "bpush j l bk ! v = (if v \<in> set l then bk ! v @ [j] else bk ! v)" by (rule bpush_nth[OF p(2,3) Cons.prems(2)])
  show ?case unfolding dist_fw.simps IH B length_Cons up
    by (cases "v \<in> set l") (simp_all only: filter.simps nth_Cons_0 fm mm if_True if_False list.map append_Cons, simp_all)
qed

lemma dist_fw_mk:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" and e: "\<forall>v<length bk. bk ! v = []"
  shows "dist_fw 0 Ls bk = dist_mk 0 Ls bk"
proof (rule nth_equalityI)
  show "length (dist_fw 0 Ls bk) = length (dist_mk 0 Ls bk)" by (simp add: dist_mk_length)
  fix v assume "v < length (dist_fw 0 Ls bk)"
  then have v: "v < length bk" by simp
  show "dist_fw 0 Ls bk ! v = dist_mk 0 Ls bk ! v"
    using dist_fw_nth[OF assms(1) v, of 0] dist_mk_spec[OF assms(1) v, of 0] e v by simp
qed

subsection \<open>Putting the vertices into their lists\<close>

definition oput :: "nat \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "oput v l out = fold (\<lambda>j a. a[j := a ! j @ [v]]) l out"

lemma oput_bpush: "oput v l out = bpush v l out"
  by (simp add: oput_def bpush_def)

definition dout_fw :: "nat list \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "dout_fw Ps bk out = fold (\<lambda>v a. oput v (bk ! v) a) Ps out"

lemma dout_fw_snoc: "dout_fw (Ps @ [v]) bk out = oput v (bk ! v) (dout_fw Ps bk out)"
  by (simp add: dout_fw_def)

lemma dout_fw_length [simp]: "length (dout_fw Ps bk out) = length out"
  by (induction Ps rule: rev_induct) (simp_all add: dout_fw_def[of "[]"] dout_fw_snoc oput_bpush)

lemma dout_fw_nth:
  assumes "\<forall>v \<in> set Ps. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length out}" and j: "j < length out"
  shows "dout_fw Ps bk out ! j = out ! j @ filter (\<lambda>v. j \<in> set (bk ! v)) Ps"
using assms(1) proof (induction Ps rule: rev_induct)
  case Nil then show ?case by (simp add: dout_fw_def)
next
  case (snoc v Ps)
  have p: "\<forall>v \<in> set Ps. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length out}" "distinct (bk ! v)"
    "set (bk ! v) \<subseteq> {..<length (dout_fw Ps bk out)}" using snoc.prems by auto
  show ?case using snoc.IH[OF p(1)] bpush_nth[OF p(2,3), of j v] j by (simp add: dout_fw_snoc oput_bpush)
qed

definition blk_wm :: "(char list, nat) acost" where "blk_wm = cost ''icmp_slt'' 1 + cost ''if'' 1"

lemma wmin_spec: "wmin TYPE('l::len2) a n \<le> SPECT (emb (\<lambda>r. r = min a n) (lift_acost blk_wm))"
  unfolding wmin_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by ((rule emb_leI, (auto; fail), (unfold blk_wm_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?))+

lemma wmin_K: "blk_wm \<le> K \<Longrightarrow> wmin TYPE('l::len2) a n \<le> SPECT (emb (\<lambda>r. r = min a n) (lift_acost (1 *m K)))"
  by (rule spec_oneK[OF wmin_spec])

lemma wrb_spec:
  assumes i: "i < length pts" and v: "snd (pts ! i) < length bk"
    and f: "length (bk ! snd (pts ! i)) + length (bk ! snd (pts ! i)) + 1 < max_snat LENGTH('l::len2)"
  shows "wrb TYPE('l) pts j i (map Some bk)
    \<le> SPECT (emb (\<lambda>r. r = map Some (bk[snd (pts ! i) := bk ! snd (pts ! i) @ [j]])) (lift_acost blk_rb))"
proof -
  obtain k u where e: "pts ! i = (k, u)" by (cases "pts ! i") auto
  have u: "u = snd (pts ! i)" using e by simp
  note A = stack_nth_spec[OF i, unfolded e]
  show ?thesis unfolding wrb_def blk_rb_def u[symmetric]
    apply (rule spec_bind[OF A])
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule spec_bind[OF wbpush_spec[OF v f, unfolded u[symmetric]], where C = 0, simplified])
    by (simp add: Bucket_W.ret_spec)
qed

lemma wrl_spec:
  assumes ab: "lo \<le> hi" "hi \<le> length pts" "hi < max_snat LENGTH('l::len2)" and d: "distinct (map snd pts)"
    and V: "\<forall>x\<in>set pts. snd x < length bk" and M: "\<forall>u<length bk. length (bk ! u) \<le> M"
    and f: "M + M + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K"
  shows "wfor TYPE('l) lo hi (wrb TYPE('l) pts j) (map Some bk)
    \<le> SPECT (emb (\<lambda>r. r = map Some (bpush j (map snd (drop lo (take hi pts))) bk)) (lift_acost ((hi - lo + 1) *m K)))"
proof -
  let ?I = "\<lambda>i s. s = map Some (bpush j (map snd (drop lo (take i pts))) bk)"
  have W: "wfor TYPE('l) lo hi (wrb TYPE('l) pts j) (map Some bk)
      \<le> SPECT (emb (?I hi) (lift_acost ((sum_list (map (\<lambda>_. 1) [lo..<hi]) + 1) *m K)))"
  proof (rule wfor_nrule[OF ab(1,3), where I = "?I" and C = "\<lambda>_. blk_rb"])
    show "?I lo (map Some bk)" by (simp add: bpush_def)
    show "wfR2 blk_rb" by (rule wfR2_blk_rb)
    show "blk_rb + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by simp_all
  next
    fix i s assume i: "lo \<le> i" "i < hi" and s: "?I i s"
    let ?l = "map snd (drop lo (take i pts))" and ?v = "snd (pts ! i)"
    have il: "i < length pts" using i ab by simp
    have dl: "distinct ?l"
    proof -
      have "distinct (map snd (take i pts))" using d by (metis distinct_take take_map)
      then show ?thesis by (metis distinct_drop drop_map)
    qed
    have sub: "set (drop lo (take i pts)) \<subseteq> set pts"
      by (rule subset_trans[OF set_drop_subset set_take_subset])
    have sl: "set ?l \<subseteq> {..<length bk}" using V sub by auto
    have nv: "?v \<notin> set ?l"
    proof
      assume "?v \<in> set ?l"
      then obtain t where t: "t < i - lo" "snd (pts ! (lo + t)) = ?v" using il
        by (auto simp: in_set_conv_nth nth_drop)
      have q: "lo \<le> lo + t" "lo + t < i" "snd (pts ! (lo + t)) = ?v"
        using t by simp_all
      have "lo + t < length pts" using q il by simp
      then show False using q il nth_eq_iff_index_eq[OF d, of "lo + t" i] by simp
    qed
    have vb: "?v < length bk" using V il by simp
    have e: "bpush j ?l bk ! ?v = bk ! ?v" using bpush_nth[OF dl sl vb] nv by simp
    have ff: "length (bpush j ?l bk ! ?v) + length (bpush j ?l bk ! ?v) + 1 < max_snat LENGTH('l)"
      using M[rule_format, OF vb] f unfolding e by linarith
    have tk: "drop lo (take (Suc i) pts) = drop lo (take i pts) @ [pts ! i]"
      using i il by (simp add: take_Suc_conv_app_nth)
    show "wrb TYPE('l) pts j i s \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_rb))"
      unfolding s
      by (rule spec_postK[OF wrb_spec[OF il _ ff]]) (simp_all add: vb tk bpush_snoc)
  qed
  show ?thesis using W by (simp add: sum_list_triv)
qed

lemma cut3_cutab: "cut3 (cutab (out, pts, a, b, c1, c2)) = [map snd (take a pts), map snd (take b pts), map snd (drop c1 (take c2 pts))]"
  unfolding cutab_def cut3_def
  by (simp add: take_map drop_map map_map comp_def hrec_def split_def)

lemma dist_fw3: "dist_fw j [x, y, z] bk = bpush (j + 2) z (bpush (j + 1) y (bpush j x bk))"
  by simp

lemma bpush_M:
  assumes "distinct l" "set l \<subseteq> {..<length bk}" "\<forall>u<length bk. length (bk ! u) \<le> M"
  shows "\<forall>u<length (bpush j l bk). length (bpush j l bk ! u) \<le> Suc M"
  using assms bpush_nth[OF assms(1,2)] by (auto simp: le_SucI)

lemma snd_take_facts:
  assumes "distinct (map snd pts)" "\<forall>x\<in>set pts. snd x < n"
  shows "distinct (map snd (take a pts))" "set (map snd (take a pts)) \<subseteq> {..<n}"
    "distinct (map snd (drop c (take a pts)))" "set (map snd (drop c (take a pts))) \<subseteq> {..<n}"
proof -
  have t: "map snd (take a pts) = take a (map snd pts)" "map snd (drop c (take a pts)) = drop c (take a (map snd pts))"
    by (simp_all add: take_map drop_map)
  show "distinct (map snd (take a pts))" "distinct (map snd (drop c (take a pts)))" unfolding t using assms(1) by simp_all
  have V: "set (map snd pts) \<subseteq> {..<n}" using assms(2) by auto
  have A: "set (take a (map snd pts)) \<subseteq> {..<n}" by (rule subset_trans[OF set_take_subset V])
  have Z: "set (drop c (take a (map snd pts))) \<subseteq> {..<n}" by (rule subset_trans[OF set_drop_subset A])
  show "set (map snd (take a pts)) \<subseteq> {..<n}" "set (map snd (drop c (take a pts))) \<subseteq> {..<n}"
    unfolding t by (rule A, rule Z)
qed

lemma wcutb_spec:
  assumes d: "distinct (map snd pts)" and V: "\<forall>x\<in>set pts. snd x < length bk" and M: "\<forall>u<length bk. length (bk ! u) \<le> M"
    and f: "M + M + 5 < max_snat LENGTH('l::len2)" "length pts < max_snat LENGTH('l)" "j + 2 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "blk_wm \<le> K" "cost ''add'' 1 \<le> K"
  shows "wcutb TYPE('l) j (out, pts, a, b, c1, c2) (map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = map Some (dist_fw j (cut3 (cutab (out, pts, a, b, c1, c2))) bk))
      (lift_acost ((sum_list (map length (cut3 (cutab (out, pts, a, b, c1, c2)))) + 9) *m K)))"
proof -
  let ?n = "length pts"
  let ?A = "map snd (take a pts)" and ?B = "map snd (take b pts)" and ?Z = "map snd (drop c1 (take c2 pts))"
  let ?b1 = "bpush j ?A bk"
  let ?b2 = "bpush (j + 1) ?B ?b1"
  let ?b3 = "bpush (j + 2) ?Z ?b2"
  note SA = snd_take_facts[OF d V, of a] and SB = snd_take_facts[OF d V, of b]
  have M1: "\<forall>u<length ?b1. length (?b1 ! u) \<le> Suc M" by (rule bpush_M[OF SA(1,2) M])
  have M2: "\<forall>u<length ?b2. length (?b2 ! u) \<le> Suc (Suc M)" by (rule bpush_M[OF SB(1) _ M1]) (use SB(2) in simp)
  have V1: "\<forall>x\<in>set pts. snd x < length ?b1" "\<forall>x\<in>set pts. snd x < length ?b2" using V by simp_all
  have f1: "M + M + 1 < max_snat LENGTH('l)" "Suc M + Suc M + 1 < max_snat LENGTH('l)"
    "Suc (Suc M) + Suc (Suc M) + 1 < max_snat LENGTH('l)" using f(1) by simp_all
  have mn: "min x ?n \<le> ?n" "min x ?n < max_snat LENGTH('l)" for x using f(2) by simp_all
  have take_min: "take (min n (length xs)) xs = take n xs" for xs :: "'a list" and n
    by (cases "n \<le> length xs") (simp_all add: min_def)
  have ac: "j + 2 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)" using f(3) by linarith
  have L1: "wfor TYPE('l) 0 (min a ?n) (wrb TYPE('l) pts j) (map Some bk)
      \<le> SPECT (emb (\<lambda>r. r = map Some ?b1) (lift_acost ((length ?A + 1) *m K)))"
    using wrl_spec[OF _ mn(1,2) d V M f1(1) K(1,2), of 0 a j] by (simp add: take_min min.commute)
  have L2: "wfor TYPE('l) 0 (min b ?n) (wrb TYPE('l) pts (j + 1)) (map Some ?b1)
      \<le> SPECT (emb (\<lambda>r. r = map Some ?b2) (lift_acost ((length ?B + 1) *m K)))"
    using wrl_spec[OF _ mn(1,2) d V1(1) M1 f1(2) K(1,2), of 0 b "j + 1"] by (simp add: take_min min.commute)
  have drop_min: "drop (min n (length xs)) xs = drop n xs" for xs :: "'a list" and n
    by (cases "n \<le> length xs") (simp_all add: min_def)
  have dz: "drop (min c1 (min c2 ?n)) (take (min c2 ?n) pts) = drop c1 (take c2 pts)"
    using drop_min[of c1 "take c2 pts"] by (simp add: take_min min.commute)
  have L3: "wfor TYPE('l) (min c1 (min c2 ?n)) (min c2 ?n) (wrb TYPE('l) pts (j + 2)) (map Some ?b2)
      \<le> SPECT (emb (\<lambda>r. r = map Some ?b3) (lift_acost ((length ?Z + 1) *m K)))"
  proof -
    have cnt: "min c2 ?n - min c1 (min c2 ?n) = length ?Z" by (simp add: min_def)
    have lm: "min c1 (min c2 ?n) \<le> min c2 ?n" by (rule min.cobounded2)
    show ?thesis using wrl_spec[OF lm mn(1,2) d V1(2) M2 f1(3) K(1,2), of "j + 2", unfolded dz cnt] .
  qed
  have val: "?b3 = dist_fw j (cut3 (cutab (out, pts, a, b, c1, c2))) bk"
    unfolding cut3_cutab dist_fw3 ..
  have cnt: "sum_list (map length (cut3 (cutab (out, pts, a, b, c1, c2)))) = length ?A + length ?B + length ?Z"
    unfolding cut3_cutab by simp
  show ?thesis
    unfolding wcutb_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF dlen_K], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF L1], hypsubst)
     apply (rule spec_assertK[OF ac])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF L2], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF L3], hypsubst)
     apply (rule spec_bindK[OF wforget_K])
     apply (rule spec_retK[where n = 0])
     apply (simp only: val)
    unfolding cnt by simp
qed

subsection \<open>All cuts into the buckets\<close>

lemma rgood_cutab:
  assumes "rgood P (cutab z)"
  shows "distinct (map snd (fst (snd z)))" "\<forall>x\<in>set (fst (snd z)). snd x \<in> P"
proof -
  obtain out pts a b c1 c2 where z: "z = (out, pts, a, b, c1, c2)" by (cases z) auto
  have h: "snd (hrec t) = snd t" for t :: "nat \<times> nat" by (cases t) (simp add: hrec_def)
  show "distinct (map snd (fst (snd z)))" "\<forall>x\<in>set (fst (snd z)). snd x \<in> P"
    using assms unfolding z cutab_def rgood_def
    by (auto simp: h comp_def image_image)
qed

lemma len_cut3: "length (concat (map cut3 zs)) = 3 * length zs"
  by (induction zs) (simp_all add: cut3_def)

lemma dist_fw_len_le:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" "\<forall>v<length bk. bk ! v = []"
  shows "\<forall>u<length (dist_fw 0 Ls bk). length (dist_fw 0 Ls bk ! u) \<le> length Ls"
proof (intro allI impI)
  fix u assume "u < length (dist_fw 0 Ls bk)"
  then have u: "u < length bk" by simp
  have "length (filter (\<lambda>i. u \<in> set (Ls ! i)) [0..<length Ls]) \<le> length Ls"
    using length_filter_le[of _ "[0..<length Ls]"] by simp
  then show "length (dist_fw 0 Ls bk ! u) \<le> length Ls" using dist_fw_nth[OF assms(1) u, of 0] assms(2) u by simp
qed

lemma wdmb_spec:
  assumes c: "c < length cs" "cs ! c \<noteq> None" and d: "distinct (map snd (fst (snd (the (cs ! c)))))"
    and V: "\<forall>x\<in>set (fst (snd (the (cs ! c)))). snd x < length bk" and M: "\<forall>u<length bk. length (bk ! u) \<le> M"
    and f: "M + M + 5 < max_snat LENGTH('l::len2)" "length (fst (snd (the (cs ! c)))) < max_snat LENGTH('l)"
      "3 * c + 3 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "blk_wm \<le> K" "cost ''add'' 1 \<le> K"
      "mop_array_nth_cost \<le> K" "cost ''mul'' 1 \<le> K"
  shows "wdmb TYPE('l) c (cs, map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = (cs[c := None], map Some (dist_fw (3 * c) (cut3 (cutab (the (cs ! c)))) bk)))
      (lift_acost ((sum_list (map length (cut3 (cutab (the (cs ! c))))) + 11) *m K)))"
proof -
  obtain out pts a b c1 c2 where z: "the (cs ! c) = (out, pts, a, b, c1, c2)" by (cases "the (cs ! c)") auto
  have d': "distinct (map snd pts)" "\<forall>x\<in>set pts. snd x < length bk" "length pts < max_snat LENGTH('l)"
    using d V f(2) z by simp_all
  have f3: "3 * c + 2 < max_snat LENGTH('l)" using f(3) by linarith
  have ac: "3 * c < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l)" using f(3) by linarith
  note CU = wcutb_spec[OF d'(1,2) M f(1) d'(3) f3 K(1-4), of out a b c1 c2]
  have X: "mop_oarray_extract cs c \<le> SPECT (emb (\<lambda>r. r = ((out, pts, a, b, c1, c2), cs[c := None])) (lift_acost (1 *m K)))"
    using spec_oneK[OF extract_spec[OF c] K(5)] z by simp
  show ?thesis
    unfolding wdmb_def prod.case z
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X])
     apply (simp only: prod.case)
     apply hypsubst
     apply (rule spec_assertK[OF ac])
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF CU], hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (rule refl)
    by simp
qed

lemma wdmk_spec:
  assumes k: "k \<le> length cs" and S: "\<forall>q<k. cs ! q \<noteq> None" and Nn: "\<forall>q. k \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None"
    and G: "\<forall>z \<in> set (czs k cs). rgood P z" and PN: "P \<subseteq> {..<length bk}" and e: "\<forall>v<length bk. bk ! v = []"
    and f: "6 * k + 5 < max_snat LENGTH('l::len2)" "\<forall>q<k. length (fst (snd (the (cs ! q)))) < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "blk_wm \<le> K" "cost ''add'' 1 \<le> K"
      "mop_array_nth_cost \<le> K" "cost ''mul'' 1 \<le> K" "wfR2 K"
  shows "wdmk TYPE('l) k cs (map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = map Some (dist_mk 0 (concat (map cut3 (czs k cs))) bk))
      (lift_acost ((sum_list (map length (concat (map cut3 (czs k cs)))) + 12 * k + 1) *m K)))"
proof -
  let ?L = "\<lambda>c. concat (map cut3 (czs c cs))"
  let ?I = "\<lambda>c x. x = (replicate c None @ drop c cs, map Some (dist_fw 0 (?L c) bk))"
  let ?n = "\<lambda>c. sum_list (map length (cut3 (cutab (the (cs ! c))))) + 12"
  have kl: "k < max_snat LENGTH('l)" using f(1) by simp
  have Ls: "\<forall>l \<in> set (?L c). distinct l \<and> set l \<subseteq> {..<length bk}" if "c \<le> k" for c
  proof -
    have sub: "set (take c cs) \<subseteq> set (take k cs)"
      by (rule set_take_subset_set_take[OF that])
    have "\<forall>z \<in> set (czs c cs). rgood P z" using G sub by auto
    then have "\<forall>l \<in> set (?L c). distinct l \<and> set l \<subseteq> P"
      by (auto dest!: cut3_good(1))
    then show ?thesis using PN by blast
  qed
  have W: "wfor TYPE('l) 0 k (wdmb TYPE('l)) (cs, map Some bk)
      \<le> SPECT (emb (?I k) (lift_acost ((sum_list (map ?n [0..<k]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le kl, where I = "?I" and C = "\<lambda>c. (?n c - 1) *m K"])
    show "?I 0 (cs, map Some bk)" by simp
    show "wfR2 ((?n c - 1) *m K)" for c using K(7) by (rule wfR2_costmult)
    show "(?n c - 1) *m K + for_it_cost \<le> ?n c *m K" for c
    proof -
      have i: "for_it_cost \<le> K"
        by (rule acost_le_trans_nat[OF _ K(1)], rule acost_le_add_left_trans, rule acost_le_refl)
      have "(?n c - 1) *m K + for_it_cost \<le> (?n c - 1) *m K + 1 *m K"
        by (intro acost_add_mono_nat acost_le_refl) (simp add: costmult_one i)
      also have "\<dots> = (?n c - 1 + 1) *m K" by (rule costmult_add_left[symmetric])
      also have "\<dots> = ?n c *m K" by (simp add: add.commute)
      finally show ?thesis .
    qed
    show "for_exit_cost \<le> K" by (rule K(2))
  next
    fix c x assume c: "0 \<le> c" "c < k" and x: "?I c x"
    have cl: "c < length cs" using c k by simp
    have sc: "cs ! c \<noteq> None" using S c by simp
    note R = rnone_step[OF cl]
    have tk: "take (Suc c) cs = take c cs @ [cs ! c]" using cl by (simp add: take_Suc_conv_app_nth)
    have idx: "c < length (take k cs)" using c k by simp
    have mem: "cs ! c \<in> set (take k cs)" using nth_mem[OF idx] c by simp
    have g: "rgood P (cutab (the (cs ! c)))" using G mem by auto
    note gc = rgood_cutab[OF g]
    have V: "\<forall>x\<in>set (fst (snd (the (cs ! c)))). snd x < length (dist_fw 0 (?L c) bk)" using gc(2) PN by auto
    have lc: "length (?L c) = 3 * c"
      by (simp only: len_cut3 length_map length_take min.absorb2[OF less_imp_le[OF cl]])
    have M: "\<forall>u<length (dist_fw 0 (?L c) bk). length (dist_fw 0 (?L c) bk ! u) \<le> 3 * c"
      by (rule dist_fw_len_le[OF Ls[OF less_imp_le[OF c(2)]] e, unfolded lc])
    have f1: "3 * c + 3 * c + 5 < max_snat LENGTH('l)" "3 * c + 3 < max_snat LENGTH('l)" using f(1) c by linarith+
    have W1: "wdmb TYPE('l) c (replicate c None @ drop c cs, map Some (dist_fw 0 (?L c) bk)) \<le> SPECT (emb
      (\<lambda>r. r = ((replicate c None @ drop c cs)[c := None],
        map Some (dist_fw (3 * c) (cut3 (cutab (the (cs ! c)))) (dist_fw 0 (?L c) bk))))
      (lift_acost ((sum_list (map length (cut3 (cutab (the (cs ! c))))) + 11) *m K)))"
      using wdmb_spec[of c "replicate c None @ drop c cs", unfolded R(1,2), OF cl sc gc(1) V M f1(1) f(2)[rule_format, OF c(2)] f1(2) K(1-6)] .
    have v: "dist_fw (3 * c) (cut3 (cutab (the (cs ! c)))) (dist_fw 0 (?L c) bk) = dist_fw 0 (?L (Suc c)) bk"
      unfolding tk by (simp only: map_append list.map concat_append concat.simps append_Nil dist_fw_append dist_fw.simps(1) lc add_0 comp_apply)
    have n_eq: "?n c - 1 = sum_list (map length (cut3 (cutab (the (cs ! c))))) + 11"
      by (simp add: add.commute)
    show "wdmb TYPE('l) c x \<le> SPECT (emb (?I (Suc c)) (lift_acost ((?n c - 1) *m K)))"
      unfolding x n_eq by (rule spec_postK[OF W1]) (simp only: R(3) v)
  qed
  have sumn: "sum_list (map ?n [0..<k]) = sum_list (map length (?L k)) + 12 * k"
  proof -
    have "sum_list (map ?n [0..<k]) = sum_list (map (\<lambda>c. sum_list (map length (cut3 (cutab (the (cs ! c)))))) [0..<k]) + 12 * k"
      by (simp add: sum_list_addf sum_list_triv)
    also have "sum_list (map (\<lambda>c. sum_list (map length (cut3 (cutab (the (cs ! c)))))) [0..<k]) = sum_list (map length (?L k))"
    proof -
      have n: "map (\<lambda>c. cutab (the (cs ! c))) [0..<k] = czs k cs"
        by (rule nth_equalityI) (use k in simp_all)
      have S: "sum_list (map length (concat ls)) = sum_list (map (\<lambda>l. sum_list (map length l)) ls)"
        for ls :: "nat list list list" by (induction ls) simp_all
      show ?thesis unfolding S n[symmetric] by (simp add: comp_def)
    qed
    finally show ?thesis .
  qed
  have fr: "set (replicate k None @ drop k cs) \<subseteq> {None}"
    using Nn k by (auto simp: in_set_conv_nth nth_drop)
  have mk: "dist_fw 0 (?L k) bk = dist_mk 0 (?L k) bk" by (rule dist_fw_mk[OF Ls[OF order_refl] e])
  show ?thesis
    unfolding wdmk_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF W])
     apply hypsubst
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF fr]])
     apply (rule spec_retK[where n = 0])
     apply (simp only: mk)
    unfolding sumn by simp
qed

subsection \<open>The sorted lists and the emptied buckets\<close>

lemma wdoj_spec:
  assumes q: "q < length l" and v: "l ! q < length out"
    and f: "length (out ! (l ! q)) + length (out ! (l ! q)) + 1 < max_snat LENGTH('l::len2)"
  shows "wdoj TYPE('l) l v q (map Some out)
    \<le> SPECT (emb (\<lambda>r. r = map Some (out[l ! q := out ! (l ! q) @ [v]])) (lift_acost blk_rb))"
  unfolding wdoj_def blk_rb_def
  apply (rule spec_bind[OF stack_nth_spec[OF q]])
  apply hypsubst
  apply (rule spec_bind[OF wbpush_spec[OF v f], where C = 0, simplified])
  by (simp add: Bucket_W.ret_spec)

lemma wdoj_loop:
  assumes d: "distinct l" "set l \<subseteq> {..<length out}" and n: "length l < max_snat LENGTH('l::len2)"
    and M: "\<forall>u<length out. length (out ! u) \<le> M" and f: "M + M + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K"
  shows "wfor TYPE('l) 0 (length l) (wdoj TYPE('l) l v) (map Some out)
    \<le> SPECT (emb (\<lambda>r. r = map Some (bpush v l out)) (lift_acost ((length l + 1) *m K)))"
proof -
  let ?I = "\<lambda>i s. s = map Some (bpush v (take i l) out)"
  have W: "wfor TYPE('l) 0 (length l) (wdoj TYPE('l) l v) (map Some out)
      \<le> SPECT (emb (?I (length l)) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<length l]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le n, where I = "?I" and C = "\<lambda>_. blk_rb"])
    show "?I 0 (map Some out)" by (simp add: bpush_def)
    show "wfR2 blk_rb" by (rule wfR2_blk_rb)
    show "blk_rb + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by simp_all
  next
    fix i s assume i: "0 \<le> i" "i < length l" and s: "?I i s"
    have dt: "distinct (take i l)" "set (take i l) \<subseteq> {..<length out}"
      using d(1) apply simp
      by (rule subset_trans[OF set_take_subset d(2)])
    have ni: "l ! i \<notin> set (take i l)" using d(1) i by (simp add: in_set_conv_nth nth_eq_iff_index_eq)
    have li: "l ! i < length out" using d(2) nth_mem[OF i(2)] by auto
    have e: "bpush v (take i l) out ! (l ! i) = out ! (l ! i)" using bpush_nth[OF dt li] ni by simp
    have ff: "length (bpush v (take i l) out ! (l ! i)) + length (bpush v (take i l) out ! (l ! i)) + 1 < max_snat LENGTH('l)"
      using M[rule_format, OF li] f unfolding e by linarith
    have tk: "take (Suc i) l = take i l @ [l ! i]" using i by (simp add: take_Suc_conv_app_nth)
    show "wdoj TYPE('l) l v i s \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_rb))"
      unfolding s by (rule spec_postK[OF wdoj_spec[OF i(2) _ ff]]) (simp_all add: li tk bpush_snoc)
  qed
  show ?thesis using W by (simp add: sum_list_triv)
qed

lemma wdob_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length bk" and d: "distinct (bk ! (Ps ! i))" "set (bk ! (Ps ! i)) \<subseteq> {..<length out}"
    and n: "length (bk ! (Ps ! i)) < max_snat LENGTH('l::len2)"
    and M: "\<forall>u<length out. length (out ! u) \<le> M" and f: "M + M + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "mop_array_nth_cost \<le> K" "mop_array_upd_cost \<le> K"
  shows "wdob TYPE('l) Ps i (map Some bk, map Some out)
    \<le> SPECT (emb (\<lambda>r. r = (map Some bk, map Some (oput (Ps ! i) (bk ! (Ps ! i)) out)))
      (lift_acost ((length (bk ! (Ps ! i)) + 4) *m K)))"
proof -
  have vl: "Ps ! i < length (map Some bk)" "map Some bk ! (Ps ! i) \<noteq> None" using v by simp_all
  note L = wdoj_loop[OF d n M f K(1,2), of "Ps ! i"]
  show ?thesis
    unfolding wdob_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i K(3)]], hypsubst)
     apply (rule spec_bindK[OF extract_K[OF vl K(3)]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF dlen_K])
     apply (simp only: option.sel nth_map[OF v])
     apply hypsubst
     apply (rule spec_bindK[OF L], hypsubst)
     apply (rule spec_bindK[OF upd_K], use v in simp, use v in simp, rule K(4), hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (simp only: some_back[OF v] oput_bpush)
    by simp
qed

lemma wdist_spec:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and m: "m3 < max_snat LENGTH('l)"
    and V: "\<forall>v\<in>set Ps. v < length bk \<and> distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<m3} \<and> length (bk ! v) < max_snat LENGTH('l)"
    and f: "np + np + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "mop_array_nth_cost \<le> K" "mop_array_upd_cost \<le> K"
      "cost'_narray_new 0 \<le> K" "blk_on + for_it_cost \<le> K" "cost'_narray_new 1 \<le> K" "wfR2 K"
  shows "wdist TYPE('l) Ps np m3 (map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = (map Some (dout_fw Ps bk (replicate m3 [])), map Some (fold (\<lambda>v a. a[v := []]) Ps bk)))
      (lift_acost ((2 * m3 + sum_list (map (\<lambda>v. length (bk ! v)) Ps) + 10 * length Ps + 4) *m K)))"
proof -
  have it: "n *m K + for_it_cost \<le> Suc n *m K" for n
  proof -
    have i: "for_it_cost \<le> K"
      by (rule acost_le_trans_nat[OF _ K(1)], rule acost_le_add_left_trans, rule acost_le_refl)
    have "n *m K + for_it_cost \<le> n *m K + 1 *m K"
      by (intro acost_add_mono_nat acost_le_refl) (simp add: costmult_one i)
    also have "\<dots> = (n + 1) *m K" by (rule costmult_add_left[symmetric])
    finally show ?thesis by simp
  qed
  let ?o = "replicate m3 [] :: nat list list"
  let ?I = "\<lambda>i x. x = (map Some bk, map Some (dout_fw (take i Ps) bk ?o))"
  let ?n = "\<lambda>i. length (bk ! (Ps ! i)) + 5"
  have W1: "wfor TYPE('l) 0 np (wdob TYPE('l) Ps) (map Some bk, map Some ?o)
      \<le> SPECT (emb (?I np) (lift_acost ((sum_list (map ?n [0..<np]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le np(2), where I = "?I" and C = "\<lambda>i. (length (bk ! (Ps ! i)) + 4) *m K"])
    show "?I 0 (map Some bk, map Some ?o)" by (simp add: dout_fw_def)
    show "wfR2 ((length (bk ! (Ps ! i)) + 4) *m K)" for i using K(8) by (rule wfR2_costmult)
    show "(length (bk ! (Ps ! i)) + 4) *m K + for_it_cost \<le> ?n i *m K" for i using it[of "length (bk ! (Ps ! i)) + 4"] by (simp add: add.commute)
    show "for_exit_cost \<le> K" by (rule K(2))
  next
    fix i x assume i: "0 \<le> i" "i < np" and x: "?I i x"
    have il: "i < length Ps" using i np by simp
    have Vi: "Ps ! i < length bk" "distinct (bk ! (Ps ! i))" "set (bk ! (Ps ! i)) \<subseteq> {..<length (dout_fw (take i Ps) bk ?o)}"
      "length (bk ! (Ps ! i)) < max_snat LENGTH('l)" using V il nth_mem[OF il] by auto
    have Vt: "\<forall>v \<in> set (take i Ps). distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length ?o}"
      using V set_take_subset[of i Ps] by auto
    have M: "\<forall>u<length (dout_fw (take i Ps) bk ?o). length (dout_fw (take i Ps) bk ?o ! u) \<le> np"
    proof (intro allI impI)
      fix u assume "u < length (dout_fw (take i Ps) bk ?o)"
      then have u: "u < length ?o" by simp
      have "length (filter (\<lambda>v. u \<in> set (bk ! v)) (take i Ps)) \<le> np" by (rule order_trans[OF length_filter_le]) (simp add: np(1))
      then show "length (dout_fw (take i Ps) bk ?o ! u) \<le> np" using dout_fw_nth[OF Vt u] u by simp
    qed
    have tk: "take (Suc i) Ps = take i Ps @ [Ps ! i]" using il by (simp add: take_Suc_conv_app_nth)
    show "wdob TYPE('l) Ps i x \<le> SPECT (emb (?I (Suc i)) (lift_acost ((length (bk ! (Ps ! i)) + 4) *m K)))"
      unfolding x by (rule spec_postK[OF wdob_spec[OF il Vi(1,2,3,4) M f K(1-4)]]) (simp add: tk dout_fw_snoc)
  qed
  let ?J = "\<lambda>i (b :: nat list option list \<times> nat). fst b = map Some (fold (\<lambda>v a. a[v := []]) (take i Ps) bk)"
  have W2: "wfor TYPE('l) 0 np (wclb TYPE('l) Ps) (map Some bk, 0)
      \<le> SPECT (emb (?J np) (lift_acost ((sum_list (map (\<lambda>_. 5) [0..<np]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le np(2), where I = "?J" and C = "\<lambda>_. 4 *m K"])
    show "?J 0 (map Some bk, 0)" by simp
    show "wfR2 (4 *m K)" using K(8) by (rule wfR2_costmult)
    show "4 *m K + for_it_cost \<le> 5 *m K" using it[of 4] by simp
    show "for_exit_cost \<le> K" by (rule K(2))
  next
    fix i b assume i: "0 \<le> i" "i < np" and b: "?J i b"
    have il: "i < length Ps" using i np by simp
    have v: "Ps ! i < length (fold (\<lambda>v a. a[v := []]) (take i Ps) bk)" using V il nth_mem[OF il] by simp
    have tk: "take (Suc i) Ps = take i Ps @ [Ps ! i]" using il by (simp add: take_Suc_conv_app_nth)
    obtain b1 b2 where bb: "b = (b1, b2)" by (cases b)
    have b1: "b1 = map Some (fold (\<lambda>v a. a[v := []]) (take i Ps) bk)" using b bb by simp
    show "wclb TYPE('l) Ps i b \<le> SPECT (emb (?J (Suc i)) (lift_acost (4 *m K)))"
      unfolding bb b1 by (rule spec_postK[OF wclb_spec[OF il v K(3,4,5)]]) (simp add: tk)
  qed
  have s1: "sum_list (map ?n [0..<np]) = sum_list (map (\<lambda>v. length (bk ! v)) Ps) + 5 * length Ps"
  proof -
    have "map (\<lambda>i. length (bk ! (Ps ! i))) [0..<np] = map (\<lambda>v. length (bk ! v)) Ps"
      by (rule nth_equalityI) (use np(1) in simp_all)
    then show ?thesis using np(1) by (simp add: sum_list_addf sum_list_triv)
  qed
  show ?thesis
    unfolding wdist_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wonew_spec[OF m K(6,2,7)]], hypsubst)
     apply (rule spec_bindK[OF W1], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF W2])
     apply (simp only: split_paired_all prod.case fst_conv)
     apply hypsubst
     apply (rule spec_retK[where n = 0])
     apply (simp add: np(1))
    unfolding s1 by (simp add: sum_list_triv np(1))
qed

subsection \<open>Places in the node\<close>

lemma trip_nth:
  assumes "c < length xs div 3"
  shows "trip xs ! c = (xs ! (3 * c), xs ! (3 * c + 1), xs ! (3 * c + 2))"
  using assms
proof (induction xs arbitrary: c rule: trip.induct)
  case (1 x y z xs)
  show ?case
  proof (cases c)
    case 0
    then show ?thesis by simp
  next
    case (Suc c')
    have dl: "length (x # y # z # xs) div 3 = Suc (length xs div 3)" by simp
    have h: "c' < length xs div 3" using 1(2) unfolding dl Suc by simp
    have a: "3 * Suc c' = Suc (Suc (Suc (3 * c')))"
      "3 * Suc c' + 1 = Suc (Suc (Suc (3 * c' + 1)))"
      "3 * Suc c' + 2 = Suc (Suc (Suc (3 * c' + 2)))" by simp_all
    show ?thesis unfolding Suc using 1(1)[OF h]
      by (simp only: trip.simps(1) nth_Cons_Suc a(1) add_Suc)
  qed
qed simp_all

definition pK :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "pK sd m c = (if sd then c else m - c)"
definition pA :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "pA sd m c = (if sd then 2 * c else 2 * (m - c))"
definition pZ :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "pZ sd m c = (if sd then 2 * c + 1 else 2 * (m - c) - 1)"
definition pR :: "bool \<Rightarrow> nat \<Rightarrow> nat" where "pR sd m = (if sd then m else 0)"
definition pRo :: "bool \<Rightarrow> nat \<Rightarrow> nat" where "pRo sd m = (if sd then 2 * m else 0)"

lemma pO_lt: "c < m \<Longrightarrow> pA sd m c < 2 * m + 1" "c < m \<Longrightarrow> pZ sd m c < 2 * m + 1" "pRo sd m < 2 * m + 1"
  "c < m \<Longrightarrow> pK sd m c < m + 1" "pR sd m < m + 1"
  by (auto simp: pA_def pZ_def pRo_def pK_def pR_def)

definition blk_sT :: "(char list, nat) acost" where
  "blk_sT = cost ''mul'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost
     + cost ''if'' 1 + mop_array_upd_cost + cost ''mul'' 1 + cost ''add'' 1 + mop_array_upd_cost + cost ''add'' 1
     + mop_array_upd_cost"

definition blk_sF :: "(char list, nat) acost" where
  "blk_sF = cost ''mul'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost
     + cost ''if'' 1 + cost ''sub'' 1 + mop_array_upd_cost + cost ''mul'' 1 + cost ''add'' 1 + mop_array_upd_cost
     + cost ''sub'' 1 + mop_array_upd_cost"

lemma wsnb_spec:
  assumes c: "c < m" and o: "3 * c + 2 < length out" "out ! (3 * c) \<noteq> None" "out ! (3 * c + 1) \<noteq> None"
      "out ! (3 * c + 2) \<noteq> None"
    and k: "pK sd m c < length ks" "ks ! pK sd m c = None"
    and s: "pA sd m c < length os" "os ! pA sd m c = None" "pZ sd m c < length os" "os ! pZ sd m c = None"
    and f: "3 * c + 2 < max_snat LENGTH('l::len2)" "2 * m + 1 < max_snat LENGTH('l)"
  shows "wsnb TYPE('l) sd m d c (out, ks, os) \<le> SPECT (emb (\<lambda>r. r =
      (out[3 * c := None, 3 * c + 1 := None, 3 * c + 2 := None],
       ks[pK sd m c := Some (the (out ! (3 * c + 1)), d)],
       os[pA sd m c := Some (Suc (pK sd m c), the (out ! (3 * c))), pZ sd m c := Some (0, the (out ! (3 * c + 2)))]))
      (lift_acost (if sd then blk_sT else blk_sF)))"
proof (cases sd)
  case True
  have e: "sd = True" using True by simp
  show ?thesis
    unfolding e wsnb_def prod.case SPECc2_def mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      pK_def pA_def pZ_def if_True
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using c o k s f unfolding e pK_def pA_def pZ_def if_True
    apply (simp_all add: nth_list_update)
    apply ((rule emb_leI, (auto simp: nth_list_update; fail),
      (unfold blk_sT_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (linarith; fail))+
    done
next
  case False
  have e: "sd = False" using False by simp
  have ne: "2 * (m - c) - 1 \<noteq> 2 * (m - c)" using c by simp
  show ?thesis
    unfolding e wsnb_def prod.case SPECc2_def mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      pK_def pA_def pZ_def if_False
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using c o k s f ne unfolding e pK_def pA_def pZ_def if_False
    apply (simp_all add: nth_list_update)
    apply ((rule emb_leI, (auto simp: nth_list_update; fail),
        (unfold blk_sF_def lift_acost_propagate lift_acost_cost)?, sc_solve,
        (simp add: sym_cost_simps lift_acost_zero)?) | (linarith; fail))+
    done
qed

lemma wfR2_blk_s: "wfR2 blk_sT" "wfR2 blk_sF" unfolding blk_sT_def blk_sF_def by simp_all

lemma rnone3:
  assumes "3 * c + 2 < length cs"
  shows "(replicate (3 * c) None @ drop (3 * c) cs)[3 * c := None, 3 * c + 1 := None, 3 * c + 2 := None]
    = replicate (3 * Suc c) None @ drop (3 * Suc c) cs"
proof -
  have a: "3 * c < length cs" "Suc (3 * c) < length cs" "Suc (Suc (3 * c)) < length cs" using assms by simp_all
  have r: "3 * c + 1 = Suc (3 * c)" "3 * c + 2 = Suc (Suc (3 * c))" "3 * Suc c = Suc (Suc (Suc (3 * c)))" by simp_all
  show ?thesis by (simp only: r rnone_step(3)[OF a(1)] rnone_step(3)[OF a(2)] rnone_step(3)[OF a(3)])
qed

subsection \<open>Filtering the remainder and releasing unused cuts\<close>

definition blk_bf :: "(char list, nat) acost" where
  "blk_bf = mop_array_nth_cost + mop_array_nth_cost + cost ''if'' 1 + dpush_acost"

lemma wfR2_blk_bf: "wfR2 blk_bf"
  unfolding blk_bf_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wbfb_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length a"
    and f: "length acc + length acc + 1 < max_snat LENGTH('l::len2)"
  shows "wbfb TYPE('l) Ps a i acc \<le> SPECT (emb
    (\<lambda>r. r = (if a ! (Ps ! i) then acc @ [Ps ! i] else acc)) (lift_acost blk_bf))"
  unfolding wbfb_def mop_array_nth_def mop_list_get_def mop_dpush_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail),
      (unfold blk_bf_def dpush_acost_def Kdyn_def costmult_add_distrib
        costmult_cost lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
    | (use i v f in simp; fail))+
  done

lemma wbfilt_spec:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length a"
    and f: "np + np + 1 < max_snat LENGTH('l)"
    and K: "blk_bf + for_it_cost \<le> K" "for_exit_cost \<le> K" "cost'_narray_new 0 \<le> K"
  shows "wbfilt TYPE('l) Ps np a \<le> SPECT (emb
    (\<lambda>r. r = filter ((!) a) Ps) (lift_acost ((np + 2) *m K)))"
proof -
  let ?I = "\<lambda>i acc. acc = filter ((!) a) (take i Ps)"
  have W: "wfor TYPE('l) 0 np (wbfb TYPE('l) Ps a) [] \<le> SPECT
     (emb (?I np) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<np]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le np(2), where I = "?I" and C = "\<lambda>_. blk_bf"])
    show "?I 0 []" by simp
    show "wfR2 blk_bf" by (rule wfR2_blk_bf)
    show "blk_bf + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by (simp_all add: costmult_one)
  next
    fix i acc assume i: "0 \<le> i" "i < np" and I: "?I i acc"
    have il: "i < length Ps" using i np by simp
    have "length acc \<le> length (take i Ps)" using I length_filter_le[of "(!) a" "take i Ps"] by simp
    then have l: "length acc \<le> np" using np(1) by simp
    have ff: "length acc + length acc + 1 < max_snat LENGTH('l)" using l f by linarith
    have v: "Ps ! i < length a" using V il by simp
    have fe: "filter ((!) a) (take (Suc i) Ps) = (if a ! (Ps ! i) then acc @ [Ps ! i] else acc)"
      using I il by (simp add: take_Suc_conv_app_nth)
    show "wbfb TYPE('l) Ps a i acc \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_bf))"
      unfolding fe by (rule wbfb_spec[OF il v ff])
  qed
  have W': "wfor TYPE('l) 0 np (wbfb TYPE('l) Ps a) [] \<le> SPECT
    (emb (\<lambda>r. r = filter ((!) a) Ps) (lift_acost ((np + 1) *m K)))"
    using W np(1) by (simp add: sum_list_triv)
  show ?thesis unfolding wbfilt_def
    using spec_bindK[OF dempty_K[OF K(3)], where b = "np + 1"] W' by simp
qed

lemma wenode_spec:
  assumes "cost'_narray_new 0 \<le> K"
  shows "wenode TYPE('l::len2) \<le> SPECT
    (emb (\<lambda>r. r = ([], 1, 0, [], 0, 0)) (lift_acost (2 *m K)))"
proof -
  have A: "mop_oarray_new 0 \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m K)))"
    using spec_oneK[OF oarray_new_spec[of 0] assms] by simp
  show ?thesis unfolding wenode_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_retK[where n = 0], rule refl)
    by simp
qed

subsection \<open>The side node and its total cost\<close>

lemma dout_fw_out:
  assumes "\<forall>v\<in>set Ps. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<m}"
  shows "dout_fw Ps bk (replicate m []) = dist_out bk Ps (replicate m [])"
proof (rule nth_equalityI)
  note O = dist_out_spec[of Ps bk "replicate m []", simplified, OF assms]
  show "length (dout_fw Ps bk (replicate m [])) = length (dist_out bk Ps (replicate m []))"
    using O by simp
  fix i assume "i < length (dout_fw Ps bk (replicate m []))"
  then have i: "i < m" by simp
  note D = dout_fw_nth[of Ps bk "replicate m []" i, simplified, OF assms i]
  show "dout_fw Ps bk (replicate m []) ! i = dist_out bk Ps (replicate m []) ! i"
    using D O i by simp
qed

definition wmkb :: "nat list \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (bool list, ecost) nrest" where
  "wmkb Ps x i a = doN { v \<leftarrow> mop_array_nth Ps i; mop_array_upd a v x }"

definition wmark :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool list \<Rightarrow> (bool list, ecost) nrest" where
  "wmark TY Ps np x a = wfor TY 0 np (wmkb Ps x) a"

sepref_register wmkb "wmark TYPE('l::len2)"
sepref_def wmkb_impl is "uncurry3 wmkb"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding wmkb_def
  by sepref

sepref_def wmark_impl is "uncurry3 (PR_CONST (wmark TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wmark_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition blk_mk :: "(char list, nat) acost" where "blk_mk = mop_array_nth_cost + mop_array_upd_cost"

lemma wfR2_blk_mk: "wfR2 blk_mk" unfolding blk_mk_def by simp

lemma wmkb_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length a"
  shows "wmkb Ps x i a \<le> SPECT (emb (\<lambda>r. r = a[Ps ! i := x]) (lift_acost blk_mk))"
  unfolding wmkb_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_mk_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use i v in simp; fail))+
  done

lemma fold_set_len: "length (fold (\<lambda>v a. a[v := x]) xs ua) = length ua"
  by (induction xs arbitrary: ua) simp_all

lemma wmark_simr:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length ua"
    and K: "blk_mk + for_it_cost \<le> 3 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (step (3 * length Ps + 1) (fold (\<lambda>v a. a[v := x]) Ps ua)) (wmark TYPE('l) Ps np x ua)"
proof -
  let ?f = "\<lambda>v a. a[v := x]"
  have e: "simr (=) K (step (3 * length Ps + 1) (fold ?f Ps ua)) (wmark TYPE('l) Ps np x ua)
      \<longleftrightarrow> simr (=) K (tfoldl 3 ?f Ps ua) (wmark TYPE('l) Ps np x ua)"
    by (rule simr_cong) (simp_all add: tfoldl_parts)
  have T: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 3 ?f Ps ua) (wfor TYPE('l) 0 (length Ps) (wmkb Ps x) ua)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length Ps < max_snat LENGTH('l)" using np by simp
    show "ua = ua" "True" by simp_all
    show "wfR2 blk_mk" by (rule wfR2_blk_mk)
    show "blk_mk + for_it_cost \<le> 3 *m K" "for_exit_cost \<le> 1 *m K" by (rule K(1), rule K(2))
  next
    fix i t assume i: "i < length Ps" and t: "t = fold ?f (take i Ps) ua"
    have v: "Ps ! i < length t" using V i t fold_set_len[of x "take i Ps" ua] by simp
    show "wmkb Ps x i t \<le> SPECT (emb (\<lambda>t'. t' = ?f (Ps ! i) (fold ?f (take i Ps) ua) \<and> True) (lift_acost blk_mk))"
      using wmkb_spec[OF i v, of x] t by simp
  qed
  show ?thesis unfolding e unfolding wmark_def np(1) by (rule simr_rel[OF T]) simp
qed

definition Kshape0 :: "(char list, nat) acost" where
  "Kshape0 = (blk_rb + for_it_cost) + (for_exit_cost + (blk_wm + (cost ''add'' 1 + (mop_array_nth_cost +
    (cost ''mul'' 1 + (mop_array_upd_cost + (cost'_narray_new 0 + ((blk_on + for_it_cost) +
    (cost'_narray_new 1 + ((blk_sT + for_it_cost) + ((blk_sF + for_it_cost) + (cost ''if'' 1 +
    (blk_dz + ((blk_bf + for_it_cost) + ((mop_array_nth_cost + for_it_cost) +
    ((blk_sb + for_it_cost) + ((blk_mk + for_it_cost) + (cost ''icmp_eq'' 1 + cost ''or'' 1))))))))))))))))))"

lemma Kshape0_parts:
  "blk_rb + for_it_cost \<le> Kshape0" "for_exit_cost \<le> Kshape0" "blk_wm \<le> Kshape0"
  "cost ''add'' 1 \<le> Kshape0" "mop_array_nth_cost \<le> Kshape0" "cost ''mul'' 1 \<le> Kshape0"
  "mop_array_upd_cost \<le> Kshape0" "cost'_narray_new 0 \<le> Kshape0" "blk_on + for_it_cost \<le> Kshape0"
  "cost'_narray_new 1 \<le> Kshape0" "blk_sT + for_it_cost \<le> Kshape0" "blk_sF + for_it_cost \<le> Kshape0"
  "cost ''if'' 1 \<le> Kshape0" "blk_dz \<le> Kshape0" "blk_bf + for_it_cost \<le> Kshape0"
  "mop_array_nth_cost + for_it_cost \<le> Kshape0" "blk_sb + for_it_cost \<le> Kshape0"
  "blk_mk + for_it_cost \<le> Kshape0" "cost ''icmp_eq'' 1 \<le> Kshape0" "cost ''or'' 1 \<le> Kshape0"
  unfolding Kshape0_def by kh_le+

lemma wfR2_Kshape0: "wfR2 Kshape0"
  unfolding Kshape0_def blk_wm_def blk_dz_def blk_sb_def blk_mk_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_blk_rb wfR2_blk_on wfR2_blk_s wfR2_blk_bf for_it_cost_def)

end
