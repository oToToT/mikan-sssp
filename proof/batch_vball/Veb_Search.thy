section \<open>Ball search with an abstract minimum queue\<close>
theory Veb_Search
  imports Aligned_Guard_W
begin

text \<open>The queue exposes a multiset and a count of all insertions
  since the previous reset. Its representation can therefore use an
  append-only record array. Removing a record leaves the count alone.
  We never assume that vertices with equal distances come out in the
  same order as in the reference heap.\<close>

type_synonym 'q vsread = "'q \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> (bool \<times> int \<times> nat,ecost) nrest"
type_synonym vqentry = "nat \<times> nat"
type_synonym 'q vqins = "vqentry \<Rightarrow> 'q \<Rightarrow> ('q,ecost) nrest"
type_synonym 'q vqpop = "'q \<Rightarrow> (vqentry \<times> 'q,ecost) nrest"
type_synonym 'q vqtest = "'q \<Rightarrow> (bool,ecost) nrest"
type_synonym 'q vqreset = "'q \<Rightarrow> ('q,ecost) nrest"
type_synonym 'q vsrx = "int list \<times> nat list \<times> 'q"
type_synonym 'q vss = "int list \<times> nat list \<times> 'q \<times> vqentry list \<times> nat \<times> bool \<times> nat"
type_synonym 'q vsr = "int list \<times> nat list \<times> 'q \<times> vqentry list \<times> bool \<times> nat"

definition vsrelax :: "'l::len2 itself \<Rightarrow> 'q vsread \<Rightarrow> 'q vqins \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'q vsrx \<Rightarrow> ('q vsrx,ecost) nrest" where
  "vsrelax T rg ins to eid cst ua cap t a e s = (case s of (lab,seen,q) \<Rightarrow> doN {
     (g,nk,u) \<leftarrow> rg q to eid cst ua cap t a e lab seen;
     MIf g (doN {
       lab \<leftarrow> mop_array_upd lab u nk;
       seen \<leftarrow> mop_array_upd seen u t;
       ASSERT (0 \<le> nk);
       kn \<leftarrow> wnat nk;
       q \<leftarrow> ins (kn,u) q;
       RETURN (lab,seen,q) }) (RETURN (lab,seen,q)) })"

definition vssettle :: "'l::len2 itself \<Rightarrow> 'q vsread \<Rightarrow> 'q vqins \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'q vss \<Rightarrow> ('q vss,ecost) nrest" where
  "vssettle T rg ins st to eid cst ua cap t a v mv s = (case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow> doN {
     i \<leftarrow> mop_array_nth st v;
     ASSERT (v+1 < max_snat LENGTH('l));
     v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
     j \<leftarrow> mop_array_nth st v1;
     (lab,seen,q) \<leftarrow> wfor T i j (vsrelax T rg ins to eid cst ua cap t a) (lab,seen,q);
     ASSERT (length pts + length pts + 1 < max_snat LENGTH('l));
     pts \<leftarrow> mop_dpush pts (a,v);
     bud \<leftarrow> SPECc2 ''sub'' (-) bud mv;
     RETURN (lab,seen,q,pts,bud,stop,ik) })"

definition vsprocess :: "'l::len2 itself \<Rightarrow> 'q vsread \<Rightarrow> 'q vqins \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'q vss \<Rightarrow> ('q vss,ecost) nrest" where
  "vsprocess T rg ins st to eid cst ua mass cap t a v s = (case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow> doN {
     ai \<leftarrow> Word_Operations.wint a;
     lv \<leftarrow> mop_array_nth lab v;
     fresh \<leftarrow> SPECc2 ''icmp_eq'' (=) ai lv;
     MIf fresh (doN {
       mv \<leftarrow> mop_array_nth mass v;
       short \<leftarrow> SPECc2 ''icmp_slt'' (<) bud mv;
       MIf short (RETURN (lab,seen,q,pts,bud,True,a))
         (vssettle T rg ins st to eid cst ua cap t a v mv (lab,seen,q,pts,bud,stop,ik)) })
       (RETURN (lab,seen,q,pts,bud,stop,ik)) })"

definition vsstep :: "'l::len2 itself \<Rightarrow> 'q vsread \<Rightarrow> 'q vqins \<Rightarrow> 'q vqpop \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> 'q vss \<Rightarrow> ('q vss,ecost) nrest" where
  "vsstep T rg ins takeq st to eid cst ua mass cap t s = (case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow> doN {
     ((a,v),q) \<leftarrow> takeq q;
     vsprocess T rg ins st to eid cst ua mass cap t a v (lab,seen,q,pts,bud,stop,ik) })"

definition vslive :: "'q vqtest \<Rightarrow> 'q vss \<Rightarrow> (bool,ecost) nrest" where
  "vslive liveq s = (case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow> MIf stop (RETURN False) (liveq q))"

definition vsball :: "'l::len2 itself \<Rightarrow> 'q vsread \<Rightarrow> 'q vqins \<Rightarrow> 'q vqpop \<Rightarrow> 'q vqtest \<Rightarrow> 'q vqreset \<Rightarrow>
    nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> 'q \<Rightarrow> ('q vsr,ecost) nrest" where
  "vsball T rg ins takeq liveq clearq st to eid cst ua mass cap t c b lab seen q = doN {
     lab \<leftarrow> mop_array_upd lab c 0;
     seen \<leftarrow> mop_array_upd seen c t;
     q \<leftarrow> ins (0,c) q;
     pts \<leftarrow> mop_dempty (wpair_assn T) T;
     (lab,seen,q,pts,bud,stop,ik) \<leftarrow> monadic_WHILEIT (\<lambda>_. True)
       (vslive liveq) (vsstep T rg ins takeq st to eid cst ua mass cap t) (lab,seen,q,pts,b,False,0);
     q \<leftarrow> clearq q;
     RETURN (lab,seen,q,pts,stop,ik) }"

definition Kvs :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kvs Kq = Kq + 22 *m Kq + mop_array_upd_cost + mop_array_nth_cost + dpush_acost +
     cost'_narray_new 0 + cost ''icmp_eq'' 1 + cost ''icmp_slt'' 1 + cost ''if'' 1 +
     cost ''call'' 1 + cost ''add'' 1 + cost ''sub'' 1 + for_it_cost + for_exit_cost"

lemma wfR2_Kvs: "wfR2 Kq \<Longrightarrow> wfR2 (Kvs Kq)"
  unfolding Kvs_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma Kvs_ops:
  "Kq \<le> Kvs Kq" "22 *m Kq \<le> Kvs Kq" "mop_array_upd_cost \<le> Kvs Kq"
  "mop_array_nth_cost \<le> Kvs Kq" "dpush_acost \<le> Kvs Kq" "cost'_narray_new 0 \<le> Kvs Kq"
  "cost ''icmp_eq'' 1 \<le> Kvs Kq" "cost ''icmp_slt'' 1 \<le> Kvs Kq" "cost ''if'' 1 \<le> Kvs Kq"
  "cost ''call'' 1 \<le> Kvs Kq" "cost ''add'' 1 \<le> Kvs Kq" "cost ''sub'' 1 \<le> Kvs Kq"
  "for_it_cost \<le> Kvs Kq" "for_exit_cost \<le> Kvs Kq"
  unfolding Kvs_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "vspec K P n \<equiv> SPECT (emb P (lift_acost (n *m Kvs K)))"
lemmas vsif = mif_K[OF _ _ Kvs_ops(9)]
lemmas vsupd = spec_oneK[OF array_upd_spec Kvs_ops(3)]
lemmas vsnth = nth_K[OF _ Kvs_ops(4)]
lemmas vscmp = specc2_K[OF Kvs_ops(7)]
lemmas vslt = specc2_K[OF Kvs_ops(8)]
lemmas vsadd = specc2_K[OF Kvs_ops(11)]
lemmas vssub = specc2_K[OF Kvs_ops(12)]

lemma vsloop_step:
  assumes check: "c s \<le> vspec K (\<lambda>y. y = go) d"
    and cont: "go \<Longrightarrow> bindT (f s) (monadic_WHILEIT (\<lambda>_. True) c f) \<le> vspec K P n"
    and exit: "\<not> go \<Longrightarrow> P s"
  shows "monadic_WHILEIT (\<lambda>_. True) c f s \<le> vspec K P (1 + (d + (n + 1)))"
proof -
  have call: "SPECT [() \<mapsto> cost ''call'' 1] \<le> vspec K (\<lambda>x. x=()) 1"
    by (rule spec_oneK[OF _ Kvs_ops(10)]) (simp add: lift_acost_cost one_enat_def SPECT_single_emb')
  show ?thesis
    apply (subst monadic_WHILEIT_unfold)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_assertK, simp)
    apply (rule spec_bindK[OF check], hypsubst)
    apply (rule vsif)
     apply (rule cont, assumption)
    by (rule spec_retK, rule exit, assumption)
qed

locale vsearch = bsearch N st to eid cst ok mass c cap t
  for N st to eid cst ok mass c cap t +
  fixes TY :: "'l::len2 itself" and ua :: "bool list" and C R :: nat and Kq :: "(char list,nat) acost"
    and Q :: "'q \<Rightarrow> vqentry multiset \<Rightarrow> nat \<Rightarrow> bool"
    and nowq :: "'q \<Rightarrow> nat" and rg :: "'q vsread"
    and ins :: "'q vqins" and takeq :: "'q vqpop" and liveq :: "'q vqtest" and clearq :: "'q vqreset"
  assumes degrees: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
    and active: "length ua = N" "\<forall>v<N. ok v \<longleftrightarrow> ua!v" and sizes: "length mass = N"
    and fit: "2*N+1 < max_snat LENGTH('l)" "length to < max_snat LENGTH('l)" "nat cap + mag cst < max_snat LENGTH('l)"
    and finite_cost: "wfR2 Kq"
    and clock0: "\<And>q. Q q {#} 0 \<Longrightarrow> nowq q = 0"
    and guard_spec: "\<And>q M u e lab seen a. Q q M u \<Longrightarrow> e < length to \<Longrightarrow>
          length lab=N \<Longrightarrow> length seen=N \<Longrightarrow> int a \<le> cap \<Longrightarrow>
          rg q to eid cst ua cap t a e lab seen \<le>
          SPECT (emb (\<lambda>r. r = (let v=to!e; x=cut_arrival cap a (blen e) in
            (ok v \<and> x \<le> cap \<and> (seen!v \<noteq> t \<or> x < lab!v),x,v))) (lift_acost (22 *m Kq)))"
    and put: "\<And>q M u a v. Q q M u \<Longrightarrow> int a \<le> cap \<Longrightarrow> v<N \<Longrightarrow> u<C \<Longrightarrow> qwindow (nowq q) a \<Longrightarrow>
          ins (a,v) q \<le> SPECT (emb (\<lambda>q'. Q q' (M+{#(a,v)#}) (Suc u) \<and> nowq q' = nowq q) (lift_acost (R *m Kq)))"
    and get: "\<And>q M u. Q q M u \<Longrightarrow> M \<noteq> {#} \<Longrightarrow> takeq q \<le> SPECT
          (emb (\<lambda>((a,v),q'). \<exists>L. M=L+{#(a,v)#} \<and> (\<forall>p\<in>#M. a \<le> fst p) \<and> Q q' L u \<and> nowq q'=a) (lift_acost (R *m Kq)))"
    and testq: "\<And>q M u. Q q M u \<Longrightarrow> liveq q \<le> SPECT (emb (\<lambda>x. x = (M \<noteq> {#})) (lift_acost (R *m Kq)))"
    and resetq: "\<And>q M u. Q q M u \<Longrightarrow> clearq q \<le> SPECT
          (emb (\<lambda>q'. Q q' {#} 0) (lift_acost (((size M+1)*R) *m Kq)))"
begin

lemma vsqueue:
  "m \<le> SPECT (emb P (lift_acost (n *m Kq))) \<Longrightarrow> m \<le> vspec Kq P n"
  by (rule spec_weaken[OF _ costmult_mono_right[OF Kvs_ops(1)]])

definition vslink :: "nat \<Rightarrow> nat \<Rightarrow> 'q vsrx \<Rightarrow> int list \<times> nat list \<times> helem list \<Rightarrow> bool" where
  "vslink a m s h \<longleftrightarrow> (case s of (lab,seen,q) \<Rightarrow> nowq q=a \<and>
      length lab=N \<and> length seen=N \<and> (\<forall>v<N. seen!v \<le> t) \<and> fst h = lab \<and> fst (snd h) = seen \<and>
      heap_ok (snd (snd h)) \<and> (\<exists>M u. Q q M u \<and> mset (snd (snd h)) = image_mset hrec M \<and> u \<le> m))"

lemma vsrelax_step:
  assumes e: "e < length to" and ac: "int a \<le> cap" and space: "m < C"
    and linked: "vslink a m s h"
  shows "vsrelax TYPE('l) rg ins to eid cst ua cap t a e s \<le>
         vspec Kq (\<lambda>r. vslink a (Suc m) r (brelax (int a) e h)) (R+4)"
proof -
  obtain lab seen q where s: "s = (lab,seen,q)" by (cases s)
  obtain hh where h: "h = (lab,seen,hh)" using linked unfolding vslink_def s by (cases h) auto
  obtain M u where link: "Q q M u" "mset hh = image_mset hrec M" "u \<le> m" "heap_ok hh" "nowq q=a"
    and len: "length lab = N" "length seen = N" and marks: "\<forall>v<N. seen!v \<le> t"
    using linked unfolding vslink_def s h prod.case fst_conv snd_conv by blast
  let ?v = "to!e" and ?k = "cut_arrival cap a (blen e)"
  let ?g = "ok ?v \<and> ?k \<le> cap \<and> (seen!?v \<noteq> t \<or> ?k < lab!?v)"
  have v: "?v < N" using heads[OF e] by simp
  have k: "0 \<le> ?k" by (simp add: cut_arrival_def)
  have w: "qwindow (nowq q) (nat ?k)" by (simp only: link(5) cut_window)
  have guard: "rg q to eid cst ua cap t a e lab seen \<le> vspec Kq (\<lambda>r. r=(?g,?k,?v)) 1"
    by (rule spec_oneK[OF guard_spec[OF link(1) e len ac, unfolded Let_def] Kvs_ops(2)])
  have upd: "vslink a (Suc m) (lab[?v:=?k],seen[?v:=t],q') (brelax (int a) e h)"
    if g: "?g" and q': "Q q' (M + {#(nat ?k,?v)#}) (Suc u) \<and> nowq q'=nowq q" for q'
  proof -
    note P = push_correct[OF link(4), of "(?k,?v)"]
    have seen': "\<forall>x<N. seen[?v:=t]!x \<le> t" using marks len(2) v by (auto simp: nth_list_update)
    have a: "mset (push hh (?k,?v)) = image_mset hrec (M+{#(nat ?k,?v)#})"
      using P k link(2) by simp
    show ?thesis unfolding vslink_def h brelax_capped prod.case Let_def if_P[OF g]
      unfolding length_list_update fst_conv snd_conv
      using len seen' q' link(5) a conjunct1[OF P] Suc_le_mono[of u m, THEN iffD2, OF link(3)] by blast
  qed
  have skip: "vslink a (Suc m) (lab,seen,q) (brelax (int a) e h)" if "\<not>?g"
    unfolding vslink_def h brelax_capped prod.case Let_def if_not_P[OF that] fst_conv snd_conv
    using len marks link le_SucI by blast
  have room: "u<C" using link(3) space by simp
  have v1: "?v < length lab" "?v < length seen" using len v by simp_all
  have cv: "int (nat ?k) \<le> cap" if "?g" using that k by simp
  show ?thesis unfolding vsrelax_def s prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF guard], hypsubst, simp only: prod.case)
     apply (rule vsif[where n="1+(1+(R+0))"])
      apply (rule spec_bindK[OF vsupd[OF v1(1)]], hypsubst)
      apply (rule spec_bindK[OF vsupd[OF v1(2)]], hypsubst)
      apply (rule spec_assertK[OF k])
      apply (simp only: wnat_def nres_bind_left_identity)
      apply (rule spec_bindK[OF vsqueue[OF put[OF link(1) cv v room w]]], assumption)
      apply (rule spec_retK, rule upd, assumption+)
     apply (rule spec_retK, rule skip, assumption)
    by simp
qed

lemma vsrow:
  assumes v: "v<N" and ac: "int a \<le> cap" and space: "m + deg st v \<le> C"
    and linked: "vslink a m s h"
  shows "wfor TYPE('l) (st!v) (st!Suc v) (vsrelax TYPE('l) rg ins to eid cst ua cap t a) s \<le>
    vspec Kq (\<lambda>r. vslink a (m + deg st v) r (fold (brelax (int a)) (out_edges st v) h)) ((R+5)*deg st v+1)"
proof -
  let ?i = "st!v" and ?j = "st!Suc v"
  let ?step = "vsrelax TYPE('l) rg ins to eid cst ua cap t a"
  let ?H = "\<lambda>i. fold (brelax (int a)) [?i..<i] h"
  let ?I = "\<lambda>i s. vslink a (m + (i-?i)) s (?H i)"
  let ?K = "Kvs Kq" and ?F = "(R+4) *m Kvs Kq"
  have ij: "?i \<le> ?j" using csr(1,2) v by (intro sorted_nth_mono) auto
  have jn: "?j \<le> length to" using csr(1,2,3) v by (metis Suc_leI le_imp_less_Suc sorted_nth_mono less_Suc_eq_le order.refl)
  have eq: "deg st v = ?j-?i" by (simp add: deg_def out_edges_def)
  have raw: "wfor TYPE('l) ?i ?j ?step s \<le>
    SPECT (emb (?I ?j) (lift_acost (sum_list (map (\<lambda>_. ?F + for_it_cost) [?i..<?j]) + for_exit_cost)))"
  proof (rule wfor_rule[OF ij])
    show "?j < max_snat LENGTH('l)" using jn fit(2) by arith
    show "?I ?i s" using linked by simp
    show "wfR2 ?F" for i :: nat by (rule wfR2_costmult[OF wfR2_Kvs[OF finite_cost]])
  next
    fix i r assume i: "?i \<le> i" "i < ?j" and r: "?I i r"
    have e: "i < length to" using i jn by simp
    have room: "m + (i-?i) < C" using i space eq by arith
    have add: "m + (Suc i-?i) = Suc (m + (i-?i))" using i(1) by arith
    have h: "?H (Suc i) = brelax (int a) i (?H i)" using i(1) by simp
    show "?step i r \<le> vspec Kq (?I (Suc i)) (R+4)"
      unfolding add h by (rule vsrelax_step[OF e ac room r])
  qed
  have sum: "R+5=R+4+1" by simp
  have one: "?F + for_it_cost \<le> (R+5) *m ?K"
    unfolding sum costmult_add_left[of "R+4" 1] costmult_one
    by (rule acost_add_mono_nat[OF acost_le_refl Kvs_ops(13)])
  have exit: "for_exit_cost \<le> 1 *m ?K" by (simp only: costmult_one Kvs_ops(14))
  show ?thesis unfolding eq out_edges_def
    by (rule spec_weaken[OF raw[unfolded sum_list_const_acost length_upt] linear_cost[OF one exit]])
qed

text \<open>Every successful relaxation appends one record. Even if the
  budget exceeds the volume of the graph, the search processes each
  vertex's outgoing interval at most once.\<close>
abbreviation "vslots pts \<equiv> Suc (sum_list (map (deg st) (map snd pts)))"

lemma vsbounds:
  assumes I: "binv b (lab,seen,h,map hrec pts,bud,None)"
  shows "vslots pts \<le> Suc (length to)" "length pts \<le> N"
proof -
  note F = binv_facts[OF I]
  have eq: "map snd (map hrec pts) = map snd pts" by (simp add: hrec_def comp_def)
  have d: "distinct (map snd pts)" using F(12) unfolding eq .
  have sub: "set (map snd pts) \<subseteq> {0..<N}" using F(13)[unfolded eq] by auto
  have "sum_list (map (deg st) (map snd pts)) = sum (deg st) (set (map snd pts))"
    by (rule sum_list_distinct_conv_sum_set[OF d])
  also have "\<dots> \<le> sum (deg st) {0..<N}" by (intro sum_mono2) (use sub in auto)
  also have "\<dots> = sum_list (map (deg st) [0..<N])" by (simp add: sum_list_distinct_conv_sum_set)
  also have "\<dots> = st!N - st!0" by (rule deg_tele[OF csr(2)]) (simp add: csr)
  finally show "vslots pts \<le> Suc (length to)" by (simp add: csr)
  show "length pts \<le> N" using card_mono[OF finite_atLeastLessThan sub, unfolded distinct_card[OF d]] by simp
qed

abbreviation "vsstop stop ik \<equiv> if stop then Some (int ik) else None"

definition vsinv :: "nat \<Rightarrow> nat \<Rightarrow> 'q vss \<Rightarrow> bool" where
  "vsinv b n s \<longleftrightarrow> (case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow>
    length lab=N \<and> length seen=N \<and> (\<forall>v<N. seen!v \<le> t) \<and> (\<exists>M u.
    Q q M u \<and> size M + 2*bud \<le> n \<and> u \<le> vslots pts \<and>
      (if stop then ball_post b (map hrec pts) (Some (int ik)) \<and> b < layer_volume (int ik)
       else \<exists>h. binv b (lab,seen,h,map hrec pts,bud,None) \<and> mset h = image_mset hrec M)))"

lemma vssettle_step:
  assumes I: "binv b (lab,seen,h,map hrec pts,bud,None)" and marks: "\<forall>x<N. seen!x \<le> t"
    and pop: "h \<noteq> []" "h!0 = (int a,v)" "mset h = image_mset hrec (L + {#(a,v)#})"
    and data: "Q q L u" "u \<le> vslots pts" "nowq q=a" and space: "length to < C"
    and info: "v<N" "int a \<le> cap" "int a = lab!v" "mass!v \<le> bud"
    and fuel: "size L + 2*bud \<le> n + deg st v"
  shows "vssettle TYPE('l) rg ins st to eid cst ua cap t a v (mass!v) (lab,seen,q,pts,bud,False,ik)
          \<le> vspec Kq (vsinv b n) ((R+5)*deg st v+6)"
proof -
  note f = binv_facts[OF I]
  note pp = pop_correct[OF f(4) pop(1)]
  have mp: "mset (pop h) = image_mset hrec L" using pp pop(2,3) by simp
  have linked: "vslink a (vslots pts) (lab,seen,q) (lab,seen,pop h)"
    unfolding vslink_def prod.case fst_conv snd_conv using f(2,3) marks data mp pp by blast
  let ?F = "fold (brelax (int a)) (out_edges st v) (lab,seen,pop h)"
  let ?ps = "pts@[(a,v)]"
  let ?d = "bud - mass!v"
  have stp: "bstep (lab,seen,h,map hrec pts,bud,None) =
      (fst ?F, fst (snd ?F), snd (snd ?F), map hrec ?ps, ?d, None)"
    using pop(2) info(3,4) by (simp add: bstep_def case_prod_beta)
  note B = bstep_settle[OF I pop(1,2) info(3,4), unfolded stp fst_conv snd_conv]
  have slot: "vslots ?ps = vslots pts + deg st v" by simp
  have room: "vslots pts + deg st v \<le> C" using vsbounds(1)[OF B(1)] space slot by arith
  have lt: "length pts + length pts + 1 < max_snat LENGTH('l)" using vsbounds(2)[OF I] fit(1) by arith
  have idx: "v < length st" "v+1 < length st" "v+1 < max_snat LENGTH('l)" using info(1) csr(1) fit(1) by arith+
  have step: "vsinv b n (lab',seen',q',?ps,?d,False,ik)"
    if r: "vslink a (vslots pts + deg st v) (lab',seen',q') ?F" for lab' seen' q'
  proof -
    obtain M u where q': "Q q' M u" "u \<le> vslots ?ps" "mset (snd (snd ?F)) = image_mset hrec M"
      and same: "lab'=fst ?F" "seen'=fst (snd ?F)"
      and len: "length lab'=N" "length seen'=N" "\<forall>x<N. seen'!x \<le> t"
      using r unfolding vslink_def prod.case slot by blast
    have sz: "size M + 2*?d \<le> n"
    proof -
      have sz: "length h = Suc (size L)" "length (snd (snd ?F)) = size M"
        using arg_cong[OF pop(3), of size] arg_cong[OF q'(3), of size] by simp_all
      show ?thesis using sz B(2) fuel degrees[OF info(1)] info(4) by arith
    qed
    show ?thesis unfolding vsinv_def prod.case if_False same
      using B(1) q' sz len[unfolded same] by blast
  qed
  have add: "v+1=Suc v" by simp
  have push: "mop_dpush pts (a,v) \<le> vspec Kq (\<lambda>r. r=?ps) 1"
    by (rule spec_oneK[OF _ Kvs_ops(5)]) (simp add: mop_dpush_def)
  show ?thesis unfolding vssettle_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vsnth[OF idx(1)]], hypsubst)
     apply (rule spec_assertK[OF idx(3)])
     apply (rule spec_bindK[OF vsadd], hypsubst)
     apply (rule spec_bindK[OF vsnth[OF idx(2)]], hypsubst, simp only: add)
     apply (rule spec_bindK[OF vsrow[OF info(1,2) room linked], where b="1+(1+0)"])
     subgoal premises p for _ _ _ r
     proof -
       obtain lab' seen' q' where r: "r = (lab',seen',q')" by (cases r)
       show ?thesis unfolding r prod.case
     apply (rule spec_assertK[OF lt])
     apply (rule spec_bindK[OF push], hypsubst)
     apply (rule spec_bindK[OF vssub], hypsubst)
     by (rule spec_retK, rule step[OF p(1)[unfolded r]])
     qed
    by simp
qed

lemma vsprocess_step:
  assumes I: "binv b (lab,seen,h,map hrec pts,bud,None)" and marks: "\<forall>x<N. seen!x \<le> t"
    and pop: "h \<noteq> []" "h!0 = (int a,v)" "mset h = image_mset hrec (L + {#(a,v)#})"
    and data: "Q q L u" "u \<le> vslots pts" "nowq q=a" and space: "length to < C"
    and delta: "d = (if int a = lab!v \<and> mass!v \<le> bud then deg st v else 0)"
    and fuel: "size L + 2*bud \<le> n + d"
  shows "vsprocess TYPE('l) rg ins st to eid cst ua mass cap t a v (lab,seen,q,pts,bud,False,ik)
          \<le> vspec Kq (vsinv b n) ((R+5)*d+12)"
proof -
  note f = binv_facts[OF I]
  have mem: "(int a,v) \<in> set h" using pop(1,2) by (metis length_greater_0_conv nth_mem)
  have v: "v<N" "int a \<le> cap" using f(5) mem by auto
  have len: "v<length lab" "v<length mass" using v(1) f(2) sizes by simp_all
  have skip: "vsinv b n (lab,seen,q,pts,bud,False,ik)" if ne: "int a \<noteq> lab!v"
  proof -
    have mp: "mset (pop h) = image_mset hrec L" using pop_correct[OF f(4) pop(1)] pop(2,3) by simp
    have I': "binv b (lab,seen,pop h,map hrec pts,bud,None)" using bstep_stale[OF I pop(1,2) ne] by simp
    have cost: "size L + 2*bud \<le> n" using fuel delta ne by simp
    show ?thesis unfolding vsinv_def prod.case if_False using marks f(2,3) data cost mp I' by blast
  qed
  have stop: "vsinv b n (lab,seen,q,pts,bud,True,a)" if eq: "int a=lab!v" and short: "bud<mass!v"
  proof -
    have cost: "size L + 2*bud \<le> n" using fuel delta short by simp
    show ?thesis unfolding vsinv_def prod.case if_True
      using marks f(2,3) data cost bstep_stop(2)[OF I pop(1,2) eq short] stopped_layer[OF I pop(1,2) eq short] by blast
  qed
  have pay: "vssettle TYPE('l) rg ins st to eid cst ua cap t a v (mass!v) (lab,seen,q,pts,bud,False,ik)
          \<le> vspec Kq (vsinv b n) ((R+5)*d+6)"
    if eq: "int a=lab!v" and no: "\<not>bud<mass!v"
  proof -
    have enough: "mass!v \<le> bud" using no by simp
    have d: "d=deg st v" using delta eq enough by simp
    show ?thesis unfolding d by (rule vssettle_step[OF I marks pop data space v eq enough fuel[unfolded d]])
  qed
  show ?thesis unfolding vsprocess_def prod.case Word_Operations.wint_def nres_bind_left_identity
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF vsnth[OF len(1)]], hypsubst)
     apply (rule spec_bindK[OF vscmp], hypsubst)
     apply (rule vsif[where n="1+(1+((R+5)*d+6+1))"])
      apply (rule spec_bindK[OF vsnth[OF len(2)]], hypsubst)
      apply (rule spec_bindK[OF vslt], hypsubst)
      apply (rule vsif)
       apply (rule spec_retK, rule stop, assumption+)
      apply (rule pay, assumption+)
     apply (rule spec_retK, rule skip, assumption)
    by simp
qed

abbreviation "vsanswer b lab seen pts stop ik \<equiv>
    length lab=N \<and> length seen=N \<and> (\<forall>v<N. seen!v \<le> t) \<and>
    ball_post b (map hrec pts) (vsstop stop ik) \<and> (stop \<longrightarrow> b < layer_volume (int ik))"

definition vsdone :: "nat \<Rightarrow> nat \<Rightarrow> 'q vss \<Rightarrow> bool" where
  "vsdone b n s \<longleftrightarrow> (case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow>
     vsanswer b lab seen pts stop ik \<and> (\<exists>M u. Q q M u \<and> size M \<le> n))"

lemma vsdone_weaken: "vsdone b n s \<Longrightarrow> n < m \<Longrightarrow> vsdone b m s"
  unfolding vsdone_def by (cases s; simp only: prod.case; blast intro: order_trans less_imp_le)

abbreviation "vsrate \<equiv> 2*R+15"

lemma vslive_spec:
  assumes rep: "Q q M u"
  shows "vslive liveq (lab,seen,q,pts,bud,stop,ik) \<le>
         vspec Kq (\<lambda>x. x=(\<not>stop \<and> M\<noteq>{#})) (R+1)"
  unfolding vslive_def prod.case
  apply (rule vsif)
   apply (rule spec_retK, simp)
  by (rule spec_postK[OF vsqueue[OF testq[OF rep]]], simp)

text \<open>One unit of fuel pays for the removal of the minimum.
  Settling a vertex deducts twice its mass and inserts at most its
  degree in new records. This leaves a further unit per scanned edge.
  We bind the continuation after the pop, so its budget can depend on
  the degree of whichever vertex the queue returns.\<close>

lemma vsloop_spec:
  assumes space: "length to < C" and inv: "vsinv b n s"
  shows "(monadic_WHILEIT (\<lambda>_. True) (vslive liveq) (vsstep TYPE('l) rg ins takeq st to eid cst ua mass cap t)) s \<le> vspec Kq (vsdone b n) (vsrate * (n+1))"
  using inv
proof (induction n arbitrary: s rule: less_induct)
  case (less n)
  obtain lab seen q pts bud stop ik where s: "s=(lab,seen,q,pts,bud,stop,ik)" by (cases s)
  obtain M u where q: "Q q M u" "size M+2*bud \<le> n" "u \<le> vslots pts"
    and len: "length lab=N" "length seen=N" and mk: "\<forall>x<N. seen!x \<le> t"
    and mode: "if stop then ball_post b (map hrec pts) (Some (int ik)) \<and> b < layer_volume (int ik)
       else \<exists>h. binv b (lab,seen,h,map hrec pts,bud,None) \<and> mset h = image_mset hrec M"
    using less.prems unfolding s vsinv_def prod.case by blast
  let ?go = "\<not>stop \<and> M \<noteq> {#}"
  let ?step = "vsstep TYPE('l) rg ins takeq st to eid cst ua mass cap t"
  have exit: "vsdone b n s" if "\<not>?go"
  proof -
    have post: "ball_post b (map hrec pts) (vsstop stop ik) \<and> (stop \<longrightarrow> b < layer_volume (int ik))"
    proof (cases stop)
      case True then show ?thesis using mode by simp
    next
      case False
      have empty: "M={#}" using that False by simp
      have "binv b (lab,seen,[],map hrec pts,bud,None)" using mode False empty by auto
      then show ?thesis using False bfinal by simp
    qed
    have sz: "size M \<le> n" using q(2) by arith
    show ?thesis unfolding vsdone_def s prod.case using len mk post q(1) sz by blast
  qed
  have run: "bindT (?step s) (monadic_WHILEIT (\<lambda>_. True) (vslive liveq) (vsstep TYPE('l) rg ins takeq st to eid cst ua mass cap t)) \<le> vspec Kq (vsdone b n) (R+(12+vsrate*n))" if go: "?go"
  proof -
    have active: "stop=False" "M \<noteq> {#}" using go by simp_all
    obtain h where I: "binv b (lab,seen,h,map hrec pts,bud,None)" and mh: "mset h = image_mset hrec M"
      using mode active(1) by auto
    let ?post = "\<lambda>((a,v),q'). \<exists>L. M=L+{#(a,v)#} \<and> (\<forall>p\<in>#M. a \<le> fst p) \<and> Q q' L u \<and> nowq q'=a"
    let ?next = "\<lambda>((a,v),q'). vsprocess TYPE('l) rg ins st to eid cst ua mass cap t a v (lab,seen,q',pts,bud,False,ik)"
    have follow: "bindT (?next r) (monadic_WHILEIT (\<lambda>_. True) (vslive liveq) (vsstep TYPE('l) rg ins takeq st to eid cst ua mass cap t)) \<le> vspec Kq (vsdone b n) (12+vsrate*n)" if ret: "?post r" for r
    proof -
      obtain a v q' where r: "r=((a,v),q')" by (metis prod.exhaust)
      obtain L where L: "M=L+{#(a,v)#}" "\<forall>p\<in>#M. fst (a,v) \<le> fst p" "Q q' L u" "nowq q' = a"
        using ret unfolding r prod.case fst_conv by blast
      have mem: "(a,v) \<in># M" by (simp add: L(1))
      obtain h' where good: "heap_ok h'" "mset h'=mset h" "h' \<noteq> []" "h'!0 = hrec (a,v)"
        by (rule root_choice[OF binv_facts(4)[OF I] mh mem L(2)])
      note I' = binv_mset[OF I good(1,2)]
      have m': "mset h' = image_mset hrec (L+{#(a,v)#})" using mh good(2) L(1) by simp
      have mem': "(int a,v) \<in> set h'" using good(3,4)[unfolded hrec_simp] by (metis length_greater_0_conv nth_mem)
      have v: "v<N" using mem' binv_facts(5)[OF I'] by auto
      define d where "d = (if int a = lab!v \<and> mass!v \<le> bud then deg st v else 0)"
      have db: "d \<le> bud" using degrees[OF v] by (auto simp: d_def)
      let ?n = "size L + 2*bud - d"
      have fuel: "size L + 2*bud \<le> ?n + d" using db by arith
      have down: "?n+1+d \<le> n" using q(2)[unfolded L(1)] db by (simp; arith)
      have lt: "?n < n" using down by arith
      note step = vsprocess_step[OF I' mk good(3) good(4)[unfolded hrec_simp] m' L(3) q(3) L(4) space d_def fuel, where ik=ik]
      have budget: "(R+5)*d+12 + vsrate*(?n+1) \<le> 12+vsrate*n"
        using mult_le_mono2[OF down, of vsrate] by (simp only: distrib_left distrib_right; linarith)
      show ?thesis unfolding r prod.case
        apply (rule spec_moreK[OF _ budget])
        apply (rule spec_bindK[OF step])
        by (rule spec_postK[OF less.IH[OF lt]], assumption, rule vsdone_weaken[OF _ lt], assumption)
    qed
    have body: "?step s = bindT (takeq q) ?next" unfolding s vsstep_def prod.case active(1) by (rule refl)
    show ?thesis unfolding body nres_acost_bind_assoc
      by (rule spec_bindK[OF vsqueue[OF get[OF q(1) active(2)]] follow])
  qed
  show ?case
    apply (rule spec_moreK)
     apply (rule vsloop_step[OF vslive_spec[OF q(1), where lab=lab and seen=seen and pts=pts and bud=bud and stop=stop and ik=ik, folded s] run exit])
      apply assumption
     apply assumption
    by (simp only: distrib_left mult_1_right; linarith)
qed

end

subsection \<open>Starting, stopping and reusing a word search\<close>

definition vsprice :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "vsprice R b = (2*R+15)*(2*b+2) + (2*b+2)*R + R+3"

lemma vsprice_bound: "vsprice R b \<le> (7*R+33)*(b+1)"
  unfolding vsprice_def by (simp only: algebra_simps; linarith)

context vsearch
begin

definition vspost :: "nat \<Rightarrow> 'q vsr \<Rightarrow> bool" where
  "vspost b s \<longleftrightarrow> (case s of (lab,seen,q,pts,stop,ik) \<Rightarrow>
    vsanswer b lab seen pts stop ik \<and> Q q {#} 0)"

lemma vsstart:
  assumes len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen!v < t"
    and start: "Q q {#(0,c)#} 1"
  shows "vsinv b (1+2*b) (lab[c:=0],seen[c:=t],q,[],b,False,0)"
proof -
  have marks: "\<forall>v<N. seen[c:=t]!v \<le> t" using old len(2) c by (auto simp: nth_list_update)
  have nt: "\<forall>v<N. seen!v \<noteq> t" using old by (simp add: less_imp_neq)
  have B: "binv b (lab[c:=0],seen[c:=t],[(0,c)],[],b,None)" by (rule binit[OF len nt])
  show ?thesis unfolding vsinv_def prod.case if_False
    apply (intro conjI)
       apply (simp add: len)
      apply (simp add: len)
     apply (rule marks)
    apply (rule exI, rule exI, rule conjI[OF start])
    apply (rule conjI, simp)
    apply (rule conjI, simp)
    by (rule exI[where x="[(0,c)]"], simp add: B)
qed

lemma vsfinish:
  assumes fin: "vsdone b (1+2*b) s"
  shows "(case s of (lab,seen,q,pts,bud,stop,ik) \<Rightarrow> doN {
        q \<leftarrow> clearq q; RETURN (lab,seen,q,pts,stop,ik) }) \<le> vspec Kq (vspost b) ((2*b+2)*R)"
proof -
  obtain lab seen q pts bud stop ik where s: "s=(lab,seen,q,pts,bud,stop,ik)" by (cases s)
  obtain M u where Q: "Q q M u" "size M \<le> 1+2*b" and post: "vsanswer b lab seen pts stop ik"
    using fin unfolding s vsdone_def prod.case by blast
  have bound: "(size M+1)*R + 0 \<le> (2*b+2)*R" by (simp only: add_0_right, rule mult_le_mono1, use Q(2) in arith)
  show ?thesis unfolding s prod.case
    apply (rule spec_moreK[OF _ bound])
    apply (rule spec_bindK[OF vsqueue[OF resetq[OF Q(1)]]])
    apply (rule spec_retK)
    apply (simp only: vspost_def prod.case)
    using post by blast
qed

theorem vsball_spec:
  assumes space: "length to < C"
    and len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen!v < t"
    and empty: "Q q {#} 0"
  shows "vsball TYPE('l) rg ins takeq liveq clearq st to eid cst ua mass cap t c b lab seen q
    \<le> vspec Kq (vspost b) (vsprice R b)"
proof -
  have room: "0 < C" using space by arith
  have zero: "int 0 \<le> cap" using cap by simp
  have idx: "c<length lab" "c<length seen" using c len by simp_all
  have init: "mop_dempty (wpair_assn TYPE('l)) TYPE('l) \<le> vspec Kq (\<lambda>r. r=[]) 1"
    by (rule spec_oneK[OF _ Kvs_ops(6)]) (simp add: mop_dempty_def)
  have start: "ins (0,c) q \<le> vspec Kq (\<lambda>r. Q r {#(0,c)#} 1) R"
  proof -
    have win: "qwindow (nowq q) 0" by (simp add: clock0[OF empty] qwindow_def)
    show ?thesis by (rule spec_postK[OF vsqueue[OF put[OF empty zero c room win]]]) simp
  qed
  have budget: "1+(1+(R+(1+(vsrate * (1+2*b+1) + (2*b+2)*R)))) \<le> vsprice R b"
    by (simp add: vsprice_def algebra_simps)
  show ?thesis unfolding vsball_def
    apply (rule spec_moreK[OF _ budget])
    apply (rule spec_bindK[OF vsupd[OF idx(1)]], hypsubst)
    apply (rule spec_bindK[OF vsupd[OF idx(2)]], hypsubst)
    apply (rule spec_bindK[OF start])
    apply (rule spec_bindK[OF init], hypsubst)
    apply (rule spec_bindK[OF vsloop_spec[OF space vsstart[OF len old]]], assumption)
    by (rule vsfinish, assumption)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vsearch.vsball_spec vsprice_bound wfR2_Kvs})
  then () else error "Unexpected oracle in the minimum queue search"
\<close>

end
