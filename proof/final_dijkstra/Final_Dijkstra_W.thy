section \<open>A timed final heap pass on nonnegative reduced costs\<close>
theory Final_Dijkstra_W
  imports "Mikan_Final_Heap.Final_Heap_W"
begin
hide_const (open) Correctness.cost

subsection \<open>Keys\<close>

lemma walk_red_weight_gen:
  assumes pre: "nonnegative_csr n st to sc pr" and S: "\<forall>e<length to. sc ! e \<le> int S"
  shows "is_arc_walk (rarcs n st to sc pr) x p y \<Longrightarrow> walk_weight p \<le> int (length p) * (int S + 2) + pr ! x - pr ! y"
proof (induction p arbitrary: x)
  case Nil then show ?case by (simp add: walk_weight_def)
next
  case (Cons q p)
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  have w: "(a, b, c) \<in> set (rarcs n st to sc pr)" "a = x" "is_arc_walk (rarcs n st to sc pr) b p y"
    using Cons.prems unfolding q by auto
  then obtain e where e: "a < n" "e \<in> set (out_edges st a)" "b = to ! e" "c = red to sc pr a e"
    by (auto simp: in_rarcs)
  have "e < length to" using dpre_head_unbounded[OF pre e(1,2)] by simp
  then have "sc ! e \<le> int S" using S by blast
  then have "c \<le> int S + 2 + pr ! x - pr ! b" using e w(2) by (simp add: red_def)
  moreover have "walk_weight p \<le> int (length p) * (int S + 2) + pr ! b - pr ! y" by (rule Cons.IH[OF w(3)])
  ultimately show ?case by (simp add: q weight_Cons algebra_simps)
qed

lemma settle_key_gen:
  assumes pre: "nonnegative_csr n st to sc pr" and S: "\<forall>e<length to. sc ! e \<le> int S" and P: "\<forall>v<n. \<bar>pr ! v\<bar> \<le> int P"
    and I: "dinv n st to sc pr (lab, fin, h)" and ne: "h \<noteq> []" and hk: "h ! 0 = (k, u)" and ku: "k = lab ! u"
  shows "0 \<le> k" "k \<le> int (n - 1) * (int S + 2) + 2 * int P"
proof -
  note F = dinv_facts[OF I]
  have mem: "(k, u) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  then have u: "u < n" "fin ! u" using F(4) by auto
  obtain p where p: "is_arc_walk (rarcs n st to sc pr) 0 p u" "walk_weight p = k" using F(5) u ku by auto
  show "0 \<le> k" using walk_nonneg_unbounded[OF pre p(1)] p(2) by simp
  have n: "0 < n" using pre by (simp add: nonnegative_csr_def)
  have heads: "\<forall>(a, b, c) \<in> set (rarcs n st to sc pr). b < n" using rarcs_props_unbounded[OF pre] by auto
  obtain q where q: "is_arc_walk (rarcs n st to sc pr) 0 q u" "length q < n" using short_walk_le[OF p(1) n heads] walk_nonneg_unbounded[OF pre] by blast
  have "k \<le> walk_weight q" by (rule settle_min_unbounded[OF pre I ne hk ku q(1)])
  also have "\<dots> \<le> int (length q) * (int S + 2) + pr ! 0 - pr ! u" by (rule walk_red_weight_gen[OF pre S q(1)])
  also have "\<dots> \<le> int (n - 1) * (int S + 2) + 2 * int P"
  proof -
    have "int (length q) * (int S + 2) \<le> int (n - 1) * (int S + 2)"
      using q(2) by (intro mult_right_mono) simp_all
    moreover have "\<bar>pr ! 0\<bar> \<le> int P" "\<bar>pr ! u\<bar> \<le> int P" using P n u by auto
    ultimately show ?thesis unfolding abs_le_iff by linarith
  qed
  finally show "k \<le> int (n - 1) * (int S + 2) + 2 * int P" .
qed

type_synonym dimpl = "int list \<times> bool list \<times> int list \<times> nat list \<times> nat"

definition dabs :: "dimpl \<Rightarrow> dstate" where
  "dabs = (\<lambda>(lab, fin, hk, hv, hn). (lab, fin, hlist hk hv hn))"

definition relax_fix :: "(char list, nat) acost" where
  "relax_fix = cost ''load'' 6 + cost ''ofs_ptr'' 8 + cost ''add'' 4 + cost ''sub'' 1
     + cost ''icmp_slt'' 1 + cost ''or'' 1 + cost ''if'' 1 + cost ''store'' 2"

definition relax_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "relax_cost cap = relax_fix + push_cost cap"

lemma sum_list_const_costmult: "sum_list (map (\<lambda>_. c) xs) = length xs *m (c :: ('a, nat) acost)"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case using costmult_Suc[of "length xs" c] by (simp add: add.commute)
qed

text \<open>One pop costs \<open>P\<close>; each edge of a settled vertex costs \<open>R\<close> and pays for the pop of its entry.\<close>

lemma potential_step:
  fixes P R :: "('a, nat) acost"
  assumes "h' + 1 \<le> h + d" "u' + d \<le> u"
  shows "h' *m P + u' *m (R + P) + (P + d *m R) \<le> h *m P + u *m (R + P)"
proof -
  obtain p r where P: "P = acostC p" and R: "R = acostC r" by (cases P; cases R)
  have "h' * p x + u' * (r x + p x) + (p x + d * r x) \<le> h * p x + u * (r x + p x)" for x
  proof -
    have "h' * p x + u' * (r x + p x) + (p x + d * r x) = (h' + 1 + u') * p x + (u' + d) * r x"
      by (simp add: algebra_simps)
    also have "\<dots> \<le> (h + u) * p x + u * r x"
    proof (rule add_mono[OF mult_right_mono mult_right_mono])
      show "h' + 1 + u' \<le> h + u" "u' + d \<le> u" using assms by linarith+
    qed simp_all
    also have "\<dots> = h * p x + u * (r x + p x)" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  then show ?thesis by (simp add: P R costmult_def less_eq_acost_def plus_acost_alt)
qed

lemma SPECT_emb_mono: "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> SPECT (emb P T) \<le> SPECT (emb Q T)"
  by (auto simp: le_fun_def emb'_def)

lemma relax_d_lengths:
  "length (fst (relax_d to sc pr u k e s)) = length (fst s)"
  "length (fst (snd (relax_d to sc pr u k e s))) = length (fst (snd s))"
  by (cases s; simp add: relax_d_def Let_def)+

lemma wfR2_relax_cost: "wfR2 (relax_cost cap)"
  by (simp add: relax_cost_def relax_fix_def push_cost_def up_iter_cost_def up_body_cost_def swap_cost_def
      wfR2_costmult)

definition settle_fix :: "(char list, nat) acost" where
  "settle_fix = cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + for_exit_cost"

definition settle_cost :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "settle_cost cap d = settle_fix + d *m (relax_cost cap + for_it_cost)"

definition body_fix :: "(char list, nat) acost" where
  "body_fix = cost ''load'' 1 + cost ''ofs_ptr'' 1 + cost ''icmp_eq'' 1 + cost ''if'' 1"

definition dhn :: "dimpl \<Rightarrow> nat" where
  "dhn s = snd (snd (snd (snd s)))"

text \<open>The out-degree of the vertex a step settles, or 0 for a stale entry.\<close>

definition dsettles :: "nat list \<Rightarrow> dimpl \<Rightarrow> nat" where
  "dsettles st s = (case dabs s of (lab, fin, h) \<Rightarrow> case h ! 0 of (k, u) \<Rightarrow> if k = lab ! u then deg st u else 0)"

definition dbody_cost :: "nat \<Rightarrow> nat list \<Rightarrow> dimpl \<Rightarrow> (char list, nat) acost" where
  "dbody_cost cap st s = pop_cost cap + body_fix + settle_fix + dsettles st s *m (relax_cost cap + for_it_cost)"

lemma usum_ge: "u < n \<Longrightarrow> \<not> settled s u \<Longrightarrow> deg st u \<le> Dijkstra_Model.usum n st s"
  unfolding Dijkstra_Model.usum_def by (rule member_le_sum) auto

definition dloop_inv :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> dimpl \<Rightarrow> bool" where
  "dloop_inv n st to sc pr cap s \<longleftrightarrow> (case s of (lab, fin, hk, hv, hn) \<Rightarrow> length hk = cap \<and> length hv = cap
     \<and> hn \<le> cap \<and> dinv n st to sc pr (dabs s) \<and> hn + Dijkstra_Model.usum n st (dabs s) \<le> cap)"

definition dloop_P :: "nat \<Rightarrow> (char list, nat) acost" where
  "dloop_P cap = cost ''icmp_slt'' 1 + pop_cost cap + body_fix + settle_fix + cost ''if'' 1 + cost ''call'' 1"

definition dloop_R :: "nat \<Rightarrow> (char list, nat) acost" where
  "dloop_R cap = relax_cost cap + for_it_cost"

definition dpot :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dimpl \<Rightarrow> (char list, nat) acost" where
  "dpot n st cap s = dhn s *m dloop_P cap + Dijkstra_Model.usum n st (dabs s) *m (dloop_R cap + dloop_P cap)"

lemma wfR2_pop_cost: "wfR2 (pop_cost cap)"
  by (simp add: pop_cost_def down_iter_cost_def down_body_cost_def swap_cost_def wfR2_costmult)

definition dijkstra_cost :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "dijkstra_cost n m = cost'_narray_new n + cost'_narray_new n + cost'_narray_new (Suc m)
     + cost'_narray_new (Suc m) + cost ''load'' 1 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + cost ''store'' 1
     + cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1
     + push_cost (Suc m) + dloop_P (Suc m) + m *m (dloop_R (Suc m) + dloop_P (Suc m))"

definition wdpre :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "wdpre T M n st to sc pr \<longleftrightarrow> nonnegative_csr n st to sc pr
     \<and> (\<forall>e < length to. \<bar>sc ! e\<bar> \<le> int M) \<and> (\<forall>v < n. \<bar>pr ! v\<bar> \<le> int M)
     \<and> (n + 4) * (M + 2) < max_snat LENGTH('l) \<and> 2 * (length to + 2) < max_snat LENGTH('l)"

lemma wdpre_facts:
  assumes "wdpre (T :: 'l::len2 itself) M n st to sc pr"
  shows "nonnegative_csr n st to sc pr" "0 < n" "n + 4 < max_snat LENGTH('l)"
    "(n + 4) * (M + 2) < max_snat LENGTH('l)" "2 * (length to + 2) < max_snat LENGTH('l)"
    "length to < max_snat LENGTH('l)" "2 * Suc (length to) < max_snat LENGTH('l)"
    "\<forall>e < length to. \<bar>sc ! e\<bar> \<le> int M" "\<forall>v < n. \<bar>pr ! v\<bar> \<le> int M" "2 \<in> sints LENGTH('l)"
proof -
  have m: "n + 4 \<le> (n + 4) * (M + 2)" using mult_le_mono2[of 1 "M + 2" "n + 4"] by simp
  show "nonnegative_csr n st to sc pr" "0 < n" "(n + 4) * (M + 2) < max_snat LENGTH('l)"
    "2 * (length to + 2) < max_snat LENGTH('l)" "length to < max_snat LENGTH('l)" "2 * Suc (length to) < max_snat LENGTH('l)"
    "\<forall>e < length to. \<bar>sc ! e\<bar> \<le> int M" "\<forall>v < n. \<bar>pr ! v\<bar> \<le> int M"
    using assms by (auto simp: wdpre_def nonnegative_csr_def)
  then show n4: "n + 4 < max_snat LENGTH('l)" using m by linarith
  then show "2 \<in> sints LENGTH('l)" by (intro wsints) simp
qed

lemma wdpre_sc: "wdpre T M n st to sc pr \<Longrightarrow> \<forall>e < length to. sc ! e \<le> int M"
  by (auto simp: wdpre_def abs_le_iff)

lemma wred_arith:
  fixes a b c k :: int
  assumes "\<bar>a\<bar> \<le> int M" "\<bar>b\<bar> \<le> int M" "\<bar>c\<bar> \<le> int M" "0 \<le> k"
    "k \<le> int (n - 1) * (int M + 2) + 2 * int M" "0 < n" "(n + 4) * (M + 2) < max_snat LENGTH('l::len2)"
  shows "a + 2 \<in> sints LENGTH('l)" "a + 2 + b \<in> sints LENGTH('l)" "a + 2 + b - c \<in> sints LENGTH('l)"
    "k + (a + 2 + b - c) \<in> sints LENGTH('l)"
proof -
  define Q where "Q = int (n - 1) * (int M + 2)"
  have Q0: "0 \<le> Q" by (simp add: Q_def)
  have "int ((n + 4) * (M + 2)) = Q + 5 * int M + 10" using assms(6) by (simp add: Q_def of_nat_diff algebra_simps)
  then have X: "Q + 5 * int M + 10 < int (max_snat LENGTH('l))" using assms(7) by linarith
  show "a + 2 \<in> sints LENGTH('l)" "a + 2 + b \<in> sints LENGTH('l)" "a + 2 + b - c \<in> sints LENGTH('l)"
    "k + (a + 2 + b - c) \<in> sints LENGTH('l)"
    using assms(1-5) Q0 X unfolding Q_def[symmetric] by (intro wsints; simp only: abs_le_iff abs_less_iff; linarith)+
qed

subsection \<open>Relaxing one edge\<close>

definition wrelax_prog :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> dimpl
                           \<Rightarrow> (dimpl, ecost) nrest" where
  "wrelax_prog T to sc pr u k e \<equiv> \<lambda>(lab, fin, hk, hv, hn). doN {
    v \<leftarrow> mop_array_nth to e;
    se \<leftarrow> mop_array_nth sc e;
    pu \<leftarrow> mop_array_nth pr u;
    pv \<leftarrow> mop_array_nth pr v;
    ASSERT (se + 2 \<in> sints LENGTH('l));
    l \<leftarrow> SPECc2 ''add'' (+) se 2;
    ASSERT (l + pu \<in> sints LENGTH('l));
    l \<leftarrow> SPECc2 ''add'' (+) l pu;
    ASSERT (l - pv \<in> sints LENGTH('l));
    l \<leftarrow> SPECc2 ''sub'' (-) l pv;
    ASSERT (k + l \<in> sints LENGTH('l));
    nk \<leftarrow> SPECc2 ''add'' (+) k l;
    fv \<leftarrow> mop_array_nth fin v;
    lv \<leftarrow> mop_array_nth lab v;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) nk lv;
    nfv \<leftarrow> SPECc1 ''add'' Not fv;
    upd \<leftarrow> SPECc2 ''or'' (\<or>) nfv better;
    MIf upd (doN {
      lab \<leftarrow> mop_array_upd lab v nk;
      fin \<leftarrow> mop_array_upd fin v True;
      (hk, hv, hn) \<leftarrow> wheap_push T hk hv hn nk v;
      RETURN (lab, fin, hk, hv, hn)
    }) (RETURN (lab, fin, hk, hv, hn))
  }"

lemma wrelax_prog_spec:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr" and u: "u < n" and e: "e \<in> set (out_edges st u)"
    and k: "0 \<le> k" "k \<le> int (n - 1) * (int M + 2) + 2 * int M"
    and len: "length lab = n" "length fin = n" "length hk = cap" "length hv = cap" "hn < cap"
      "2 * cap < max_snat LENGTH('l)"
  shows "wrelax_prog TYPE('l) to sc pr u k e (lab, fin, hk, hv, hn)
     \<le> SPECT (emb (\<lambda>(lab', fin', hk', hv', hn'). length hk' = cap \<and> length hv' = cap \<and> hn' \<le> Suc hn
                \<and> dabs (lab', fin', hk', hv', hn') = relax_d to sc pr u k e (dabs (lab, fin, hk, hv, hn)))
             (lift_acost (relax_cost cap)))"
proof -
  have e': "e < length to" "to ! e < n" using dpre_head_unbounded[OF wdpre_facts(1)[OF pre] u e] by auto
  have lens: "length sc = length to" "length pr = n" using wdpre_facts(1)[OF pre] by (auto simp: nonnegative_csr_def csr_def)
  have bnd: "\<bar>sc ! e\<bar> \<le> int M" "\<bar>pr ! u\<bar> \<le> int M" "\<bar>pr ! (to ! e)\<bar> \<le> int M"
    using wdpre_facts(8,9)[OF pre] e' u by auto
  note n62 = wdpre_facts(2,4)[OF pre]
  note ar = wred_arith[OF bnd k n62]
  have hl: "length (hlist hk hv hn) = hn" using len by (simp add: length_hlist)
  have ps: "wheap_push TYPE('l) hk hv hn x y
      \<le> SPECT (emb (\<lambda>(ks', vs', n'). length ks' = length hk \<and> length vs' = length hk \<and> n' = Suc hn
                     \<and> hlist ks' vs' n' = push (hlist hk hv hn) (x, y)) (lift_acost (push_cost cap)))"
    for x y using wheap_push_spec[where 'l = 'l, of hv hk hn x y] len by simp
  show ?thesis
    unfolding wrelax_prog_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
      SPECc1_def SPECc2_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises q
      apply (rule gwp_use_spec[OF ps])
      subgoal for y
        apply (cases y)
        apply (simp only: prod.case)
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using q len hl by (auto simp: dabs_def relax_d_def Let_def red_def)
        apply (simp add: relax_cost_def relax_fix_def lift_acost_propagate lift_acost_cost)
        apply sc_solve
        by (simp add: sym_cost_simps)
      done
    subgoal using e' lens len by simp
    subgoal using e' lens len by simp
    subgoal premises q
      apply (rule emb_leI)
      subgoal using q len by (auto simp: dabs_def relax_d_def Let_def red_def)
      apply (simp add: relax_cost_def relax_fix_def lift_acost_propagate lift_acost_cost)
      apply (rule acost_le_add_right)
      apply sc_solve
      by (simp add: one_enat_def numeral_eq_enat)
    using e' lens len ar u by simp_all
qed

subsection \<open>Settling a vertex\<close>

definition wsettle_prog :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> dimpl
                            \<Rightarrow> (dimpl, ecost) nrest" where
  "wsettle_prog T st to sc pr u k s \<equiv> doN {
    ASSERT (u + 1 < max_snat LENGTH('l));
    a \<leftarrow> mop_array_nth st u;
    u1 \<leftarrow> SPECc2 ''add'' (+) u 1;
    b \<leftarrow> mop_array_nth st u1;
    wfor T a b (\<lambda>e s. wrelax_prog T to sc pr u k e s) s
  }"

lemma wsettle_prog_spec:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr" and u: "u < n"
    and k: "0 \<le> k" "k \<le> int (n - 1) * (int M + 2) + 2 * int M"
    and len: "length lab = n" "length fin = n" "length hk = cap" "length hv = cap"
      "hn + deg st u \<le> cap" "2 * cap < max_snat LENGTH('l)"
  shows "wsettle_prog TYPE('l) st to sc pr u k (lab, fin, hk, hv, hn)
     \<le> SPECT (emb (\<lambda>(lab', fin', hk', hv', hn'). length hk' = cap \<and> length hv' = cap
                \<and> hn' \<le> hn + deg st u
                \<and> dabs (lab', fin', hk', hv', hn') = settle st to sc pr u k (dabs (lab, fin, hk, hv, hn)))
             (lift_acost (settle_cost cap (deg st u))))"
proof -
  have c: "csr n st to sc" using wdpre_facts(1)[OF pre] by (simp add: nonnegative_csr_def)
  have cs: "length st = Suc n" "sorted st" "st ! n = length to" using c by (auto simp: csr_def)
  define a where "a = st ! u"
  define b where "b = st ! Suc u"
  have "st ! u \<le> st ! Suc u" "st ! Suc u \<le> st ! n"
    using cs(1,2) u by (intro sorted_nth_mono; simp)+
  then have ab: "a \<le> b" "b \<le> length to" using cs(3) by (simp_all add: a_def b_def)
  have degab: "deg st u = b - a" by (simp add: deg_def out_edges_def a_def b_def)
  have oe: "out_edges st u = [a..<b]" by (simp add: out_edges_def a_def b_def)
  note m62 = wdpre_facts(6)[OF pre]
  define s0 where "s0 = (lab, fin, hk, hv, hn)"
  define I where "I = (\<lambda>e s'. case s' of (lab', fin', hk', hv', hn') \<Rightarrow> length hk' = cap \<and> length hv' = cap
       \<and> hn' \<le> hn + (e - a) \<and> length lab' = n \<and> length fin' = n
       \<and> dabs s' = fold (relax_d to sc pr u k) [a..<e] (dabs s0))"
  have loop: "wfor TYPE('l) a b (\<lambda>e s. wrelax_prog TYPE('l) to sc pr u k e s) s0
      \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. relax_cost cap + for_it_cost) [a..<b])
                                       + for_exit_cost)))"
  proof (rule wfor_rule)
    show "a \<le> b" by (rule ab(1))
    show "b < max_snat LENGTH('l)" using ab(2) m62 by simp
    show "I a s0" using len by (simp add: I_def s0_def)
    show "wfR2 (relax_cost cap)" for i :: nat by (rule wfR2_relax_cost)
    fix e s' assume e: "a \<le> e" "e < b" and Is: "I e s'"
    obtain lab' fin' hk' hv' hn' where s': "s' = (lab', fin', hk', hv', hn')" by (cases s')
    have J: "length hk' = cap" "length hv' = cap" "hn' \<le> hn + (e - a)" "length lab' = n" "length fin' = n"
      "dabs s' = fold (relax_d to sc pr u k) [a..<e] (dabs s0)"
      using Is by (simp_all add: I_def s')
    have ee: "e \<in> set (out_edges st u)" using e by (simp add: oe)
    have room: "hn' < cap" using J(3) e len(5) degab by linarith
    note sp = wrelax_prog_spec[OF pre u ee k J(4) J(5) J(1) J(2) room len(6)]
    have post: "I (Suc e) r"
      if "case r of (lab'', fin'', hk'', hv'', hn'') \<Rightarrow> length hk'' = cap \<and> length hv'' = cap
            \<and> hn'' \<le> Suc hn' \<and> dabs (lab'', fin'', hk'', hv'', hn'') = relax_d to sc pr u k e (dabs (lab', fin', hk', hv', hn'))"
      for r
    proof -
      obtain lab'' fin'' hk'' hv'' hn'' where rr: "r = (lab'', fin'', hk'', hv'', hn'')" by (cases r)
      have r: "length hk'' = cap" "length hv'' = cap" "hn'' \<le> Suc hn'"
        "dabs (lab'', fin'', hk'', hv'', hn'') = relax_d to sc pr u k e (dabs (lab', fin', hk', hv', hn'))"
        using that by (simp_all add: rr)
      have f: "dabs (lab'', fin'', hk'', hv'', hn'') = fold (relax_d to sc pr u k) [a..<Suc e] (dabs s0)"
        using r(4) J(6) e by (simp add: s')
      have "length lab'' = n" "length fin'' = n"
        using arg_cong[OF r(4), of "\<lambda>s. length (fst s)"] arg_cong[OF r(4), of "\<lambda>s. length (fst (snd s))"]
          relax_d_lengths J(4,5) by (simp_all add: dabs_def)
      then show ?thesis using r(1-3) J(3) f e by (simp add: I_def rr)
    qed
    show "wrelax_prog TYPE('l) to sc pr u k e s' \<le> SPECT (emb (I (Suc e)) (lift_acost (relax_cost cap)))"
      unfolding s' by (rule order.trans[OF sp SPECT_emb_mono[OF post]])
  qed
  have sl: "sum_list (map (\<lambda>i. relax_cost cap + for_it_cost) [a..<b]) = deg st u *m (relax_cost cap + for_it_cost)"
    by (simp add: sum_list_const_costmult degab)
  show ?thesis
    unfolding wsettle_prog_def mop_array_nth_def mop_list_get_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule gwp_use_spec[OF loop[unfolded a_def b_def s0_def Suc_eq_plus1]])
      subgoal for x
        apply (cases x)
        apply (rule emb_leI)
        subgoal using ab degab oe by (auto simp: I_def settle_def a_def b_def s0_def)
        apply (simp add: settle_cost_def settle_fix_def for_exit_cost_def sl[unfolded a_def b_def]
            lift_acost_propagate lift_acost_cost)
        apply sc_solve
        by (simp add: sym_cost_simps)
      done
    using u cs(1) wdpre_facts(3)[OF pre] by simp_all
qed

subsection \<open>One iteration of the main loop\<close>

definition wdbody :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dimpl \<Rightarrow> (dimpl, ecost) nrest" where
  "wdbody T st to sc pr \<equiv> \<lambda>(lab, fin, hk, hv, hn). doN {
    (hk, hv, hn, k, u) \<leftarrow> wheap_pop T hk hv hn;
    lu \<leftarrow> mop_array_nth lab u;
    eq \<leftarrow> SPECc2 ''icmp_eq'' (=) k lu;
    MIf eq (wsettle_prog T st to sc pr u k (lab, fin, hk, hv, hn)) (RETURN (lab, fin, hk, hv, hn))
  }"

lemma wdbody_spec:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr" and cap: "cap = Suc (length to)"
    and I: "dloop_inv n st to sc pr cap s" and ne: "0 < dhn s"
  shows "wdbody TYPE('l) st to sc pr s
     \<le> SPECT (emb (\<lambda>s'. dloop_inv n st to sc pr cap s' \<and> dabs s' = dstep st to sc pr (dabs s)
                     \<and> dhn s' + 1 \<le> dhn s + dsettles st s
                     \<and> Dijkstra_Model.usum n st (dabs s') + dsettles st s \<le> Dijkstra_Model.usum n st (dabs s))
             (lift_acost (dbody_cost cap st s)))"
proof -
  obtain lab fin hk hv hn where s: "s = (lab, fin, hk, hv, hn)" by (cases s)
  define h where "h = hlist hk hv hn"
  have L: "length hk = cap" "length hv = cap" "hn \<le> cap" "dinv n st to sc pr (lab, fin, h)"
    "hn + Dijkstra_Model.usum n st (lab, fin, h) \<le> cap"
    using I by (simp_all add: dloop_inv_def s dabs_def h_def)
  note F = dinv_facts[OF L(4)]
  have hn0: "0 < hn" using ne by (simp add: dhn_def s)
  have hl: "length h = hn" using L by (simp add: h_def length_hlist)
  have hne: "h \<noteq> []" using hl hn0 by auto
  have c62: "2 * cap < max_snat LENGTH('l)" using wdpre_facts(7)[OF pre] cap by simp
  obtain k u where hk0: "h ! 0 = (k, u)" by (cases "h ! 0")
  have pp: "wheap_pop TYPE('l) hk hv hn
      \<le> SPECT (emb (\<lambda>(ks', vs', n', k', v'). length ks' = cap \<and> length vs' = cap \<and> n' = hn - 1
                     \<and> hlist ks' vs' n' = pop h \<and> (k', v') = h ! 0) (lift_acost (pop_cost cap)))"
    using wheap_pop_spec[where 'l = 'l, of hv hk hn] L hn0 c62 by (simp add: h_def)
  have mem: "(k, u) \<in> set h" using hne hk0 nth_mem[of 0 h] by auto
  have u: "u < n" using mem F(4) by auto
  have dstep_eq: "dstep st to sc pr (lab, fin, h)
      = (if k = lab ! u then settle st to sc pr u k (lab, fin, pop h) else (lab, fin, pop h))"
    by (simp add: dstep_def hk0)
  have ds: "dsettles st s = (if k = lab ! u then deg st u else 0)"
    by (simp add: dsettles_def s dabs_def h_def[symmetric] hk0)
  note dc = dstep_correct_unbounded[OF wdpre_facts(1)[OF pre] L(4) hne, unfolded hk0 prod.case]
  have post: "dloop_inv n st to sc pr cap s' \<and> dabs s' = dstep st to sc pr (dabs s)
       \<and> dhn s' + 1 \<le> dhn s + dsettles st s \<and> Dijkstra_Model.usum n st (dabs s') + dsettles st s \<le> Dijkstra_Model.usum n st (dabs s)"
    if r: "dabs s' = dstep st to sc pr (lab, fin, h)" "dhn s' \<le> cap"
      "length (fst (snd (snd s'))) = cap" "length (fst (snd (snd (snd s')))) = cap" for s'
  proof -
    obtain lab' fin' hk' hv' hn' where s': "s' = (lab', fin', hk', hv', hn')" by (cases s')
    have hl': "length (hlist hk' hv' hn') = hn'" using r(2,3,4) by (simp add: s' dhn_def length_hlist)
    have d': "dabs s' = (lab', fin', hlist hk' hv' hn')" by (simp add: s' dabs_def)
    have eq: "dstep st to sc pr (lab, fin, h) = (lab', fin', hlist hk' hv' hn')" using r(1) d' by simp
    have "hn' + 1 \<le> hn + dsettles st s" "Dijkstra_Model.usum n st (dabs s') + dsettles st s \<le> Dijkstra_Model.usum n st (lab, fin, h)"
      using dc(2,3) hl' hl ds unfolding eq d' by simp_all
    moreover have "dinv n st to sc pr (dabs s')" using dc(1) r(1) by simp
    ultimately show ?thesis
      using r L(5) by (auto simp: dloop_inv_def s s' dhn_def dabs_def h_def)
  qed
  show ?thesis
    unfolding s wdbody_def prod.case
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF pp])
    subgoal for x
      apply (cases x)
      apply (simp only: prod.case mop_array_nth_def mop_list_get_def SPECc2_def)
      apply (refine_vcg \<open>-\<close>)
      subgoal premises q for a b c d e aa ba
      proof -
        have kk: "aa = k" "ba = u" using q(3) hk0 by simp_all
        have P: "length a = cap" "length b = cap" "c = hn - 1" "hlist a b c = pop h" using q(1) by auto
        have ku: "k = lab ! u" using q(5) kk by simp
        note st0 = settle_start[OF L(4) hne hk0 ku]
        have "deg st u \<le> Dijkstra_Model.usum n st (lab, fin, h)" by (rule usum_ge[OF u st0(3)])
        then have room: "hn - 1 + deg st u \<le> cap" using L(5) hn0 by linarith
        note kb = settle_key_gen[OF wdpre_facts(1)[OF pre] wdpre_sc[OF pre] wdpre_facts(9)[OF pre] L(4) hne hk0 ku]
        note sp = wsettle_prog_spec[OF pre u kb F(1,2) P(1,2) room c62]
        have ab: "dabs (lab, fin, a, b, hn - 1) = (lab, fin, pop h)" using P by (simp add: dabs_def)
        have dc': "dbody_cost cap st (lab, fin, hk, hv, hn) = pop_cost cap + body_fix + settle_cost cap (deg st u)"
          using ds ku by (simp add: s dbody_cost_def settle_cost_def add.assoc)
        show ?thesis
          unfolding kk
          apply (rule gwp_use_spec[OF sp])
          subgoal for y
          proof (cases y)
            case (fields lab' fin' hk' hv' hn')
            assume Q: "case y of (lab', fin', hk', hv', hn') \<Rightarrow> length hk' = cap \<and> length hv' = cap
                \<and> hn' \<le> hn - 1 + deg st u
                \<and> dabs (lab', fin', hk', hv', hn') = settle st to sc pr u k (dabs (lab, fin, a, b, hn - 1))"
            have Q': "length hk' = cap" "length hv' = cap" "hn' \<le> hn - 1 + deg st u"
              "dabs y = dstep st to sc pr (lab, fin, h)"
              using Q ab dstep_eq ku by (simp_all add: fields)
            have dh: "dhn y \<le> cap" using Q'(3) room by (simp add: fields dhn_def)
            have l3: "length (fst (snd (snd y))) = cap" "length (fst (snd (snd (snd y)))) = cap"
              using Q' by (simp_all add: fields)
            note pq = post[OF Q'(4) dh l3, unfolded s]
            show ?thesis
              apply (rule emb_leI)
              subgoal by (rule pq)
              unfolding dc'
              by (simp add: body_fix_def lift_acost_propagate lift_acost_cost sym_cost_simps)
          qed
          done
      qed
      subgoal premises q for a b c d e aa ba
      proof -
        have kk: "aa = k" "ba = u" using q(3) hk0 by simp_all
        have P: "length a = cap" "length b = cap" "c = hn - 1" "hlist a b c = pop h" using q(1) by auto
        have nku: "k \<noteq> lab ! u" using q(5) kk by simp
        have Q': "dabs (lab, fin, a, b, hn - 1) = dstep st to sc pr (lab, fin, h)"
          using P dstep_eq nku by (simp add: dabs_def)
        have dc': "dbody_cost cap st (lab, fin, hk, hv, hn) = (pop_cost cap + body_fix) + settle_fix"
          using ds nku by (simp add: s dbody_cost_def)
        show ?thesis
          apply (rule emb_leI)
          subgoal by (rule post[OF Q', unfolded s]) (use P L(3) in \<open>simp_all add: dhn_def\<close>)
          unfolding dc' lift_acost_propagate
          apply (rule acost_le_add_right)
          by (simp add: body_fix_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      qed
      using u F(1) by (simp add: hk0)
    done
qed

subsection \<open>The whole pass\<close>

text \<open>The potential: a pop for every heap entry, and for every edge of an unsettled vertex its
  relaxation and the pop of the entry it may push.\<close>

definition wdloop_prog :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dimpl \<Rightarrow> (dimpl, ecost) nrest" where
  "wdloop_prog T st to sc pr s \<equiv>
     monadic_WHILEIT (\<lambda>_. True) (\<lambda>(lab, fin, hk, hv, hn). SPECc2 ''icmp_slt'' (<) 0 hn) (wdbody T st to sc pr) s"

definition dloop_val :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dstate \<Rightarrow> dimpl \<Rightarrow> bool" where
  "dloop_val st to sc pr fs s \<longleftrightarrow> while_option (\<lambda>x. snd (snd x) \<noteq> []) (dstep st to sc pr) (dabs s) = Some fs"

lemma dloop_heap: "dloop_inv n st to sc pr cap s \<Longrightarrow> snd (snd (dabs s)) \<noteq> [] \<longleftrightarrow> 0 < dhn s"
  by (cases s) (auto simp: dloop_inv_def dabs_def dhn_def hlist_def)

text \<open>The loop ends in the state of \<open>drun\<close>: each round is one \<open>dstep\<close> of the model.\<close>

lemma wdloop_val:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr" and cap: "cap = Suc (length to)" and I: "dloop_inv n st to sc pr cap s0"
    and V: "dloop_val st to sc pr fs s0"
  shows "wdloop_prog TYPE('l) st to sc pr s0
     \<le> SPECT (emb (\<lambda>s. dloop_inv n st to sc pr cap s \<and> dhn s = 0 \<and> dabs s = fs)
             (lift_acost (dpot n st cap s0 + (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1))))"
proof -
  have W: "wdloop_prog TYPE('l) st to sc pr s0
     \<le> SPECT (emb (\<lambda>s. (dloop_inv n st to sc pr cap s \<and> dloop_val st to sc pr fs s) \<and> \<not> 0 < dhn s)
             (lift_acost (dpot n st cap s0 + (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1))))"
    unfolding wdloop_prog_def
  proof (rule while_rule[where B = "dbody_cost cap st"])
    show "dloop_inv n st to sc pr cap s0 \<and> dloop_val st to sc pr fs s0" using I V by simp
    show "wfR2 (dpot n st cap s)" for s
      by (simp add: dpot_def dloop_P_def dloop_R_def body_fix_def settle_fix_def for_exit_cost_def
          for_it_cost_def wfR2_costmult wfR2_pop_cost wfR2_relax_cost)
    show "(case s of (lab, fin, hk, hv, hn) \<Rightarrow> SPECc2 ''icmp_slt'' (<) 0 hn)
          \<le> SPECT [0 < dhn s \<mapsto> lift_acost (cost ''icmp_slt'' 1)]" for s
      by (cases s) (simp add: SPECc2_def dhn_def lift_acost_cost one_enat_def)
    fix s assume Is': "dloop_inv n st to sc pr cap s \<and> dloop_val st to sc pr fs s" and g: "0 < dhn s"
    then have Is: "dloop_inv n st to sc pr cap s" and Vs: "dloop_val st to sc pr fs s" by simp_all
    note bs = wdbody_spec[OF pre cap Is g]
    have eq: "cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1
        = dloop_P cap + dsettles st s *m dloop_R cap"
      by (simp add: dloop_P_def dbody_cost_def dloop_R_def add_ac)
    have post: "(dloop_inv n st to sc pr cap s' \<and> dloop_val st to sc pr fs s') \<and> dpot n st cap s'
        + (cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1) \<le> dpot n st cap s"
      if "dloop_inv n st to sc pr cap s' \<and> dabs s' = dstep st to sc pr (dabs s)
          \<and> dhn s' + 1 \<le> dhn s + dsettles st s \<and> Dijkstra_Model.usum n st (dabs s') + dsettles st s \<le> Dijkstra_Model.usum n st (dabs s)"
      for s'
    proof -
      have a: "dhn s' + 1 \<le> dhn s + dsettles st s" "Dijkstra_Model.usum n st (dabs s') + dsettles st s \<le> Dijkstra_Model.usum n st (dabs s)"
        "dloop_inv n st to sc pr cap s'" "dabs s' = dstep st to sc pr (dabs s)" using that by auto
      have dp: "dpot n st cap s' + (cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1)
          \<le> dpot n st cap s"
        unfolding eq dpot_def using potential_step[OF a(1,2), of "dloop_P cap" "dloop_R cap"]
        by (simp only: add.assoc)
      have ne: "snd (snd (dabs s)) \<noteq> []" using dloop_heap[OF Is] g by simp
      have "while_option (\<lambda>x. snd (snd x) \<noteq> []) (dstep st to sc pr) (dabs s)
          = while_option (\<lambda>x. snd (snd x) \<noteq> []) (dstep st to sc pr) (dstep st to sc pr (dabs s))"
        using ne by (subst while_option_unfold) simp
      then have "dloop_val st to sc pr fs s'" using Vs a(4) by (simp add: dloop_val_def)
      then show ?thesis using a(3) dp by simp
    qed
    show "wdbody TYPE('l) st to sc pr s \<le> SPECT (emb (\<lambda>s'. (dloop_inv n st to sc pr cap s' \<and> dloop_val st to sc pr fs s')
        \<and> dpot n st cap s' + (cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1) \<le> dpot n st cap s)
        (lift_acost (dbody_cost cap st s)))"
      by (rule order.trans[OF bs SPECT_emb_mono[OF post]])
  qed
  have fin: "dabs s = fs" if "dloop_inv n st to sc pr cap s" "dloop_val st to sc pr fs s" "\<not> 0 < dhn s" for s
  proof -
    have e: "\<not> snd (snd (dabs s)) \<noteq> []" using dloop_heap[OF that(1)] that(3) by simp
    have "while_option (\<lambda>x. snd (snd x) \<noteq> []) (dstep st to sc pr) (dabs s) = Some (dabs s)"
      using e by (subst while_option_unfold) simp
    then show ?thesis using that(2) by (simp add: dloop_val_def)
  qed
  show ?thesis by (rule order.trans[OF W SPECT_emb_mono]) (use fin in auto)
qed

definition wdijkstra_prog :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list
                              \<Rightarrow> (int list \<times> bool list, ecost) nrest" where
  "wdijkstra_prog T n st to sc pr \<equiv> doN {
    m \<leftarrow> mop_array_nth st n;
    ASSERT (m + 1 < max_snat LENGTH('l) \<and> 2 \<in> sints LENGTH('l));
    cap \<leftarrow> SPECc2 ''add'' (+) m 1;
    lab \<leftarrow> mop_array_new (sint_assn' TYPE('l)) 0 n;
    fin \<leftarrow> mop_array_new bool1_assn False n;
    fin \<leftarrow> mop_array_upd fin 0 True;
    hk \<leftarrow> mop_array_new (sint_assn' TYPE('l)) 0 cap;
    hv \<leftarrow> mop_array_new (snat_assn' TYPE('l)) 0 cap;
    (hk, hv, hn) \<leftarrow> wheap_push T hk hv 0 0 0;
    (lab, fin, hk, hv, hn) \<leftarrow> wdloop_prog T st to sc pr (lab, fin, hk, hv, hn);
    RETURN (lab, fin)
  }"

theorem wdijkstra_val:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr"
  shows "wdijkstra_prog TYPE('l) n st to sc pr
           \<le> SPECT (emb (\<lambda>(lab, fin). drun n st to sc pr = Some (lab, fin, []))
                         (lift_acost (dijkstra_cost n (length to))))"
proof -
  have c: "csr n st to sc" and n: "0 < n" and m62: "2 * Suc (length to) < max_snat LENGTH('l)"
    using wdpre_facts[OF pre] by (simp_all add: nonnegative_csr_def)
  have cs: "length st = Suc n" "st ! n = length to" using c by (auto simp: csr_def)
  define cap where "cap = Suc (length to)"
  obtain fs where fsd: "drun n st to sc pr = Some fs"
    using drun_final_unbounded[OF wdpre_facts(1)[OF pre]] by metis
  have ps: "wheap_push TYPE('l) (replicate cap 0) (replicate cap 0) 0 0 0
      \<le> SPECT (emb (\<lambda>(ks', vs', n'). length ks' = cap \<and> length vs' = cap \<and> n' = 1
                     \<and> hlist ks' vs' n' = [(0, 0)]) (lift_acost (push_cost cap)))"
  proof -
    have "sift_up [(0, 0)] 0 = [(0, 0)]" by (subst sift_up.simps) simp
    then show ?thesis using wheap_push_spec[where 'l = 'l, of "replicate cap 0" "replicate cap (0::int)" 0 0 0] m62
      by (simp add: cap_def hlist_def push_def)
  qed
  have lp: "wdloop_prog TYPE('l) st to sc pr (replicate n 0, (replicate n False)[0 := True], hk, hv, 1)
      \<le> SPECT (emb (\<lambda>s. dloop_inv n st to sc pr cap s \<and> dhn s = 0 \<and> dabs s = fs)
              (lift_acost (dloop_P cap + length to *m (dloop_R cap + dloop_P cap)
                           + (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1))))"
    if "length hk = cap" "length hv = cap" "hlist hk hv 1 = [(0, 0)]" for hk hv
  proof -
    have d0: "dabs (replicate n 0, (replicate n False)[0 := True], hk, hv, 1) = dstate0 n"
      using that by (simp add: dabs_def dstate0_def)
    have I0: "dloop_inv n st to sc pr cap (replicate n 0, (replicate n False)[0 := True], hk, hv, 1)"
      using that dinv_init_unbounded[OF wdpre_facts(1)[OF pre]] usum_init_unbounded[OF wdpre_facts(1)[OF pre]] d0 by (simp add: dloop_inv_def cap_def)
    have "dpot n st cap (replicate n 0, (replicate n False)[0 := True], hk, hv, 1)
        = dloop_P cap + length to *m (dloop_R cap + dloop_P cap)"
      using usum_init_unbounded[OF wdpre_facts(1)[OF pre]] d0 by (simp add: dpot_def dhn_def)
    moreover have V0: "dloop_val st to sc pr fs (replicate n 0, (replicate n False)[0 := True], hk, hv, 1)"
      using d0 fsd by (simp add: dloop_val_def drun_def)
    ultimately show ?thesis using wdloop_val[OF pre cap_def I0 V0] by simp
  qed
  show ?thesis
    unfolding wdijkstra_prog_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
      mop_array_new_def mop_list_init_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      unfolding cs(2) Suc_eq_plus1[symmetric] cap_def[symmetric]
      apply (rule gwp_use_spec[OF ps])
      subgoal for y
      proof (cases y)
        case (fields hk hv hn)
        assume "case y of (ks', vs', n') \<Rightarrow> length ks' = cap \<and> length vs' = cap \<and> n' = 1
            \<and> hlist ks' vs' n' = [(0, 0)]"
        then have H: "length hk = cap" "length hv = cap" "hn = 1" "hlist hk hv 1 = [(0, 0)]"
          by (auto simp: fields)
        show ?thesis
          unfolding fields prod.case H(3)
          apply (rule gwp_bindT_I)
          apply (rule gwp_use_spec[OF lp[OF H(1,2,4)]])
          subgoal for z
          proof (cases z)
            case (fields lab fin hk' hv' hn')
            assume "dloop_inv n st to sc pr cap z \<and> dhn z = 0 \<and> dabs z = fs"
            then have "drun n st to sc pr = Some (lab, fin, [])"
              using fsd by (auto simp: fields dhn_def dabs_def hlist_def)
            then show ?thesis
              unfolding fields prod.case
              apply (refine_vcg \<open>-\<close>)
              apply (rule emb_leI)
              apply simp
              by (simp add: dijkstra_cost_def cap_def lift_acost_propagate lift_acost_cost sym_cost_simps)
          qed
          done
      qed
      done
    using n cs m62 wdpre_facts(10)[OF pre] by simp_all
qed

subsection \<open>Refinement to LLVM\<close>

abbreviation "wdijkstra_state_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a array_assn bool1_assn
  \<times>\<^sub>a array_assn (sint_assn' T) \<times>\<^sub>a array_assn (snat_assn' T) \<times>\<^sub>a snat_assn' T"

text \<open>An edge relaxation adds the signed literal 2. The check at the
  start of \<open>wdijkstra_prog\<close> establishes this premise for every scan.\<close>

sepref_register "wsettle_prog TYPE('l::len2)"

sepref_def wsettle_impl is "uncurry6 (PR_CONST (wsettle_prog TYPE('l::len2)))"
  :: "[\<lambda>_. 2 \<in> sints LENGTH('l)]\<^sub>a
      (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wdijkstra_state_assn TYPE('l))\<^sup>d \<rightarrow> wdijkstra_state_assn TYPE('l)"
  unfolding PR_CONST_def wsettle_prog_def wrelax_prog_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

sepref_register "wdijkstra_prog TYPE('l::len2)"

sepref_def wdijkstra_impl is "uncurry4 (PR_CONST (wdijkstra_prog TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
      \<rightarrow>\<^sub>a array_assn (sint_assn' TYPE('l)) \<times>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wdijkstra_prog_def wdloop_prog_def wdbody_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

text \<open>The LLVM program, at every word size, computes the labels and flags of \<open>drun\<close> within
  \<open>dijkstra_cost\<close>.\<close>

lemmas wdijkstra_llvm = llvm_costed_refinement[OF wdijkstra_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wdijkstra_val]

definition tdrun_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tdrun_bound n m = 2 * n + 6 + (2 * m + 1) * (14 * floor_log (m + 2) + 32)"

lemma dloop_P_scale: "dloop_P c \<le> (floor_log c + 1) *m dloop_P 0"
  unfolding dloop_P_def costmult_add_distrib
  by (intro acost_add_mono_nat acost_le_scale pop_cost_scale) simp_all

lemma dloop_R_scale: "dloop_R c \<le> (floor_log c + 1) *m dloop_R 0"
  unfolding dloop_R_def relax_cost_def costmult_add_distrib
  by (intro acost_add_mono_nat acost_le_scale push_cost_scale) simp_all

definition Kd :: "(char list, nat) acost" where
  "Kd = cost'_narray_new 1 + cost'_narray_new 1 + cost'_narray_new 1 + cost'_narray_new 1
     + cost ''load'' 1 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + cost ''store'' 1
     + cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1
     + push_cost 0 + dloop_P 0 + (dloop_R 0 + dloop_P 0)"

lemma dijkstra_cost_bound: "dijkstra_cost n m \<le> tdrun_bound n m *m Kd"
proof -
  define T where "T = tdrun_bound n m"
  define L where "L = floor_log (Suc m)"
  define L' where "L' = floor_log (m + 2)"
  have LL: "L \<le> L'" unfolding L_def L'_def by (rule floor_log_le_iff) simp
  have a: "(2 * m + 1) * 32 \<le> (2 * m + 1) * (14 * L' + 32)" by (rule mult_le_mono2) simp
  have T1: "2 * n + 6 + (2 * m + 1) * 32 \<le> T" unfolding T_def tdrun_bound_def L'_def[symmetric] using a by linarith
  then have Tn: "n \<le> T" "Suc m \<le> T" "1 \<le> T" by simp_all
  have b: "m * (L + 1) \<le> (2 * m + 1) * (14 * L' + 32)" by (rule mult_le_mono) (use LL in simp_all)
  have T2: "m * (L + 1) \<le> T" unfolding T_def tdrun_bound_def L'_def[symmetric] using b by linarith
  have c: "L + 1 \<le> (2 * m + 1) * (14 * L' + 32)"
    using mult_le_mono[of 1 "2 * m + 1" "L + 1" "14 * L' + 32"] LL by simp
  have T3: "L + 1 \<le> T" unfolding T_def tdrun_bound_def L'_def[symmetric] using c by linarith
  have P: "push_cost (Suc m) \<le> T *m push_cost 0"
    using push_cost_scale[of "Suc m"] costmult_mono_left[OF T3, of "push_cost 0"] unfolding L_def
    by (rule acost_le_trans_nat)
  have D: "dloop_P (Suc m) \<le> T *m dloop_P 0"
    using dloop_P_scale[of "Suc m"] costmult_mono_left[OF T3, of "dloop_P 0"] unfolding L_def
    by (rule acost_le_trans_nat)
  have R: "m *m dloop_R (Suc m) \<le> T *m dloop_R 0"
  proof -
    have "m *m dloop_R (Suc m) \<le> m *m ((L + 1) *m dloop_R 0)"
      unfolding L_def by (rule costmult_mono_right[OF dloop_R_scale])
    also have "\<dots> = (m * (L + 1)) *m dloop_R 0" by (rule costmult_assoc)
    also have "\<dots> \<le> T *m dloop_R 0" by (rule costmult_mono_left[OF T2])
    finally show ?thesis .
  qed
  have D': "m *m dloop_P (Suc m) \<le> T *m dloop_P 0"
  proof -
    have "m *m dloop_P (Suc m) \<le> m *m ((L + 1) *m dloop_P 0)"
      unfolding L_def by (rule costmult_mono_right[OF dloop_P_scale])
    also have "\<dots> = (m * (L + 1)) *m dloop_P 0" by (rule costmult_assoc)
    also have "\<dots> \<le> T *m dloop_P 0" by (rule costmult_mono_left[OF T2])
    finally show ?thesis .
  qed
  show ?thesis
    unfolding T_def[symmetric] dijkstra_cost_def Kd_def costmult_add_distrib
    by (intro acost_add_mono_nat cost_le_scale P D R D') (use Tn in simp_all)
qed
lemma wfR2_Kd: "wfR2 Kd"
  unfolding Kd_def dloop_R_def dloop_P_def for_it_cost_def settle_fix_def for_exit_cost_def body_fix_def
      push_cost_def up_iter_cost_def up_body_cost_def swap_cost_def
  by (simp add: wfR2_relax_cost wfR2_pop_cost wfR2_costmult)

lemma final_pass:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr"
  shows "wdijkstra_prog TYPE('l) n st to sc pr \<le>
    SPECT (emb (\<lambda>(lab,fin). drun n st to sc pr = Some (lab,fin,[]))
       (lift_acost (tdrun_bound n (length to) *m Kd)))"
  by (rule spec_weaken[OF wdijkstra_val[OF pre] dijkstra_cost_bound])

lemmas final_pass_llvm = llvm_costed_refinement[OF
   wdijkstra_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] final_pass]

ML_val \<open>if null (Thm_Deps.all_oracles @{thms final_pass_llvm}) then () else error "Oracle"\<close>

end
