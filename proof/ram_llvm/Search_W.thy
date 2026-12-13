section \<open>Loop bounds and the guard for relaxing one edge\<close>
theory Search_W
  imports Word_Operations
begin

definition fstate :: "('x \<Rightarrow> 's::mag \<Rightarrow> 's tick) \<Rightarrow> 'x list \<Rightarrow> 's \<Rightarrow> nat \<Rightarrow> 's" where
  "fstate f xs s i = fold (\<lambda>x s. tval (f x s)) (take i xs) s"

lemma fstate_0 [simp]: "fstate f xs s 0 = s" by (simp add: fstate_def)

lemma fstate_Suc: "i < length xs \<Longrightarrow> fstate f xs s (Suc i) = tval (f (xs ! i) (fstate f xs s i))"
  by (simp add: fstate_def take_Suc_conv_app_nth)

lemma fstate_Cons: "fstate f (x # xs) s (Suc i) = fstate f xs (tval (f x s)) i"
  by (simp add: fstate_def)

lemma sum_upt_Suc_shift: "sum_list (map h [0..<Suc n]) = (h 0 :: nat) + sum_list (map (\<lambda>i. h (Suc i)) [0..<n])"
  by (induction n) simp_all

lemma sum_list_costmult_le:
  assumes "\<And>i. i \<in> set I \<Longrightarrow> (A i :: (char list, nat) acost) \<le> B i *m K"
  shows "sum_list (map A I) \<le> sum_list (map B I) *m K"
  using assms
proof (induction I)
  case Nil then show ?case by (simp add: acost_le_refl)
next
  case (Cons a I)
  have "A a + sum_list (map A I) \<le> B a *m K + sum_list (map B I) *m K"
    by (rule acost_add_mono_nat) (use Cons in auto)
  then show ?case by (simp add: costmult_add_left)
qed

subsection \<open>A nonnegative integer as a natural\<close>

definition wnat :: "int \<Rightarrow> (nat, ecost) nrest" where "wnat x = RETURN (nat x)"

lemma wnat_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, wnat) \<in> [\<lambda>x. 0 \<le> x]\<^sub>a (sint_assn' TYPE('l::len2))\<^sup>k \<rightarrow> snat_assn' TYPE('l)"
  unfolding wnat_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

sepref_register wnat

primrec tfold0 :: "('x \<Rightarrow> 's::mag \<Rightarrow> 's tick) \<Rightarrow> 'x list \<Rightarrow> 's \<Rightarrow> 's tick" where
  "tfold0 f [] s = tret s"
| "tfold0 f (x # xs) s = do { s' \<leftarrow> f x s; tfold0 f xs s' }"

lemma tfold0_val: "tval (tfold0 f xs s) = fold (\<lambda>x s. tval (f x s)) xs s"
  by (induction xs arbitrary: s) simp_all

lemma tfold0_time:
  "ttime (tfold0 f xs s) = sum_list (map (\<lambda>i. ttime (f (xs ! i) (fstate f xs s i))) [0..<length xs])"
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case unfolding length_Cons sum_upt_Suc_shift using Cons.IH[of "tval (f x s)"] by (simp add: fstate_Cons)
qed

lemma fstate_length0: "fstate f xs s (length xs) = tval (tfold0 f xs s)"
  by (simp add: fstate_def tfold0_val)

lemma upt_shift_nth: "i \<le> j \<Longrightarrow> k < j - i \<Longrightarrow> [i..<j] ! k = i + k" by simp

lemma wfor_tfold0:
  fixes f :: "nat \<Rightarrow> 's::mag \<Rightarrow> 's tick" and q :: "nat \<Rightarrow> 't \<Rightarrow> ('t, ecost) nrest"
  fixes R :: "nat \<Rightarrow> 't \<Rightarrow> 's \<Rightarrow> bool"
  assumes ij: "i \<le> j" "j < max_snat LENGTH('l::len2)" and R0: "R 0 t0 s0" and wf: "wfR2 K0"
    and body: "\<And>k t. k < j - i \<Longrightarrow> R k t (fstate f [i..<j] s0 k)
       \<Longrightarrow> simr (R (Suc k)) K0 (f (i + k) (fstate f [i..<j] s0 k)) (q (i + k) t)"
    and pos: "\<And>k. k < j - i \<Longrightarrow> 0 < ttime (f (i + k) (fstate f [i..<j] s0 k))"
    and K: "K0 + for_it_cost \<le> K"
  shows "wfor TYPE('l) i j q t0 \<le> SPECT (emb (\<lambda>t. R (j - i) t (tval (tfold0 f [i..<j] s0)))
      (lift_acost (ttime (tfold0 f [i..<j] s0) *m K + for_exit_cost)))"
proof -
  define st where "st = (\<lambda>e. fstate f [i..<j] s0 (e - i))"
  define C where "C = (\<lambda>e. ttime (f e (st e)) *m K0)"
  define I where "I = (\<lambda>e t. i \<le> e \<and> R (e - i) t (st e))"
  have L: "wfor TYPE('l) i j q t0 \<le> SPECT (emb (I j) (lift_acost (sum_list (map (\<lambda>e. C e + for_it_cost) [i..<j]) + for_exit_cost)))"
  proof (rule wfor_rule)
    show "i \<le> j" "j < max_snat LENGTH('l)" by (rule ij(1), rule ij(2))
    show "I i t0" using R0 by (simp add: I_def st_def)
    show "wfR2 (C e)" for e unfolding C_def by (rule wfR2_costmult[OF wf])
  next
    fix e t assume e: "i \<le> e" "e < j" and It: "I e t"
    define k where "k = e - i"
    have ek: "e = i + k" "k < j - i" using e by (simp_all add: k_def)
    have Rt: "R k t (fstate f [i..<j] s0 k)" using It by (simp add: I_def st_def k_def)
    have S: "fstate f [i..<j] s0 (Suc k) = tval (f e (fstate f [i..<j] s0 k))"
      using fstate_Suc[of k "[i..<j]" f s0] ek by simp
    have "q e t \<le> SPECT (emb (\<lambda>t'. R (Suc k) t' (tval (f e (fstate f [i..<j] s0 k)))) (lift_acost (C e)))"
      using body[OF ek(2) Rt] by (simp add: simr_def C_def st_def ek(1))
    moreover have "I (Suc e) t'" if "R (Suc k) t' (tval (f e (fstate f [i..<j] s0 k)))" for t'
    proof -
      have "Suc e - i = Suc k" using e(1) by (simp add: k_def)
      then show ?thesis using that e(1) by (simp add: I_def st_def S)
    qed
    ultimately show "q e t \<le> SPECT (emb (I (Suc e)) (lift_acost (C e)))"
      by (auto simp: le_fun_def emb'_def elim!: order_trans)
  qed
  have P: "C e + for_it_cost \<le> ttime (f e (st e)) *m K" if "e \<in> set [i..<j]" for e
  proof -
    have e: "i \<le> e" "e - i < j - i" using that by auto
    have p: "1 \<le> ttime (f e (st e))" using pos[OF e(2)] e(1) by (simp add: st_def)
    have "C e + for_it_cost \<le> ttime (f e (st e)) *m K0 + ttime (f e (st e)) *m for_it_cost"
      unfolding C_def by (rule acost_add_mono_nat[OF acost_le_refl acost_le_scale[OF p]])
    also have "\<dots> = ttime (f e (st e)) *m (K0 + for_it_cost)" by (simp add: costmult_add_distrib)
    also have "\<dots> \<le> ttime (f e (st e)) *m K" by (rule costmult_mono_right[OF K])
    finally show ?thesis .
  qed
  have T: "sum_list (map (\<lambda>e. ttime (f e (st e))) [i..<j]) = ttime (tfold0 f [i..<j] s0)"
  proof -
    have "[i..<j] = map (\<lambda>k. k + i) [0..<j - i]" using ij(1) by (simp add: map_add_upt)
    then have "sum_list (map (\<lambda>e. ttime (f e (st e))) [i..<j])
        = sum_list (map (\<lambda>k. ttime (f (i + k) (fstate f [i..<j] s0 k))) [0..<j - i])"
      by (simp add: st_def comp_def add.commute)
    also have "\<dots> = ttime (tfold0 f [i..<j] s0)" unfolding tfold0_time length_upt
      by (intro arg_cong[where f = sum_list] map_cong) auto
    finally show ?thesis .
  qed
  have "sum_list (map (\<lambda>e. C e + for_it_cost) [i..<j]) \<le> ttime (tfold0 f [i..<j] s0) *m K"
    unfolding T[symmetric] by (rule sum_list_costmult_le[OF P])
  then have "sum_list (map (\<lambda>e. C e + for_it_cost) [i..<j]) + for_exit_cost \<le> ttime (tfold0 f [i..<j] s0) *m K + for_exit_cost"
    by (rule acost_add_mono_nat[OF _ acost_le_refl])
  with L have L': "wfor TYPE('l) i j q t0 \<le> SPECT (emb (I j) (lift_acost (ttime (tfold0 f [i..<j] s0) *m K + for_exit_cost)))"
    by (rule spec_weaken)
  have Ij: "R (j - i) t (tval (tfold0 f [i..<j] s0))" if "I j t" for t
  proof -
    have "fstate f [i..<j] s0 (length [i..<j]) = tval (tfold0 f [i..<j] s0)" by (rule fstate_length0)
    then show ?thesis using that by (simp add: I_def st_def)
  qed
  show ?thesis using L' by (rule order_trans) (simp add: le_fun_def emb'_def Ij)
qed

definition wrguard :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> (bool \<times> int \<times> nat, ecost) nrest" where
  "wrguard T to eid cst ua cap t a e lab seen = doN {
     u \<leftarrow> mop_array_nth to e;
     i \<leftarrow> mop_array_nth eid e;
     ci \<leftarrow> mop_array_nth cst i;
     pos \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 ci;
     l \<leftarrow> MIf pos (RETURN ci) (RETURN 0);
     ai \<leftarrow> wint a;
     ASSERT (ai + l \<in> sints LENGTH('l));
     nk \<leftarrow> SPECc2 ''add'' (+) ai l;
     okv \<leftarrow> mop_array_nth ua u;
     le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) nk cap;
     su \<leftarrow> mop_array_nth seen u;
     old \<leftarrow> SPECc2 ''icmp_eq'' (=) su t;
     lu \<leftarrow> mop_array_nth lab u;
     better \<leftarrow> SPECc2 ''icmp_slt'' (<) nk lu;
     nold \<leftarrow> SPECc1 ''add'' Not old;
     upd \<leftarrow> SPECc2 ''or'' (\<or>) nold better;
     g1 \<leftarrow> SPECc2 ''and'' (\<and>) le upd;
     g \<leftarrow> SPECc2 ''and'' (\<and>) okv g1;
     RETURN (g, nk, u) }"

sepref_register "wrguard TYPE('l::len2)"

sepref_def wrguard_impl is "uncurry9 (PR_CONST (wrguard TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wrguard_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition rg_cost :: "(char list, nat) acost" where
  "rg_cost = cost ''load'' 6 + cost ''ofs_ptr'' 6 + cost ''icmp_slt'' 2 + cost ''if'' 1 + cost ''add'' 2
     + cost ''icmp_sle'' 1 + cost ''icmp_eq'' 1 + cost ''or'' 1 + cost ''and'' 2"

context bsearch
begin

lemma wrguard_spec:
  assumes e: "e < length to" and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u"
    and lens: "length lab = N" "length seen = N" and nk: "int a + blen e \<in> sints LENGTH('l::len2)"
  shows "wrguard TYPE('l) to eid cst ua cap t a e lab seen \<le> SPECT (emb (\<lambda>(g, nk, u). u = to ! e \<and> nk = int a + blen e
      \<and> g = (ok (to ! e) \<and> int a + blen e \<le> cap \<and> (seen ! (to ! e) \<noteq> t \<or> int a + blen e < lab ! (to ! e))))
      (lift_acost rg_cost))"
proof -
  have u: "to ! e < N" "e < length eid" "eid ! e < length cst" using heads[OF e] csr(4) e by simp_all
  show ?thesis
    unfolding wrguard_def mop_array_nth_def mop_list_get_def SPECc2_def SPECc1_def wint_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule emb_leI)
      subgoal using ua u by (simp add: blen_def)
      unfolding rg_cost_def lift_acost_propagate lift_acost_cost
      apply sc_solve by (simp add: one_enat_def numeral_eq_enat)
    subgoal using u lens by simp
    subgoal using u lens by simp
    subgoal using u ua by simp
    subgoal using nk by (simp add: blen_def)
    subgoal
      apply (rule emb_leI)
      subgoal using ua u by (simp add: blen_def)
      unfolding rg_cost_def lift_acost_propagate lift_acost_cost
      apply sc_solve by (simp add: one_enat_def numeral_eq_enat)
    using e u ua lens nk by (simp_all add: blen_def)
qed

end

end
