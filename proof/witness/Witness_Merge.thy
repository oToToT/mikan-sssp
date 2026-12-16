section \<open>The labels of a failed merge\<close>
theory Witness_Merge
  imports Witness_Cases "Mikan_Scaling_Model.Region_Trial"
begin

text \<open>\<open>merge\<close> reports \<open>NegCycle\<close> without its labels. \<open>fail_from\<close> repeats
  its rounds and keeps the labels of the failing closure or sweep, with
  the positions where a trace may start: those below the floor, or, when
  the rounds run out, those that the last sweep lowered.\<close>

context merge_ctx
begin

fun fail_from :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<times> nat set" where
  "fail_from 0 prev labels = (labels, {u. u < n \<and> labels ! u < prev ! u})"
| "fail_from (Suc k) prev labels = (let l1 = closure labels in
     if \<exists>u<n. l1 ! u < floor then (l1, {u. u < n \<and> l1 ! u < floor}) else
     let l2 = sweep l1 in if \<exists>u<n. l2 ! u < floor then (l2, {u. u < n \<and> l2 ! u < floor}) else
     if l2 = l1 then (l1, {}) else fail_from k l1 l2)"

definition merge_failure :: "int list \<times> nat set" where
  "merge_failure = fail_from (Suc (min bound (n - 1))) (replicate n 0) (replicate n 0)"

end

context merge_graph
begin

subsection \<open>Every lowered label has a tight edge\<close>

text \<open>A label that the closure lowers is the end of a copy walk with at
  least one arc. The prefix before its last arc bounds the label at the
  tail of that arc, and the offsets cancel.\<close>

lemma closure_supported:
  assumes I: "linv ls" and s: "supported E cw P (lf ls)"
  shows "supported E cw P (lf (closure ls))"
proof -
  have b: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0" using I by (auto simp: linv_def)
  obtain key where c: "length key = K"
    "\<And>i. i < K \<Longrightarrow> \<exists>s p. s < K \<and> is_arc_walk (dial.carcs K down) s p i \<and> key ! i = key0_of ls ! s + walk_weight p"
    "\<And>i s p. i < K \<Longrightarrow> s < K \<Longrightarrow> is_arc_walk (dial.carcs K down) s p i \<Longrightarrow> key ! i \<le> key0_of ls ! s + walk_weight p"
    "length (closure ls) = n"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u \<le> ls ! u"
    "\<And>u i. u < n \<Longrightarrow> i < K \<Longrightarrow> orig ! i = u \<Longrightarrow> closure ls ! u \<le> key ! i + off ! i"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u = ls ! u \<or> (\<exists>i<K. orig ! i = u \<and> closure ls ! u = key ! i + off ! i)"
    using closure_props[OF b] by blast
  have k0: "key0_of ls ! s = ls ! (orig ! s) - off ! s" if "s < K" for s using that by (simp add: key0_of_def)
  show ?thesis
  proof (rule supported_lower[OF s])
    show "\<forall>v\<in>P. lf (closure ls) v \<le> lf ls v" using c(5) vs_index by (auto simp: lf_def P_def)
    show "\<forall>v\<in>P. lf (closure ls) v < lf ls v \<longrightarrow> (\<exists>u. tight E cw P (lf (closure ls)) u v)"
    proof (intro ballI impI)
      fix v assume v: "v \<in> P" and lt: "lf (closure ls) v < lf ls v"
      have u: "index ! v < n" "vs ! (index ! v) = v" using vs_index v by (auto simp: P_def)
      obtain i where i: "i < K" "orig ! i = index ! v" "closure ls ! (index ! v) = key ! i + off ! i"
        using c(7)[OF u(1)] lt by (auto simp: lf_def)
      obtain s p where sp: "s < K" "is_arc_walk (dial.carcs K down) s p i" "key ! i = key0_of ls ! s + walk_weight p"
        using c(2)[OF i(1)] by blast
      have "p \<noteq> []"
      proof
        assume p0: "p = []"
        then have "s = i" using sp(2) by simp
        then show False using lt i sp(3) k0[OF i(1)] p0 by (simp add: lf_def walk_weight_def)
      qed
      then obtain q a b w where pq: "p = q @ [(a, b, w)]" by (metis prod_cases3 rev_exhaust)
      have arc: "is_arc_walk (dial.carcs K down) s q a" "(a, b, w) \<in> set (dial.carcs K down)" "b = i"
        using sp(2) unfolding pq walk_snoc_iff by auto
      have a: "a < K" "(b, w) \<in> set (down ! a)" using arc(2) carcs_mem by auto
      note av = arc_vertex[OF a]
      have ka: "key ! a \<le> key0_of ls ! s + walk_weight q" by (rule c(3)[OF a(1) sp(1) arc(1)])
      have oa: "orig ! a < n" "vx a \<in> P" "index ! (vx a) = orig ! a" using copy_vertex[OF a(1)] vx_P[OF a(1)] by auto
      have ca: "closure ls ! (orig ! a) \<le> key ! a + off ! a" by (rule c(6)[OF oa(1) a(1) refl])
      have vi: "vx i = v" using i(2) u(2) by (simp add: vx_def)
      have wp: "walk_weight p = walk_weight q + w" by (simp add: pq walk_weight_def)
      have "lf (closure ls) (vx a) + cw (vx a) v \<le> lf (closure ls) v"
        using ka ca av(3) i(3) sp(3) wp arc(3) vi oa(3) by (simp add: lf_def)
      then have "tight E cw P (lf (closure ls)) (vx a) v" using av(2) arc(3) vi oa(2) by (simp add: tight_def)
      then show "\<exists>u. tight E cw P (lf (closure ls)) u v" by blast
    qed
  qed
qed

lemma sweep_supported:
  assumes l1: "length l1 = n" and s: "supported E cw P (lf l1)"
  shows "supported E cw P (lf (sweep l1))"
proof (rule supported_lower[OF s])
  note sw = sweep_valid(2)[OF l1]
  show "\<forall>v\<in>P. lf (sweep l1) v \<le> lf l1 v" using sw unfolding sweep_ok_def by blast
  show "\<forall>v\<in>P. lf (sweep l1) v < lf l1 v \<longrightarrow> (\<exists>u. tight E cw P (lf (sweep l1)) u v)"
  proof (intro ballI impI)
    fix v assume v: "v \<in> P" and lt: "lf (sweep l1) v < lf l1 v"
    obtain u where u: "u \<in> P" "(u, v) \<in> E" "lf (sweep l1) v = lf l1 u + cw u v"
      using sw v lt unfolding sweep_ok_def by force
    have "lf (sweep l1) u \<le> lf l1 u" using sw u(1) unfolding sweep_ok_def by blast
    then show "\<exists>u. tight E cw P (lf (sweep l1)) u v" using u by (intro exI[of _ u]) (simp add: tight_def)
  qed
qed

subsection \<open>The failing round\<close>

lemma fail_from_cases:
  "linv ls \<Longrightarrow> supported E cw P (lf ls) \<Longrightarrow> rounds_from k ls = NegCycle \<Longrightarrow>
   (snd (fail_from k prev ls) \<noteq> {} \<and> length (fst (fail_from k prev ls)) = n
      \<and> (\<forall>u<n. fst (fail_from k prev ls) ! u \<le> 0) \<and> supported E cw P (lf (fst (fail_from k prev ls)))
      \<and> (\<forall>u\<in>snd (fail_from k prev ls). u < n \<and> fst (fail_from k prev ls) ! u < floor))
   \<or> ((\<forall>r<k. linv (iter r ls)) \<and> supported E cw P (lf (iter k ls)) \<and> (\<forall>u<n. iter k ls ! u \<le> 0)
      \<and> length (iter k ls) = n
      \<and> fail_from k prev ls = (iter k ls, {u. u < n \<and> iter k ls ! u < (if k = 0 then prev else closure (iter (k - 1) ls)) ! u})
      \<and> (0 < k \<longrightarrow> (\<exists>u<n. iter k ls ! u < closure (iter (k - 1) ls) ! u)))"
proof (induction k arbitrary: ls prev)
  case 0
  then show ?case by (auto simp: iter_def linv_def)
next
  case (Suc k)
  have I: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0" using Suc.prems(1) by (auto simp: linv_def)
  define l1 where "l1 = closure ls"
  have c: "length l1 = n" "\<And>u. u < n \<Longrightarrow> l1 ! u \<le> ls ! u"
    using closure_props[OF I] unfolding l1_def by metis+
  have s1: "supported E cw P (lf l1)" using closure_supported[OF Suc.prems(1,2)] by (simp add: l1_def)
  have n1: "\<forall>u<n. l1 ! u \<le> 0" using c(2) I(2) by (meson order_trans)
  show ?case
  proof (cases "\<exists>u<n. l1 ! u < floor")
    case True
    have "fail_from (Suc k) prev ls = (l1, {u. u < n \<and> l1 ! u < floor})" using True by (simp add: l1_def Let_def)
    then show ?thesis using True c(1) n1 s1 by auto
  next
    case nf1: False
    have L1: "length l1 = n" "\<And>u. u < n \<Longrightarrow> floor \<le> l1 ! u \<and> l1 ! u \<le> 0" using c n1 nf1 by auto
    define l2 where "l2 = sweep l1"
    have len2: "length l2 = n" using sweep_valid(1)[OF L1(1)] by (simp add: l2_def)
    have s2: "supported E cw P (lf l2)" using sweep_supported[OF L1(1) s1] by (simp add: l2_def)
    note sw = sweep_valid(2)[OF L1(1)]
    have le2: "l2 ! u \<le> l1 ! u" if "u < n" for u
    proof -
      have "vs ! u \<in> P" "index ! (vs ! u) = u" using that idx by (simp_all add: P_def n_def)
      then show ?thesis using sw unfolding sweep_ok_def lf_def l2_def by fastforce
    qed
    have n2: "\<forall>u<n. l2 ! u \<le> 0" using le2 n1 by (meson order_trans)
    show ?thesis
    proof (cases "\<exists>u<n. l2 ! u < floor")
      case True
      have "fail_from (Suc k) prev ls = (l2, {u. u < n \<and> l2 ! u < floor})"
        using True nf1 by (auto simp: l1_def[symmetric] l2_def[symmetric] Let_def)
      then show ?thesis using True len2 n2 s2 by auto
    next
      case nf2: False
      show ?thesis
      proof (cases "l2 = l1")
        case True
        then have "rounds_from (Suc k) ls = Return l1"
          using nf1 nf2 by (auto simp: l1_def[symmetric] l2_def[symmetric] Let_def)
        then show ?thesis using Suc.prems(3) by simp
      next
        case False
        have w1: "witnessed l1" using witnessed_closure[OF Suc.prems(1)] by (simp add: l1_def)
        have w2: "witnessed l2" using witnessed_sweep[OF L1(1) w1] by (simp add: l2_def)
        have L2: "linv l2" using len2 nf2 le2 L1(2) w2 unfolding linv_def by (meson not_less order_trans)
        have rf: "rounds_from (Suc k) ls = rounds_from k l2"
          using nf1 nf2 False by (auto simp: l1_def[symmetric] l2_def[symmetric] Let_def)
        have ff: "fail_from (Suc k) prev ls = fail_from k l1 l2"
          using nf1 nf2 False by (auto simp: l1_def[symmetric] l2_def[symmetric] Let_def)
        have it: "iter (Suc r) ls = iter r l2" for r
          unfolding iter_def funpow_Suc_right comp_def by (simp add: l1_def l2_def)
        have cl: "closure (iter k ls) = (if k = 0 then l1 else closure (iter (k - 1) l2))"
          using it[of "k - 1"] by (cases k) (simp_all add: iter_def l1_def)
        have drop: "\<exists>u<n. l2 ! u < l1 ! u"
        proof -
          obtain u where "u < n" "l2 ! u \<noteq> l1 ! u" using False len2 L1(1) nth_equalityI by metis
          then show ?thesis using le2 by (meson le_less)
        qed
        have lin: "\<forall>r<Suc k. linv (iter r ls)" if "\<forall>r<k. linv (iter r l2)"
        proof (intro allI impI)
          fix r assume "r < Suc k"
          then show "linv (iter r ls)" using that Suc.prems(1) it by (cases r) (simp_all add: iter_def)
        qed
        note IH = Suc.IH[OF L2 s2 Suc.prems(3)[unfolded rf], of l1]
        show ?thesis using IH
        proof
          assume a: "snd (fail_from k l1 l2) \<noteq> {} \<and> length (fst (fail_from k l1 l2)) = n
            \<and> (\<forall>u<n. fst (fail_from k l1 l2) ! u \<le> 0) \<and> supported E cw P (lf (fst (fail_from k l1 l2)))
            \<and> (\<forall>u\<in>snd (fail_from k l1 l2). u < n \<and> fst (fail_from k l1 l2) ! u < floor)"
          then show ?thesis unfolding ff by blast
        next
          assume b: "(\<forall>r<k. linv (iter r l2)) \<and> supported E cw P (lf (iter k l2)) \<and> (\<forall>u<n. iter k l2 ! u \<le> 0)
            \<and> length (iter k l2) = n
            \<and> fail_from k l1 l2 = (iter k l2, {u. u < n \<and> iter k l2 ! u < (if k = 0 then l1 else closure (iter (k - 1) l2)) ! u})
            \<and> (0 < k \<longrightarrow> (\<exists>u<n. iter k l2 ! u < closure (iter (k - 1) l2) ! u))"
          have dk: "\<exists>u<n. iter (Suc k) ls ! u < closure (iter k ls) ! u"
          proof (cases k)
            case 0 then show ?thesis using drop by (simp add: iter_def l1_def l2_def)
          next
            case (Suc k') then show ?thesis using b it cl by simp
          qed
          have "fail_from (Suc k) prev ls = (iter (Suc k) ls, {u. u < n \<and> iter (Suc k) ls ! u < closure (iter k ls) ! u})"
            using b unfolding ff it cl by simp
          then show ?thesis using b lin dk unfolding it by simp
        qed
      qed
    qed
  qed
qed

subsection \<open>The witness\<close>

text \<open>With the cover and cap of \<open>stage_merge_returns\<close>, every start
  position of a failed merge gives a trace that closes.\<close>

theorem merge_witness:
  assumes n1: "1 \<le> n" and neg: "merge = NegCycle"
    and X: "finite X" "call_inv E cw X d" "P \<subseteq> X"
    and cov: "covers P cs'" and bc: "breaks_cost E cw P cs' t" and cap: "2 * d \<le> Suc bound * t"
  shows "snd merge_failure \<noteq> {} \<and>
    (\<forall>u\<in>snd merge_failure. u < n \<and> closes E cw P (lf (fst merge_failure)) (vs ! u))"
proof -
  define ls0 where "ls0 = replicate n (0::int)"
  define K where "K = min (Suc bound) n"
  have k: "Suc (min bound (n - 1)) = K" using n1 by (simp add: K_def)
  have K1: "1 \<le> K" using n1 by (simp add: K_def)
  have mg: "merge = rounds_from K ls0" unfolding merge_def ls0_def k ..
  have mf: "merge_failure = fail_from K ls0 ls0" unfolding merge_failure_def ls0_def k ..
  have z: "lf ls0 v = 0" if "v \<in> P" for v using that vs_index by (simp add: lf_def ls0_def P_def)
  have s0: "supported E cw P (lf ls0)" by (simp add: supported_def z)
  note fc = fail_from_cases[OF linv_zero[folded ls0_def] s0 neg[unfolded mg], of ls0]
  have fin: "finite P" by (simp add: P_def)
  have lower: "\<forall>(u, v)\<in>E. -2 \<le> cw u v" using lowc by auto
  have lfv: "lf l (vs ! u) = l ! u" if "u < n" for l u using idx[OF that] by (simp add: lf_def)
  have vsP: "vs ! u \<in> P" if "u < n" for u using that by (simp add: P_def n_def)
  have nonpos: "\<forall>v\<in>P. lf l v \<le> 0" if "\<forall>u<n. l ! u \<le> 0" for l using that vs_index by (auto simp: lf_def P_def)
  from fc show ?thesis
  proof
    assume a: "snd (fail_from K ls0 ls0) \<noteq> {} \<and> length (fst (fail_from K ls0 ls0)) = n
      \<and> (\<forall>u<n. fst (fail_from K ls0 ls0) ! u \<le> 0) \<and> supported E cw P (lf (fst (fail_from K ls0 ls0)))
      \<and> (\<forall>u\<in>snd (fail_from K ls0 ls0). u < n \<and> fst (fail_from K ls0 ls0) ! u < floor)"
    have "closes E cw P (lf (fst merge_failure)) (vs ! u)" if u: "u \<in> snd merge_failure" for u
    proof -
      have "u < n" "fst merge_failure ! u < floor" using a u by (simp_all add: mf)
      moreover have "floor = -2 * int (card P)" by (simp add: floor_def card_P)
      ultimately show ?thesis
        using floor_closes[OF fin _ nonpos vsP lower] a lfv by (simp add: mf)
    qed
    then show ?thesis using a by (simp add: mf)
  next
    assume b: "(\<forall>r<K. linv (iter r ls0)) \<and> supported E cw P (lf (iter K ls0)) \<and> (\<forall>u<n. iter K ls0 ! u \<le> 0)
      \<and> length (iter K ls0) = n
      \<and> fail_from K ls0 ls0 = (iter K ls0, {u. u < n \<and> iter K ls0 ! u < (if K = 0 then ls0 else closure (iter (K - 1) ls0)) ! u})
      \<and> (0 < K \<longrightarrow> (\<exists>u<n. iter K ls0 ! u < closure (iter (K - 1) ls0) ! u))"
    define L where "L r = lf (iter r ls0)" for r
    define M where "M r = lf (closure (iter r ls0))" for r
    have Ls: "L (Suc r) = lf (sweep (closure (iter r ls0)))" for r by (simp add: L_def iter_def)
    have run: "rounds E cw P cs' K L M"
      unfolding rounds_def
    proof (intro conjI ballI allI impI)
      fix v assume "v \<in> P"
      then show "L 0 v = 0" using z by (simp add: L_def iter_def)
    next
      fix r assume r: "r < K"
      have I: "linv (iter r ls0)" using b r by blast
      then have bd: "length (iter r ls0) = n" "\<And>u. u < n \<Longrightarrow> floor \<le> iter r ls0 ! u \<and> iter r ls0 ! u \<le> 0"
        by (auto simp: linv_def)
      show "closure_ok E cw P cs' (L r) (M r)" unfolding L_def M_def by (rule closure_valid[OF bd])
      show "sweep_ok E cw P (M r) (L (Suc r))" unfolding Ls M_def by (rule sweep_valid(2)[OF len_closure[OF I]])
    qed
    have KP: "K = min (Suc bound) (card P)" by (simp add: K_def card_P)
    have "closes E cw P (lf (fst merge_failure)) (vs ! u)" if u: "u \<in> snd merge_failure" for u
    proof -
      have u': "u < n" "iter K ls0 ! u < closure (iter (K - 1) ls0) ! u" using b u K1 by (simp_all add: mf)
      have dec: "L K (vs ! u) < M (K - 1) (vs ! u)" using u' lfv by (simp add: L_def M_def)
      have "closes E cw P (L K) (vs ! u)"
        by (rule merge_cap_closes[where l = "L K", OF fin _ _ vsP[OF u'(1)] lower run KP K1 dec cov bc cap X(2,3,1)])
          (use b nonpos in \<open>simp_all add: L_def\<close>)
      then show ?thesis using b by (simp add: mf L_def)
    qed
    moreover have "snd merge_failure \<noteq> {}" using b K1 by (auto simp: mf)
    moreover have "\<forall>u\<in>snd merge_failure. u < n" using b by (simp add: mf)
    ultimately show ?thesis by blast
  qed
qed

end

subsection \<open>The merge of the solver\<close>

context signed_rows
begin

definition combine_failure :: "nat list \<Rightarrow> region_labels list \<Rightarrow> nat \<Rightarrow> int list \<times> nat set" where
  "combine_failure vs ks b = merge_ctx.merge_failure st to eid cst vs (potential_ops.region vs (replicate N 0))
     (filter (\<lambda>z. fst z \<noteq> []) ks) b"

text \<open>Under the hypotheses of \<open>combine_labels\<close>, which the solver
  establishes for each merge, a failed merge has start positions, and the
  trace from each of them closes.\<close>

theorem combine_witness:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}"
    and kids: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) As ks"
    and ref: "padded_refinement E c t (set vs) As"
    and parent: "set vs\<subseteq>X" "finite X" "call_inv E c X d"
    and cap: "1\<le>t" "2*d\<le>Suc b*t"
    and neg: "combine vs ks b = NegCycle"
  shows "snd (combine_failure vs ks b) \<noteq> {} \<and> (\<forall>u\<in>snd (combine_failure vs ks b). u < length vs \<and>
    closes E c (set vs) (\<lambda>v. fst (combine_failure vs ks b) ! (potential_ops.region vs (replicate N 0) ! v)) (vs ! u))"
proof -
  have ne: "vs \<noteq> []" using neg by (auto simp: combine_def)
  let ?ks="filter (\<lambda>z. fst z\<noteq>[]) ks"
  let ?ix="potential_ops.region vs (replicate N 0)"
  have ix: "length ?ix=N" "\<And>i. i<length vs \<Longrightarrow> ?ix!(vs!i)=i"
    by (rule potential_ops.region_props[OF vs]; simp)+
  have labels: "\<forall>(us,ys)\<in>set ks. valid_region E c (set us) us ys" using kids
    by (induction rule: list_all2_induct) (auto simp: valid_region_def split: prod.splits)
  have sets: "map (set o fst) ks=As" using kids
    by (induction rule: list_all2_induct) (auto simp: valid_region_def split: prod.splits)
  have un: "\<Union>(set As)=set vs" using ref by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
  have sub: "set us\<subseteq>set vs" if "(us,ys)\<in>set ks" for us ys
  proof -
    have "set us\<in>set As" using imageI[OF that, of "set o fst"] by (simp only: sets[symmetric] set_map comp_apply fst_conv)
    then show ?thesis using un by blast
  qed
  have inside: "fst (?ks!j)\<noteq>[] \<and> set(fst(?ks!j))\<subseteq>set vs \<and>
      valid_region E c (set(fst(?ks!j))) (fst(?ks!j)) (snd(?ks!j))" if j: "j<length ?ks" for j
  proof -
    have mem: "?ks!j\<in>set ?ks" by (rule nth_mem[OF j])
    obtain us ys where pair: "?ks!j=(us,ys)" by (cases "?ks!j")
    from mem have k: "us\<noteq>[]" "(us,ys)\<in>set ks" by (simp_all add: pair)
    show ?thesis using k(1) bspec[OF labels k(2)] sub[OF k(2)] by (simp add: pair)
  qed
  interpret M: merge_graph N st to eid cst vs ?ix ?ks b E c
    apply unfold_locales
    apply (rule csr | rule heads | rule edge | rule incident | rule lower | rule vs | rule ix | assumption)+
    by (use inside in \<open>auto simp: merge_ctx.n_def merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def valid_region_def\<close>)
  have run: "combine vs ks b=M.merge" by (simp add: combine_def ne)
  have n: "1\<le>M.n" unfolding M.n_def using ne by (cases vs) auto
  have prune: "map (set o fst) ?ks = nonempty As" unfolding sets[symmetric] nonempty_def
    by (induction ks) auto
  have cs: "M.cs'=nonempty As" unfolding prune[symmetric] M.cs'_def M.cvs_def M.m_def
    by (rule nth_equalityI) simp_all
  have padded: "segment (nonempty As) Q" if "Correctness.walk E Q" "set Q \<subseteq> set vs" "posc c Q < t" for Q
    unfolding segment_nonempty by (rule padded_refinement_segment[OF ref that])
  have cov: "covers (set vs) (nonempty As)"
  proof (unfold covers_def, intro ballI)
    fix x assume "x \<in> set vs"
    then have "segment (nonempty As) [x]" using padded[of "[x]"] cap(1) by simp
    then show "\<exists>j<length (nonempty As). x \<in> (nonempty As) ! j" by (auto simp: segment_def)
  qed
  have bc: "breaks_cost E c (set vs) (nonempty As) t" using padded unfolding breaks_cost_def by fastforce
  note w = M.merge_witness[OF n neg[unfolded run] parent(2,3) parent(1)[folded M.P_def]
      cov[folded M.P_def cs] bc[folded M.P_def cs] cap(2)]
  have mf: "combine_failure vs ks b = M.merge_failure" by (simp add: combine_failure_def)
  show ?thesis using w unfolding mf M.P_def M.lf_def M.n_def by blast
qed

end

end
