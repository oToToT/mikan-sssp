section \<open>A four-probe minimum queue for dyadic arrivals\<close>
theory Aligned_Queue
  imports Veb_Queue
begin

text \<open>The bit belonging to a key is the largest power of two that
  divides it. Key zero is handled by its bucket alone.\<close>

definition qbit :: "nat \<Rightarrow> nat" where
  "qbit x = x - (x AND (x - 1))"

lemma qbit_zero [simp]: "qbit 0 = 0" by (simp add: qbit_def)

lemma qbit_even: "even ((2::nat)*x)" by simp

lemma qbit_odd: "qbit (2*x+1) = 1"
proof -
  have "((2*x+1) AND (2*x)) = 2*x"
    by (rule bit_eqI) (simp only: bit_and_iff add.commute[of _ 1] even_bit_succ_iff[OF qbit_even]; blast)
  then show ?thesis by (simp add: qbit_def)
qed

lemma qbit_double: "qbit (2*x) = 2*qbit x"
proof (cases "x=0")
  case True then show ?thesis by simp
next
  case False
  have eq: "2*x-1 = 1+2*(x-1)" using False by arith
  have "((2*x) AND (2*x-1)) = 2*(x AND (x-1))"
    unfolding eq
    by (rule bit_eqI) (simp only: bit_and_iff bit_double_iff even_bit_succ_iff[OF qbit_even]; blast)
  then show ?thesis by (simp add: qbit_def diff_mult_distrib2)
qed

lemma qbit_shape:
  assumes "x \<noteq> 0"
  obtains i k where "qbit x = 2^i" "x = 2^i * (2*k+1)"
proof -
  have "\<exists>i k. qbit x = 2^i \<and> x = 2^i * (2*k+1)" using assms
  proof (induction x rule: less_induct)
    case (less x)
    show ?case
    proof (cases "even x")
      case True
      then obtain y where y: "x = 2*y" by blast
      obtain i k where r: "qbit y = 2^i" "y = 2^i * (2*k+1)"
        using less.IH[of y] less.prems y by auto
      show ?thesis by (rule exI[of _ "Suc i"], rule exI[of _ k])
        (use r in \<open>simp only: y qbit_double power_Suc mult.assoc\<close>)
    next
      case False
      then obtain k where e: "x = 2*k+1" ..
      show ?thesis by (rule exI[of _ 0], rule exI[of _ k]) (simp only: e qbit_odd power_0 mult_1)
    qed
  qed
  then show ?thesis using that by blast
qed

lemma qbit_power: "qbit (2^i * (2*k+1)) = 2^i"
  by (induction i) (simp_all only: qbit_odd power_0 mult_1 power_Suc mult.assoc qbit_double)

lemma qbit_pos [simp]: "0 < qbit x \<longleftrightarrow> x \<noteq> 0"
proof (cases "x=0")
  case False then obtain i where "qbit x = 2^i" by (rule qbit_shape) blast
  then show ?thesis using False by simp
qed simp

lemma qbit_le: "qbit x \<le> x" by (simp add: qbit_def)

lemma qbit_dvd: "qbit x dvd x"
proof (cases "x=0")
  case False
  then obtain i k where q: "qbit x = 2^i" "x = 2^i * (2*k+1)" by (rule qbit_shape)
  then show ?thesis by simp
qed simp

lemma qbit_set: "bit (qbit x) i \<longleftrightarrow> qbit x = 2^i"
proof (cases "x=0")
  case False
  then obtain j k where q: "qbit x = 2^j" by (rule qbit_shape) blast
  show ?thesis by (simp only: q bit_exp_iff; auto)
qed simp

lemma qbit_active: "qbit x = 2^i \<Longrightarrow> bit x i"
proof -
  assume e: "qbit x = 2^i"
  have "x \<noteq> 0" by (rule ccontr) (use e in auto)
  then obtain j k where q: "qbit x = 2^j" "x = 2^j * (2*k+1)" by (rule qbit_shape)
  have "(2::nat)^i=2^j" using q(1) e by simp
  then have "i=j" by simp
  then show ?thesis by (simp add: q(2) bit_iff_odd)
qed

lemma bit_dvd_lower:
  assumes "(2::nat)^i dvd x" "bit x j"
  shows "i \<le> j"
proof -
  have "take_bit i x = 0" using assms(1) by (simp add: take_bit_eq_0_iff)
  then have "\<not> bit (take_bit i x) j" by simp
  then show ?thesis using assms(2) by (auto simp: bit_take_bit_iff)
qed

lemma qbit_min:
  assumes "bit x i"
  shows "qbit x dvd 2^i"
proof -
  have "x \<noteq> 0" by (rule notI) (use assms in simp)
  then obtain j where q: "qbit x = 2^j" by (rule qbit_shape) blast
  show ?thesis by (simp only: q; rule le_imp_power_dvd)
    (rule bit_dvd_lower[OF qbit_dvd[of x, unfolded q] assms])
qed

definition qwindow :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "qwindow t x \<longleftrightarrow> t \<le> x \<and> (x \<noteq> 0 \<longrightarrow> x < t + 4*qbit x)"

lemma arrival_window: "qwindow t (arrival t w)"
proof -
  let ?x = "arrival t w"
  have low: "t \<le> ?x" using arrival_lower[of t w] by arith
  have high: "?x < t + 4*qbit ?x" if nz: "?x \<noteq> 0"
  proof -
    obtain i where i: "grain w = 2^i" using grain_shape[of w] by blast
    obtain j where j: "qbit ?x = 2^j" by (rule qbit_shape[OF nz]) blast
    have dvd: "(2::nat)^i dvd ?x" unfolding arrival_def i by simp
    have "i \<le> j" by (rule bit_dvd_lower[OF dvd qbit_active[OF j]])
    then have "grain w \<le> qbit ?x" by (simp add: i j)
    then show ?thesis using arrival_upper[of t w] grain_four[of w] by arith
  qed
  show ?thesis unfolding qwindow_def using low high by blast
qed

definition qmask :: "nat \<Rightarrow> nat set \<Rightarrow> bool" where
  "qmask m S \<longleftrightarrow> (\<forall>i. bit m i \<longleftrightarrow> (\<exists>x\<in>S. qbit x = 2^i))"

lemma qmask_add: "qmask m S \<Longrightarrow> qmask (m OR qbit x) (insert x S)"
  unfolding qmask_def by (simp only: bit_or_iff qbit_set; blast)

lemma qmask_zero: "qmask m S \<Longrightarrow> m=0 \<longleftrightarrow> S \<subseteq> {0}"
proof
  assume m: "qmask m S" and z: "m=0"
  show "S \<subseteq> {0}"
  proof
    fix x assume x: "x \<in> S"
    show "x \<in> {0}"
    proof (rule ccontr)
      assume "x \<notin> {0}"
      then have "x \<noteq> 0" by simp
      then obtain i where "qbit x = 2^i" by (rule qbit_shape) blast
      then have "bit m i" using x m unfolding qmask_def by blast
      then show False by (simp add: z)
    qed
  qed
next
  assume m: "qmask m S" and sub: "S \<subseteq> {0}"
  show "m = 0" by (rule bit_eqI) (use m sub in \<open>auto simp: qmask_def\<close>)
qed

lemma qmask_witness:
  assumes m: "qmask m S" and nz: "m \<noteq> 0"
  obtains x where "x \<in> S" "x \<noteq> 0" "qbit x = qbit m"
proof -
  obtain i where i: "qbit m = 2^i" by (rule qbit_shape[OF nz]) blast
  obtain x where x: "x \<in> S" "qbit x = 2^i"
    using m qbit_active[OF i] unfolding qmask_def by blast
  have "x \<noteq> 0" by (rule ccontr) (use x in auto)
  then show ?thesis by (rule that[OF x(1)]) (simp add: i x(2))
qed

lemma qmask_divides:
  assumes "qmask m S" "x \<in> S"
  shows "qbit m dvd x"
proof (cases "x=0")
  case False
  then obtain i where i: "qbit x = 2^i" by (rule qbit_shape) blast
  have "bit m i" using assms i unfolding qmask_def by blast
  then show ?thesis by (rule dvd_trans[OF qbit_min qbit_dvd[of x, unfolded i]])
qed simp

text \<open>Among keys still in the queue after extraction at x, at most one
  other bucket can need the same bit.\<close>

lemma qbit_next:
  assumes x: "x \<noteq> 0"
  shows "qbit (x+2*qbit x) = qbit x"
proof -
  obtain i k where q: "qbit x = 2^i" "x = 2^i * (2*k+1)" by (rule qbit_shape[OF x])
  have "x+2*qbit x = 2^i * (2*Suc k+1)" by (simp only: q qbit_power; simp add: algebra_simps)
  then show ?thesis by (simp only: qbit_power q(1))
qed

lemma qbit_spacing:
  assumes x: "x \<noteq> 0" and gt: "x < y" and w: "qwindow x y" and same: "qbit y = qbit x"
  shows "y = x + 2*qbit x"
proof -
  have y: "y \<noteq> 0" using gt by arith
  obtain i k where a: "qbit x = 2^i" "x = 2^i * (2*k+1)" by (rule qbit_shape[OF x])
  obtain j l where b: "qbit y = 2^j" "y = 2^j * (2*l+1)" by (rule qbit_shape[OF y])
  have eq: "(2::nat)^j = 2^i" using a(1) b(1) same by simp
  have y': "y = 2^i * (2*l+1)" unfolding b(2) eq by simp
  have low: "k < l" using gt unfolding a(2) y' by simp
  have "y < x + 4*qbit x" using w same y unfolding qwindow_def by simp
  also have "\<dots> = 2^i*(2*(k+2)+1)" by (simp only: a qbit_power; simp add: algebra_simps)
  finally have high: "l < k+2" unfolding y' by (simp only: mult_less_cancel1 add_less_cancel_right; simp)
  have lk: "l = k+1" using low high by arith
  show ?thesis by (simp only: a y' lk qbit_power; simp add: algebra_simps)
qed

definition qdrop :: "nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat" where
  "qdrop m x S = (if x \<in> S \<or> x+2*qbit x \<in> S then m else m XOR qbit x)"

lemma qmask_drop:
  assumes mask: "qmask m (insert x S)" and w: "\<And>y. y \<in> S \<Longrightarrow> qwindow x y"
  shows "qmask (qdrop m x S) S"
proof -
  have same: "(\<exists>y\<in>S. qbit y = 2^i) \<longleftrightarrow> (x \<in> S \<or> x+2*qbit x \<in> S)"
    if a: "qbit x = 2^i" for i
  proof -
    have nz: "x \<noteq> 0" by (rule notI) (use a in simp)
    show ?thesis
    proof
      assume "\<exists>y\<in>S. qbit y = 2^i"
      then obtain y where y: "y \<in> S" "qbit y = qbit x" unfolding a by clarify
      have "x \<le> y" using w[OF y(1)] unfolding qwindow_def by blast
      then have "x=y \<or> y=x+2*qbit x"
        by (meson le_neq_implies_less qbit_spacing[OF nz _ w[OF y(1)] y(2)])
      then show "x \<in> S \<or> x+2*qbit x \<in> S" using y(1) by (elim disjE; simp_all)
    next
      assume "x \<in> S \<or> x+2*qbit x \<in> S"
      then show "\<exists>y\<in>S. qbit y = 2^i"
      proof
        assume x: "x \<in> S"
        show ?thesis by (rule bexI[OF _ x]) (rule a)
      next
        assume x: "x+2*qbit x \<in> S"
        show ?thesis by (rule bexI[OF _ x]) (rule trans[OF qbit_next[OF nz] a])
      qed
    qed
  qed
  have bm: "bit m i \<longleftrightarrow> qbit x = 2^i \<or> (\<exists>y\<in>S. qbit y=2^i)" for i
    using mask unfolding qmask_def by simp
  show ?thesis unfolding qmask_def qdrop_def
  proof
    fix i
    show "bit (if x \<in> S \<or> x+2*qbit x \<in> S then m else m XOR qbit x) i \<longleftrightarrow> (\<exists>y\<in>S. qbit y = 2^i)"
      by (cases "qbit x = 2^i"; cases "x \<in> S \<or> x+2*qbit x \<in> S") (simp_all only: if_True if_False bit_xor_iff qbit_set bm same simp_thms bit_exp_iff possible_bit_nat)
  qed
qed

subsection \<open>Finding the next nonempty bucket\<close>

lemma qbit_gap:
  fixes a x y :: nat
  assumes xp: "a dvd x" and yp: "a dvd y" and lt: "x < y"
  shows "x+a \<le> y"
proof -
  obtain i j where eq: "x=i*a" "y=j*a" using xp yp by (auto simp: dvd_def mult.commute)
  have "i < j" using lt unfolding eq by simp
  then have "(i+1)*a \<le> j*a" by (intro mult_le_mono1) simp
  then show ?thesis by (simp add: eq distrib_right)
qed

definition qphase :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "qphase a y k x \<longleftrightarrow> a dvd x \<and> x \<le> y \<and> y \<le> x + k*a"

lemma qmask_first:
  assumes mask: "qmask m S" and w: "\<And>x. x \<in> S \<Longrightarrow> qwindow t x"
    and empty: "t \<notin> S" and y: "y \<in> S" "\<And>x. x \<in> S \<Longrightarrow> y \<le> x"
  defines "a \<equiv> qbit m"
  shows "0 < a" "qphase a y 3 (t div a * a + a)"
proof -
  have ne: "t \<noteq> y" using empty y(1) by auto
  have lt: "t < y" by (rule le_neq_implies_less[OF _ ne]) (use w[OF y(1)] in \<open>simp add: qwindow_def\<close>)
  have nz: "m \<noteq> 0" using lt y(1) qmask_zero[OF mask] by auto
  show p: "0 < a" by (simp add: a_def nz)
  obtain x where x: "x \<in> S" "x \<noteq> 0" "qbit x = a"
    unfolding a_def by (rule qmask_witness[OF mask nz])
  have close: "y < t + 4*a" using w[OF x(1)] x(2,3) y(2)[OF x(1)] unfolding qwindow_def by arith
  have yd: "a dvd y" by (rule qmask_divides[OF mask y(1), folded a_def])
  let ?v = "t div a*a"
  have v: "?v \<le> t" "t < ?v+a" using mod_less_divisor[of a t] p div_mult_mod_eq[of t a] by arith+
  have b: "?v+a \<le> y" by (rule qbit_gap[OF _ yd]) (simp, use lt v in arith)
  have d: "a dvd ?v+5*a" by simp
  have "y+a \<le> ?v+5*a" by (rule qbit_gap[OF yd d]) (use close v in arith)
  then show "qphase a y 3 (?v+a)" unfolding qphase_def using b by (simp; arith)
qed

lemma qphase_step:
  assumes phase: "qphase a y (Suc k) x" and yd: "a dvd y"
  shows "qphase a y k (if x = y then x else x+a)"
proof (cases "x=y")
  case True then show ?thesis by (simp add: qphase_def yd)
next
  case False
  have f: "a dvd x" "x \<le> y" "y \<le> x+Suc k*a" using phase unfolding qphase_def by auto
  have b: "x+a \<le> y" by (rule qbit_gap[OF f(1) yd]) (use False f(2) in arith)
  show ?thesis unfolding qphase_def using f b False by (simp add: add_ac)
qed

lemma qphase_done: "qphase a y 0 x \<Longrightarrow> x=y"
  unfolding qphase_def by simp

lemma qwindow_later:
  "t \<le> u \<Longrightarrow> u \<le> x \<Longrightarrow> qwindow t x \<Longrightarrow> qwindow u x"
  unfolding qwindow_def by arith

subsection \<open>Queue representation\<close>

type_synonym aqueue = "nat list \<times> nat \<times> nat \<times> nat list \<times> nat \<times> vrecords"

definition aqrep :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aqueue \<Rightarrow> ventries \<Rightarrow> nat \<Rightarrow> bool" where
  "aqrep z w C q M n \<longleftrightarrow> (case q of (g,t,m,h,u,r) \<Rightarrow>
    z = 2^w \<and> g = map grain [0..<2*z] \<and> t < z \<and> (n=0 \<longrightarrow> t=0) \<and>
    length h=z \<and> u=n \<and> length r=C \<and> size M \<le> n \<and>
    qmask m (vkeys M) \<and> (\<forall>x\<in>vkeys M. qwindow t x) \<and> vbuckets r n h M)"

definition aqinit :: "nat \<Rightarrow> nat \<Rightarrow> aqueue" where
  "aqinit z C = (map grain [0..<2*z],0,0,replicate z 0,0,replicate C (0,0))"

lemma aqrep_data:
  assumes rep: "aqrep z w C (g,t,m,h,u,r) M n"
  shows "z = 2^w" "g = map grain [0..<2*z]" "t < z" "n=0 \<Longrightarrow> t=0" "length h=z"
    "u=n" "length r=C" "size M \<le> n" "qmask m (vkeys M)" "\<And>x. x\<in>vkeys M \<Longrightarrow> qwindow t x"
    "vbuckets r n h M" "n \<le> C" "0 < z"
  using rep by (auto simp: aqrep_def vbuckets_def)

lemma aqinit_spec: "z=2^w \<Longrightarrow> aqrep z w C (aqinit z C) {#} 0"
  by (simp add: aqrep_def aqinit_def qmask_def vbuckets_init)

lemma aqlive_spec:
  assumes rep: "aqrep z w C (g,t,m,h,u,r) M n"
  shows "(m=0 \<and> h!0=0) \<longleftrightarrow> M = {#}"
proof -
  note d = aqrep_data[OF rep]
  have p: "0 < length h" using d(5,13) by simp
  have zero: "S \<subseteq> {0::nat} \<and> 0 \<notin> S \<longleftrightarrow> S = {}" for S by auto
  show ?thesis unfolding qmask_zero[OF d(9)] vbuckets_head[OF d(11) p] zero by simp
qed

lemma aqpush_spec:
  assumes rep: "aqrep z w C (g,t,m,h,u,r) M n"
    and x: "x < 2^w" "qwindow t x" and room: "n < C"
  shows "aqrep z w C (g,t,m OR qbit x,h[x:=Suc u],Suc u,r[u:=(v,h!x)]) (M+{#(x,v)#}) (Suc n)"
proof -
  note d = aqrep_data[OF rep]
  have ix: "x < length h" using d(1,5) x by simp
  have space: "n < length r" using room d(7) by simp
  note post = vbuckets_push[OF d(11) space ix, where v=v]
  note mask = qmask_add[OF d(9), of x]
  show ?thesis using d(1-3,5-10) x(2) post mask by (simp add: aqrep_def)
qed

lemma aqpop_spec:
  assumes rep: "aqrep z w C (g,t,m,h,u,r) M n" and y: "y \<in> vkeys M" "\<And>x. x \<in> vkeys M \<Longrightarrow> y \<le> x"
  obtains i v j L where "h!y = Suc i" "i < n" "r!i = (v,j)"
    "M = L + {#(y,v)#}" "vbuckets r n (h[y:=j]) L" "j = 0 \<longleftrightarrow> y \<notin> vkeys L"
    "aqrep z w C (g,y,qdrop m y (vkeys L),h[y:=j],u,r) L n"
proof -
  note d = aqrep_data[OF rep]
  obtain i v j L where data: "h!y = Suc i" "i < n" "r!i = (v,j)"
    "M = L + {#(y,v)#}" "vbuckets r n (h[y:=j]) L" "j = 0 \<longleftrightarrow> y \<notin> vkeys L"
    by (rule vbuckets_pop[OF d(11) y(1)])
  have ix: "y < z" using d(11) d(5) y(1) unfolding vbuckets_def by auto
  have ty: "t \<le> y" using d(10)[OF y(1)] unfolding qwindow_def by simp
  have window: "qwindow y x" if "x \<in> vkeys L" for x
  proof -
    have mem: "x \<in> vkeys M" unfolding data(4) using that by auto
    show ?thesis by (rule qwindow_later[OF ty y(2)[OF mem] d(10)[OF mem]])
  qed
  have mask: "qmask m (insert y (vkeys L))" using d(9) unfolding data(4) by simp
  have sz: "size L < n" using d(8) unfolding data(4) by simp
  show ?thesis by (rule that[OF data])
    (use d(1,2,5,6,7) ix sz qmask_drop[OF mask window] window data(5) in \<open>simp add: aqrep_def\<close>)
qed

lemma aqreset_spec:
  assumes rep: "aqrep z w C (g,t,m,h,u,r) {#} n"
  shows "aqrep z w C (g,0,0,h,0,r) {#} 0"
  using aqrep_data[OF rep] vbuckets_reset[OF aqrep_data(11)[OF rep]]
  by (simp add: aqrep_def qmask_def)

ML \<open>
  if null (Thm_Deps.all_oracles @{thms arrival_window qmask_first qphase_step
      aqinit_spec aqlive_spec aqpush_spec aqpop_spec aqreset_spec})
  then () else error "Unexpected oracle in the aligned queue"
\<close>

end
