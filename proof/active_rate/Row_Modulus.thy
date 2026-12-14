section \<open>The largest possible dyadic certificate in discovery order\<close>
theory Row_Modulus
  imports Active_Rate
begin

text \<open>In a general edge order the first scan could assign a tail with
  no known path to it. DFS numbering and the forward row order rule this
  out. Every non-source tail inherits a residue from an earlier row.\<close>

context dfs_data
begin

definition discovered_order where
  "discovered_order xs \<longleftrightarrow> (\<forall>i<length xs. 0<i \<longrightarrow> (\<exists>j<i. xs!i \<in> set (heads (xs!j))))"

lemma discovered_append:
  assumes o: "discovered_order xs" and p: "u\<in>set xs" "v\<in>set (heads u)"
  shows "discovered_order (xs@[v])"
proof (unfold discovered_order_def, intro allI impI)
  fix i assume i: "i<length (xs@[v])" "0<i"
  show "\<exists>j<i. (xs@[v])!i \<in> set (heads ((xs@[v])!j))"
  proof (cases "i<length xs")
    case True
    obtain j where j: "j<i" "xs!i \<in> set (heads (xs!j))"
      using o i(2) True unfolding discovered_order_def by blast
    show ?thesis by (intro exI[of _ j]) (use j True in \<open>simp add: nth_append\<close>)
  next
    case False
    have last: "i=length xs" using i(1) False by simp
    obtain j where j: "j<length xs" "xs!j = u" using p(1) by (auto simp: in_set_conv_nth)
    show ?thesis by (intro exI[of _ j]) (use j last p(2) in \<open>simp add: nth_append\<close>)
  qed
qed

definition linked_dfs :: "dfs_state \<Rightarrow> bool" where
  "linked_dfs y \<longleftrightarrow> (case y of (evs,seen,ord) \<Rightarrow> discovered_order (rev seen) \<and>
     (\<forall>v\<in>discoveries evs. \<exists>u\<in>set seen. v\<in>set (heads u)))"

lemma linked_step:
  assumes I: "linked_dfs y"
  shows "linked_dfs (dfs_step y)"
proof -
  obtain evs seen order where y: "y=(evs,seen,order)" by (cases y)
  show ?thesis
  proof (cases evs)
    case Nil then show ?thesis using I by (simp add: y)
  next
    case (Cons ev es)
    show ?thesis
    proof (cases ev)
      case (Finish v)
      then show ?thesis using I by (simp add: y Cons linked_dfs_def)
    next
      case (Discover v)
      obtain u where u: "u\<in>set seen" "v\<in>set (heads u)" and seen: "discovered_order (rev seen)"
        using I by (auto simp: y Cons Discover linked_dfs_def)
      have o: "discovered_order (rev seen@[v])" by (rule discovered_append[OF seen _ u(2)]) (simp add: u)
      show ?thesis using I o by (auto simp: y Cons Discover linked_dfs_def split: if_splits)
    qed
  qed
qed

lemma dfs_discovery_order:
  assumes d: "dfs = Some ([], rev ns, ord)"
  shows "discovered_order ns"
proof -
  have start: "linked_dfs dfs_start"
    by (simp add: dfs_start_def linked_dfs_def discovered_order_def)
  have L: "linked_dfs ([],rev ns,ord)"
    using while_option_rule[of linked_dfs "\<lambda>s::dfs_state. fst s\<noteq>[]" dfs_step]
      d[unfolded dfs_def] start linked_step by blast
  then show ?thesis by (simp add: linked_dfs_def)
qed

end

definition available_tails :: "arc list \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "available_tails es seen \<longleftrightarrow> (\<forall>(u,v,z)\<in>set es. seen u \<or> (\<exists>i w. i<u \<and> (i,u,w)\<in>set es))"

lemma forward_row_order: "sorted (map fst (arcs r st dst ws))"
proof (induction r)
  case 0 then show ?case by (simp add: arcs_def)
next
  case (Suc r)
  let ?a = "\<lambda>i. (r,dst!i,ws!i)"
  have eq: "arcs (Suc r) st dst ws = arcs r st dst ws @ map ?a (out_edges st r)"
    by (simp add: arcs_def upt_Suc_append)
  have same: "sorted (map fst (map ?a xs))" for xs by (induction xs) auto
  show ?case unfolding eq map_append
    using Suc.IH same[of "out_edges st r"] by (auto simp: sorted_append in_arcs)
qed

lemma next_tail:
  assumes ord: "sorted (map fst ((u,v,z)#es))"
    and linked: "available_tails ((u,v,z)#es) seen"
  shows "seen u" "available_tails es (seen(v:=True))"
proof -
  have p: "seen u \<or> (\<exists>i w. i<u \<and> (i,u,w)\<in>set ((u,v,z)#es))"
    using linked by (simp add: available_tails_def)
  have q: "\<And>i w. (i,u,w)\<in>set es \<Longrightarrow> u\<le>i"
    using ord by (auto simp: image_iff)
  show "seen u" using p q by (auto dest: q)
  show "available_tails es (seen(v:=True))" using linked
    by (auto simp: available_tails_def split: if_splits)
qed

text \<open>A competing residue assignment f is normalized at the source.
  Every initialized representative agrees with f modulo its candidate
  modulus. In particular no trimming step can discard that modulus.\<close>

lemma scan_preserves_modulus:
  assumes ord: "sorted (map fst es)" and linked: "available_tails es seen"
    and j: "j \<le> h" "j \<le> b"
    and reps: "\<And>x. seen x \<Longrightarrow> (2::int)^j dvd (T x - f x)"
    and edges: "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> (2::int)^j dvd (z + f u - f v)"
  shows "j \<le> fst (residue_scan b h es seen T)"
using assms proof (induction es arbitrary: seen h T)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain u v z where e: "e=(u,v,z)" by (cases e)
  note H = Cons.prems[unfolded e]
  note step = next_tail[OF H(1,2)]
  have sorted: "sorted (map fst es)" using H(1) by simp
  have edges: "\<And>x y c. (x,y,c)\<in>set es \<Longrightarrow> (2::int)^j dvd (c+f x-f y)" by (rule H(6)) simp
  have sum: "(2::int)^j dvd (z+T u-f v)"
    using dvd_add[OF H(6)[of u v z] H(5)[OF step(1)]] by (simp add: algebra_simps)
  show ?case
  proof (cases "h=0 \<or> j=0")
    case True then show ?thesis using H(3) by auto
  next
    case False
    have more: "h\<noteq>0" using False by simp
    have st: "seen(u:=True) = seen" by (rule ext) (use step(1) in auto)
    show ?thesis
    proof (cases "seen v")
      case True
      have trim: "j \<le> fst (trim_bits h (z+T u-T v))"
        using dvd_diff[OF sum H(5)[OF True]] H(3) by (simp add: trim_iff algebra_simps)
      have seen: "seen(v:=True) = seen" by (rule ext) (use True in auto)
      show ?thesis unfolding e residue_scan.simps if_not_P[OF more] Let_def st if_P[OF True]
        by (rule Cons.IH[OF sorted step(2)[unfolded seen] trim H(4,5) edges])
    next
      case F: False
      have div: "(2::int)^j dvd (z+T u - take_bit b (z+T u))"
        by (rule dvd_trans[OF le_imp_power_dvd[OF H(4)]]) (simp add: take_bit_eq_mod minus_mod_eq_mult_div)
      have new: "(2::int)^j dvd (take_bit b (z+T u)-f v)" using dvd_diff[OF sum div] by simp
      show ?thesis unfolding e residue_scan.simps if_not_P[OF more] Let_def st if_not_P[OF F]
        apply (rule Cons.IH[OF sorted step(2) H(3,4) _ edges])
        using new H(5) by (auto split: if_splits)
    qed
  qed
qed

definition dyadic_certificate :: "arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "dyadic_certificate es j \<longleftrightarrow> (\<exists>f. \<forall>(u,v,z)\<in>set es. (2::int)^j dvd (z + f u - f v))"

context unbounded_compaction
begin

lemma first_row:
  assumes d: "dfs_data.dfs A source = Some ([],rev ns,ord)"
    and i: "0<i" "i<rN"
  shows "\<exists>j w. j<i \<and> (j,i,w)\<in>set C"
proof -
  obtain j where j: "j<i" "ns!i\<in>set (heads (ns!j))"
    using dfs_discovery_order[OF d] i unfolding discovered_order_def by blast
  obtain z where a: "(ns!j,ns!i,z)\<in>set A" using j(2) unfolding head_iff by blast
  obtain k w where k: "(j,k,w)\<in>set C" "ns!k=ns!i"
    using D.min_edge[OF less_trans[OF j(1) i(2)] a] by blast
  have "k=i" using D.lift_edge[OF k(1)] k(2) D.name_unique i(2) by blast
  then show ?thesis using j(1) k(1) by blast
qed

theorem row_modulus_maximal:
  assumes d: "dfs_data.dfs A source = Some ([],rev ns,ord)"
  shows "j \<le> active_saved \<longleftrightarrow> j \<le> rH \<and> dyadic_certificate C j"
proof -
  let ?E = "arcs rN (rst True) (rto True) rraw"
  have setE: "set ?E = set C" by (rule compact_rows(2))
  have ro: "available_tails ?E (\<lambda>x. x=0)"
  proof (unfold available_tails_def setE, intro ballI)
    fix e assume edge: "e\<in>set C"
    obtain i k z where eq: "e=(i,k,z)" by (cases e)
    have "i=0 \<or> (\<exists>j w. j<i \<and> (j,i,w)\<in>set C)"
      by (cases "i=0") (use first_row[OF d, of i] D.lift_edge[OF edge[unfolded eq]] in auto)
    then show "case e of (u,v,z) \<Rightarrow> u=0 \<or> (\<exists>i w. i<u \<and> (i,u,w)\<in>set C)" by (simp add: eq)
  qed
  have saved: "active_saved = fst (row_certificate rH rH ?E)"
    using row_certificate_exact(2)[OF order_refl prod.collapse[symmetric, of "row_certificate rH rH ?E"]]
    by (simp add: active_saved_def P.H.G.saved_def)
  show ?thesis
  proof
    assume j: "j \<le> active_saved"
    have lim: "j \<le> rH" using P.H.G.certified_bits(1) j unfolding active_saved_def by linarith
    have ok: "(2::int)^j dvd (z+rT u-rT v)" if a: "(u,v,z)\<in>set C" for u v z
      by (rule dvd_trans[OF le_imp_power_dvd[OF j[unfolded active_saved_def]] P.H.G.certified_bits(2)])
        (simp only: setE a)
    show "j \<le> rH \<and> dyadic_certificate C j" unfolding dyadic_certificate_def
      by (intro conjI lim exI[of _ rT]) (auto intro: ok)
  next
    assume a: "j \<le> rH \<and> dyadic_certificate C j"
    obtain f where ok: "\<And>u v z. (u,v,z)\<in>set C \<Longrightarrow> (2::int)^j dvd (z+f u-f v)"
      using a unfolding dyadic_certificate_def by fastforce
    show "j \<le> active_saved" unfolding saved row_certificate_def
      apply (rule scan_preserves_modulus[OF forward_row_order ro a[THEN conjunct1] a[THEN conjunct1],
          where f="\<lambda>v. f v - f 0"])
      subgoal by simp
      subgoal for u v z using ok[of u v z] by (simp add: setE algebra_simps)
      done
  qed
qed

corollary saved_by_walks:
  assumes d: "dfs_data.dfs A source = Some ([],rev ns,ord)"
  shows "j \<le> active_saved \<longleftrightarrow> j\<le>rH \<and>
    (\<forall>v xs ys. is_arc_walk C 0 xs v \<longrightarrow> is_arc_walk C 0 ys v \<longrightarrow>
      (2::int)^j dvd (walk_weight xs - walk_weight ys))"
proof (unfold row_modulus_maximal[OF d] dyadic_certificate_def, rule conj_cong[OF refl], rule iffI)
  assume a: "\<exists>f. \<forall>(u,v,z)\<in>set C. (2::int)^j dvd (z + f u - f v)"
  obtain f where ok: "\<And>u v z. (u,v,z)\<in>set C \<Longrightarrow> (2::int)^j dvd (z+f u-f v)"
    using a by fastforce
  have mul: "0 < (2::int)^j" by simp
  interpret R: residue_graph C rN f "\<lambda>_.0" "2*int rN+1" "2^j"
  proof
    show "\<forall>(u,v,z)\<in>set C. v<rN" using D.lift_edge by fastforce
    show "\<And>u v z. (u,v,z)\<in>set C \<Longrightarrow> (2::int)^j dvd (z+f u-f v)" by (rule ok)
    show "0<2*int rN+1" "0 < (2::int)^j" by simp_all
    have "1 \<le> (2::int)^j" using mul by simp
    then have "(2*int rN+1) * 1 \<le> (2*int rN+1) * 2^j" by (rule mult_left_mono) simp
    then show "2*int rN < (2*int rN+1) * 2^j" by (rule less_le_trans[rotated]) simp
  qed
  show "\<forall>v xs ys. is_arc_walk C 0 xs v \<longrightarrow> is_arc_walk C 0 ys v \<longrightarrow>
      (2::int)^j dvd (walk_weight xs - walk_weight ys)"
  proof (intro allI impI)
    fix v xs ys assume x: "is_arc_walk C 0 xs v" and y: "is_arc_walk C 0 ys v"
    show "(2::int)^j dvd (walk_weight xs - walk_weight ys)"
      using dvd_diff[OF R.walk_lattice[OF x] R.walk_lattice[OF y]] by simp
  qed
next
  assume all: "\<forall>v xs ys. is_arc_walk C 0 xs v \<longrightarrow> is_arc_walk C 0 ys v \<longrightarrow>
      (2::int)^j dvd (walk_weight xs - walk_weight ys)"
  let ?p = "\<lambda>v. SOME xs. is_arc_walk C 0 xs v"
  have p: "is_arc_walk C 0 (?p v) v" if "v<rN" for v
    by (rule someI_ex, rule compact_live[OF that, unfolded reachable_def])
  have c: "(2::int)^j dvd (z+walk_weight (?p u)-walk_weight (?p v))" if e: "(u,v,z)\<in>set C" for u v z
  proof -
    have u: "u<rN" and v: "v<rN" using D.lift_edge[OF e] by auto
    have "(2::int)^j dvd (walk_weight (?p u@[(u,v,z)])-walk_weight (?p v))"
      using all walk_snoc_arc[OF p[OF u] e] p[OF v] by blast
    then show ?thesis by (simp only: weight_snoc add.commute)
  qed
  show "\<exists>f. \<forall>(u,v,z)\<in>set C. (2::int)^j dvd (z + f u - f v)"
    by (intro exI[of _ "\<lambda>v. walk_weight (?p v)"]) (auto intro: c)
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms row_modulus_maximal saved_by_walks compact_instruction_bound})
  then () else error "Oracle in the maximal residue exponent"\<close>

end

end
