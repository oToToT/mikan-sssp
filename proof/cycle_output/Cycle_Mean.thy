section \<open>Minimum mean over all reachable closed walks\<close>
theory Cycle_Mean
  imports "Mikan_Cycle_Rows.Cycle_Lift"
begin

definition minimum_cycle_mean where
  "minimum_cycle_mean A s zs \<longleftrightarrow> (\<forall>v p. reachable A s v \<longrightarrow> is_arc_walk A v p v \<longrightarrow>
      walk_weight zs * int (length p) \<le> walk_weight p * int (length zs))"

lemma cycle_scalar:
  "vweight (\<lambda>u v. w u v * k) xs = vweight w xs * k"
  by (induction xs rule: induct_list012) (simp_all add: distrib_right)

lemma loop_mean_lower:
  assumes opt: "\<And>ys. simple_loop E ys \<Longrightarrow> a * hops ys \<le> vweight w ys * k"
    and closed: "closed_walk E xs"
  shows "a * hops xs \<le> vweight w xs * k"
  by (subst cycle_scalar[symmetric], rule simple_lower[OF _ closed], subst cycle_scalar, rule opt, assumption)

context unbounded_compaction
begin

lemma mean_project:
  assumes walk: "is_arc_walk A u p v" and start: "names i u"
  shows "\<exists>ys. vwalk P.edges (i#ys) \<and> names (last (i#ys)) v \<and>
             length ys=length p \<and> vweight edgeweight (i#ys) \<le> walk_weight p"
  using walk start
proof (induction p arbitrary: u i)
  case Nil then show ?case by (intro exI[of _ "[]"]) (simp add: Correctness.walk_def walk_weight_def)
next
  case (Cons e p)
  obtain x y z where e: "e=(x,y,z)" by (cases e)
  have a: "(ns!i,y,z)\<in>set A" "is_arc_walk A y p v" using Cons.prems by (auto simp: e)
  obtain k t where k: "(i,k,t)\<in>set C" "ns!k=y" "t\<le>z"
    using D.min_edge[OF Cons.prems(2)[THEN conjunct1] a(1)] by blast
  obtain j where j: "j<length C" "C!j=(i,k,t)" using k(1) by (auto simp: in_set_conv_nth)
  have ij: "j<P.arc_count" using j(1) by simp
  have arc: "(i,k)\<in>P.edges" "edgeweight i k=t" using P.arc_ids(1)[OF ij] P.arc_ids(4)[OF ij, of edgeweight]
    by (simp_all add: j original_weights)
  have named: "names k y" using k(2) D.lift_edge[OF k(1)] by auto
  obtain ys where f: "vwalk P.edges (k#ys)" "names (last (k#ys)) v"
    "length ys=length p" "vweight edgeweight (k#ys)\<le>walk_weight p" using Cons.IH[OF a(2) named] by fast
  have ok: "vwalk P.edges (i#k#ys)" using f(1) arc(1) by (simp add: Correctness.walk_def)
  have b: "vweight edgeweight (i#k#ys) \<le> walk_weight (e#p)"
    using add_mono[OF k(3) f(4)] by (simp add: e weight_Cons arc(2))
  show ?case by (intro exI[of _ "k#ys"] conjI ok b) (use f(2,3) in simp_all)
qed

lemma minimum_original_mean:
  assumes neg: "P.negative_ids ids"
  shows "minimum_cycle_mean A source (cycle_values ids)"
proof -
  obtain xs where good: "\<forall>ys. simple_loop P.edges ys \<longrightarrow>
          vweight edgeweight xs * hops ys \<le> vweight edgeweight ys * hops xs"
    and seq: "map (\<lambda>i. (tails C!i,targets C!i)) ids=edges_of xs"
    using neg unfolding P.negative_ids_def by fast
  have eq: "cycle_values ids = map (cycle_arc ns edgeweight) (edges_of xs)"
    unfolding seq[symmetric] map_map
    by (rule map_cong[OF refl], subst comp_apply, rule value_by_index(2), use restore_ids(3)[OF neg] in blast)
  have cost: "walk_weight (cycle_values ids) = vweight edgeweight xs" by (simp only: eq cycle_as_weight)
  have len: "int (length (cycle_values ids)) = hops xs" by (simp add: eq edges_of_def)
  show ?thesis
  proof (unfold minimum_cycle_mean_def, intro allI impI)
    fix v p assume reach: "reachable A source v" and walk: "is_arc_walk A v p v"
    obtain i where i: "names i v" using reach_index[OF reach] by blast
    obtain ys where ys: "vwalk P.edges (i#ys)" "names (last (i#ys)) v" "length ys=length p"
      "vweight edgeweight (i#ys)\<le>walk_weight p" using mean_project[OF walk i] by fast
    have last: "last (i#ys)=i" by (rule D.name_unique[OF ys(2)[THEN conjunct1] i[THEN conjunct1]], simp only: ys(2)[THEN conjunct2] i[THEN conjunct2])
    show "walk_weight (cycle_values ids) * int (length p) \<le> walk_weight p * int (length (cycle_values ids))"
    proof (cases "p=[]")
      case True then show ?thesis by (simp add: walk_weight_def)
    next
      case False
      have closed: "closed_walk P.edges (i#ys)" using ys(1,3) last False
        unfolding closed_walk_def by (simp only: list.sel length_Cons; simp)
      have "vweight edgeweight xs * hops (i#ys) \<le> vweight edgeweight (i#ys) * hops xs"
        by (rule loop_mean_lower[OF _ closed]) (use good in blast)
      also have "\<dots> \<le> walk_weight p * hops xs" by (intro mult_right_mono ys(4)) simp
      finally show ?thesis by (simp only: len cost length_Cons diff_Suc_1 ys(3))
    qed
  qed
qed

end

end
