section \<open>A temporary source for the seeded searches\<close>
theory Batch_Source
  imports Batch_Prefix
begin

text \<open>Give the source one zero-length arc to each surviving seed.
  No arc may return to it. We debit its row in the search budget and
  give its record zero mass in the reader. The two conventions are
  related below even when the search stops in the zero layer.\<close>

locale batch_source =
  Q: bsearch N st to eid cst "\<lambda>v. v \<in> U" mass root "int (2*D)" t +
  A: seeded_balls E c U seeds out D
  for N st to eid cst U mass root D t E c seeds out +
  assumes region: "U \<subseteq> {..<N}" and fresh: "root \<notin> U" and seeds: "seeds \<subseteq> U"
    and degrees: "\<And>v. v<N \<Longrightarrow> deg st v < mass!v"
    and first: "\<And>y k. (root,y,k) \<in> set Q.A \<longleftrightarrow> y \<in> seeds \<and> k = 0"
    and arcs: "\<And>x y k. x \<in> U \<Longrightarrow> ((x,y,k) \<in> set Q.A) =
      (y \<in> U \<and> (if out then (x,y) \<in> E else (y,x) \<in> E) \<and>
       k = int (nat (if out then c x y else c y x)))"
begin

lemma seed_view:
  assumes s: "s \<in> seeds"
  shows "queue_view N st to eid cst U mass s D (\<lambda>_ h. h) E c out"
proof -
  have su: "s \<in> U" and sn: "s < N" using seeds region s by auto
  interpret B: bsearch N st to eid cst "\<lambda>v. v \<in> U" mass s "int (2*D)" 1
    by unfold_locales (use Q.csr Q.heads sn in auto)
  show ?thesis by unfold_locales (use region su degrees arcs in auto)
qed

lemma source_front:
  assumes p: "is_arc_walk Q.A root p y"
  shows "y \<in> Set.insert root (A.ball (nat (walk_weight p)))"
proof (cases p)
  case Nil then show ?thesis using p by simp
next
  case (Cons a rest)
  obtain x s k where a: "a = (x,s,k)" by (cases a)
  have head: "x = root" "(root,s,k) \<in> set Q.A" "is_arc_walk Q.A s rest y"
    using p by (auto simp: Cons a)
  have s: "s \<in> seeds" and k: "k = 0" using head(2) first by auto
  interpret V: queue_view N st to eid cst U mass s D "\<lambda>_ h. h" E c out by (rule seed_view[OF s])
  have "y \<in> oriented_ball E c U s out (nat (walk_weight rest))"
    by (rule V.arc_walk_in_ball[OF head(3) V.source])
  then show ?thesis using s unfolding A.ball_def by (auto simp: Cons a weight_Cons k)
qed

lemma source_back:
  assumes y: "y \<in> A.ball r"
  shows "Q.\<delta> y \<le> enat r"
proof -
  obtain s where seed: "s \<in> seeds" and ball: "y \<in> oriented_ball E c U s out r"
    using y unfolding A.ball_def by auto
  interpret V: queue_view N st to eid cst U mass s D "\<lambda>_ h. h" E c out by (rule seed_view[OF seed])
  have "V.Q.\<delta> y \<le> enat r" using ball V.ball_distance[of r] by blast
  then obtain k where k: "V.Q.\<delta> y = enat k" "k \<le> r" by (cases "V.Q.\<delta> y") auto
  obtain p where p: "is_arc_walk Q.A s p y" "nat (walk_weight p) = k"
    using V.Q.\<delta>_attained[OF k(1)] by blast
  have arc: "(root,s,0) \<in> set Q.A" using first seed by simp
  have path: "is_arc_walk Q.A root ((root,s,0)#p) y" using arc p(1) by simp
  show ?thesis by (rule order_trans[OF Q.\<delta>_le[OF path]]) (simp add: weight_Cons p(2) k(2))
qed

lemma source_distance:
  "{v. v < N \<and> Q.\<delta> v \<le> enat r} = Set.insert root (A.ball r)"
proof (rule set_eqI, rule iffI)
  fix v assume v: "v \<in> {v. v < N \<and> Q.\<delta> v \<le> enat r}"
  then obtain k where k: "Q.\<delta> v = enat k" "k \<le> r" by (cases "Q.\<delta> v") auto
  obtain p where p: "is_arc_walk Q.A root p v" "nat (walk_weight p) = k" using Q.\<delta>_attained[OF k(1)] by blast
  show "v \<in> Set.insert root (A.ball r)" using source_front[OF p(1)] A.ball_mono[OF k(2)] p(2) by auto
next
  fix v assume v: "v \<in> Set.insert root (A.ball r)"
  have "is_arc_walk Q.A root [] root" by simp
  then have d: "Q.\<delta> root \<le> enat r" using Q.\<delta>_le[of "[]" root] by (simp add: walk_weight_def)
  show "v \<in> {v. v < N \<and> Q.\<delta> v \<le> enat r}"
    using v d source_back[of v r] region A.ball_sub[of r] Q.c by auto
qed

abbreviation "volume X \<equiv> sum ((!) mass) X"

lemma finite_ball: "finite (A.ball r)"
  by (rule finite_subset[OF subset_trans[OF A.ball_sub region]]) simp

lemma source_charge:
  "Q.layer_volume K = mass!root + volume (A.ball (nat K))"
  unfolding Q.layer_volume_def source_distance
  using finite_ball fresh A.ball_sub[of "nat K"] by (subst sum.insert) auto

end

end
