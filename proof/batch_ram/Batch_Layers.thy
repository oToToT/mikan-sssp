section \<open>Exact mass thresholds for partial traces\<close>
theory Batch_Layers
  imports Batch_Source
begin

context bsearch
begin

text \<open>The set equality behind complete_layer_volume also lets the
  reader use a different mass array from the queue.\<close>

lemma completed_records:
  assumes post: "ball_post b ps stop_at" and r: "0 \<le> r" "r \<le> cap" "\<not> inc_le stop_at r"
  shows "set (map snd (upto r ps)) = {v. v < N \<and> \<delta> v \<le> enat (nat r)}"
proof -
  let ?Q = "{v. v < N \<and> \<delta> v \<le> enat (nat r)}"
  note p = post[unfolded ball_post_def]
  have eq: "set (upto r ps) = {p \<in> set ps. fst p \<le> r}" using p by (intro sorted_upto) simp
  show "set (map snd (upto r ps)) = ?Q"
  proof
    show "set (map snd (upto r ps)) \<subseteq> ?Q"
    proof
      fix v assume "v \<in> set (map snd (upto r ps))"
      then obtain k where k: "(k,v) \<in> set ps" "k \<le> r" using eq by auto
      have "v < N" "\<delta> v = enat (nat k)" using p k by auto
      then show "v \<in> ?Q" using k(2) by simp
    qed
    show "?Q \<subseteq> set (map snd (upto r ps))"
    proof
      fix v assume v: "v \<in> ?Q"
      then obtain d where d: "\<delta> v = enat d" "int d \<le> r" using r(1) by (cases "\<delta> v") auto
      have complete: "\<forall>K. stop_at = Some K \<longrightarrow> int d < K" using d(2) r(3) by (auto simp: inc_le_def)
      have dcap: "int d \<le> cap" using d r by linarith
      have reached: "\<forall>x<N. \<forall>d. \<delta> x = enat d \<longrightarrow> int d \<le> cap \<longrightarrow>
        (\<forall>K. stop_at = Some K \<longrightarrow> int d < K) \<longrightarrow> x \<in> image snd (set ps)" using p by (elim conjE) assumption
      have vN: "v < N" using v by simp
      have "v \<in> image snd (set ps)" using reached[rule_format, OF vN d(1) dcap complete[rule_format]] .
      then obtain k where k: "(k,v) \<in> set ps" by force
      have "0 \<le> k" "\<delta> v = enat (nat k)" using p k by auto
      then have "k = int d" using d(1) by simp
      then show "v \<in> set (map snd (upto r ps))" using k d(2) eq by force
    qed
  qed
qed

end

context batch_source
begin

lemma complete_iff_budget:
  assumes post: "Q.ball_post (mass!root + b) ps stop_at"
    and stop: "\<forall>K. stop_at = Some K \<longrightarrow> mass!root + b < Q.layer_volume K"
    and r: "r \<le> 2*D"
  shows "\<not> inc_le stop_at (int r) \<longleftrightarrow> volume (A.ball r) \<le> b"
proof
  assume ok: "\<not> inc_le stop_at (int r)"
  have total: "vol_pts mass ps \<le> mass!root+b" using post unfolding Q.ball_post_def vol_pts_def by blast
  have "mass!root + volume (A.ball r) = Q.layer_volume (int r)" by (simp only: source_charge nat_int)
  also have "\<dots> = vol_pts mass (upto (int r) ps)" by (rule Q.complete_layer_volume[OF post _ _ ok, symmetric]) (use r in simp_all)
  also have "\<dots> \<le> mass!root+b" by (rule order_trans[OF vol_upto_le total])
  finally show "volume (A.ball r) \<le> b" by simp
next
  assume fits: "volume (A.ball r) \<le> b"
  show "\<not> inc_le stop_at (int r)"
  proof
    assume "inc_le stop_at (int r)"
    then obtain K where K: "stop_at = Some K" "K \<le> int r" unfolding inc_le_def by blast
    have "b < volume (A.ball (nat K))" using stop[rule_format, OF K(1)] by (simp only: source_charge add_less_cancel_left)
    also have "\<dots> \<le> volume (A.ball r)" by (rule sum_mono2[OF finite_ball A.ball_mono]) (use K(2) in simp_all)
    finally show False using fits by arith
  qed
qed

lemma read_complete:
  assumes post: "Q.ball_post b ps stop_at"
    and r: "r \<le> 2*D" and ok: "\<not> inc_le stop_at (int r)"
    and read: "reader_mass!root = 0" "\<And>v. v \<in> U \<Longrightarrow> reader_mass!v = mass!v"
  shows "prefix_ball ps r = Set.insert root (A.ball r)"
    "prefix_weight reader_mass ps r = volume (A.ball r)"
proof -
  have recs: "set (map snd (upto (int r) ps)) = Set.insert root (A.ball r)"
    using Q.completed_records[OF post _ _ ok] r by (simp add: source_distance)
  then show "prefix_ball ps r = Set.insert root (A.ball r)" by (simp only: prefix_ball_def)
  have dis: "distinct (map snd ps)" using post unfolding Q.ball_post_def by blast
  have "prefix_weight reader_mass ps r = sum ((!) reader_mass) (Set.insert root (A.ball r))"
    unfolding prefix_weight_def by (rule complete_prefix_count(2)[OF dis recs])
  also have "\<dots> = sum ((!) reader_mass) (A.ball r)" using read(1) fresh A.ball_sub[of r]
    by (subst sum.insert[OF finite_ball]) auto
  also have "\<dots> = volume (A.ball r)" by (rule sum.cong[OF refl]) (use A.ball_sub[of r] read(2) in auto)
  finally show "prefix_weight reader_mass ps r = volume (A.ball r)" .
qed

end

end
