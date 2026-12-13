section \<open>Gap and peel order in a path of cuts\<close>
theory Wide_Order
  imports "Mikan_Driver.Driver_Rate"
begin

text \<open>Outward cuts append to the left of the remaining interval,
  inward cuts to the right. Within each direction we can store the
  cuts in encounter order. The right side is read backwards. A skipped
  center occupies no slot, whereas an empty peel still occupies one.\<close>

abbreviation "group_pads zs \<equiv> map (\<lambda>z. fst (snd (rcut z))) zs"
abbreviation "wide_pairs zs \<equiv> concat (map (\<lambda>z. [fst (rcut z), snd (snd (rcut z))]) zs)"
abbreviation "wide_taken zs \<equiv> \<Union>(set (map (\<lambda>z. fst (rcut z)) zs))"

definition wide_order where
  "wide_order w A tree d R ls rs \<longleftrightarrow>
    R = A - (wide_taken ls \<union> wide_taken rs) \<and>
    deep_children A tree = map (\<lambda>K. (K,d)) (group_pads ls @ R # rev (group_pads rs)) \<and>
    pieces w (deep_exact A tree) = wide_pairs ls @ R # rev (wide_pairs rs)"

lemma wide_order_left:
  assumes rec: "wide_order w (high_pad A h r True p) tr d R ls rs"
    and cut: "rcut z = (A - high_pad A h r True p,low_pad A h r True p,band w h r A)"
  shows "wide_order w A (Deep_Cut h r True p (Deep_Leaf d) tr) d R (z#ls) rs"
proof -
  have eq: "high_pad A h r True p = {v\<in>A. r < h v}"
    "A - high_pad A h r True p = {v\<in>A. h v \<le> r}"
    "{v\<in>A. h v \<le> r} \<union> {v\<in>A. r < h v} = A" by (auto simp: high_pad_def)
  have balance: "A - (A - {v\<in>A. r < h v} \<union> S \<union> T) = {v\<in>A. r < h v} - (S \<union> T)" for S T by auto
  have rest: "A - {v\<in>A. r < h v} = {v\<in>A. h v \<le> r}" by auto
  show ?thesis using rec by (simp add: wide_order_def cut eq balance[unfolded rest] rest)
qed

lemma wide_order_right:
  assumes rec: "wide_order w (low_pad A h r False p) tr d R ls rs"
    and cut: "rcut z = (A - low_pad A h r False p,high_pad A h r False p,band w h r A)"
  shows "wide_order w A (Deep_Cut h r False p tr (Deep_Leaf d)) d R ls (z#rs)"
proof -
  have eq: "low_pad A h r False p = {v\<in>A. h v \<le> r}"
    "A - low_pad A h r False p = {v\<in>A. r < h v}"
    "{v\<in>A. h v \<le> r} \<union> {v\<in>A. r < h v} = A" by (auto simp: low_pad_def)
  have balance: "A - (S \<union> (A - {v\<in>A. h v \<le> r} \<union> T)) = {v\<in>A. h v \<le> r} - (S \<union> T)" for S T by auto
  have rest: "A - {v\<in>A. h v \<le> r} = {v\<in>A. r < h v}" by auto
  show ?thesis using rec by (simp add: wide_order_def cut eq balance[unfolded rest] rest)
qed

lemma sorted_filter_set:
  fixes Ps :: "nat list"
  assumes s: "sorted_wrt (<) Ps" and U: "U \<subseteq> set Ps"
  shows "sorted_list_of_set U = filter (\<lambda>v. v \<in> U) Ps"
proof -
  have f: "sorted_wrt (<) (filter (\<lambda>v. v \<in> U) Ps)" using s by (rule sorted_wrt_filter)
  have e: "set (filter (\<lambda>v. v \<in> U) Ps) = U" using U by auto
  show ?thesis by (rule sorted_set_list[OF f, unfolded e])
qed

lemma wide_group_size:
  assumes P: "finite P" and good: "rgood P z"
  shows "rsize z \<le> card P"
proof -
  obtain out ps i j lo hi where z: "z = RTCut out ps i j lo hi"
    and points: "distinct (map snd ps)" "set (map snd ps) \<subseteq> P"
    using good by (cases z) (simp_all add: rgood_def)
  show ?thesis using card_mono[OF P points(2)] by (simp only: z rsize.simps distinct_card[OF points(1)] length_map)
qed

end
