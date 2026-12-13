section \<open>Reading the heavy split from the two surviving traces\<close>
theory Batch_Heavy_View
  imports Batch_Tolerate_W
begin

text \<open>Both complete traces give all balls through radius $2D$.
  Their order within a tie has no effect on the block or the peel.
  This time the heavy scan needs no translation of the radii.\<close>

context band_divider
begin

lemma pick_on_prefix:
  assumes same: "\<And>j. j \<le> hS \<Longrightarrow> u j = v j"
  shows "heavy_pick_on T u = heavy_pick_on T v"
proof -
  have f1: "List.find (\<lambda>k. u (4*bG*Suc k) - u (4*bG*k) \<le> T div bH) [0..<bH] =
      List.find (\<lambda>k. v (4*bG*Suc k) - v (4*bG*k) \<le> T div bH) [0..<bH]"
  proof (rule find_cong[OF refl])
    fix k assume "k \<in> set [0..<bH]"
    then have k: "k < bH" by simp
    have top: "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k in simp)
    have low: "4*bG*k \<le> hS" using top by simp
    show "(u (4*bG*Suc k) - u (4*bG*k) \<le> T div bH) = (v (4*bG*Suc k) - v (4*bG*k) \<le> T div bH)"
      using same[OF top] same[OF low] by simp
  qed
  show ?thesis
  proof (cases "List.find (\<lambda>k. v (4*bG*Suc k) - v (4*bG*k) \<le> T div bH) [0..<bH]")
    case None then show ?thesis using f1 by (simp add: heavy_pick_on_def)
  next
    case (Some k)
    have k: "k < bH" using Some by (auto simp: find_Some_iff)
    have top: "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k in simp)
    have f2: "List.find (\<lambda>j. u (Suc j) - u j \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG] =
        List.find (\<lambda>j. v (Suc j) - v j \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG]"
    proof (rule find_cong[OF refl])
      fix j assume "j \<in> set [4*bG*k+bG..<4*bG*k+3*bG]"
      then have j: "Suc j \<le> hS" "j \<le> hS" using top by simp_all
      show "(u (Suc j) - u j \<le> T div bH div (2*bG)) = (v (Suc j) - v j \<le> T div bH div (2*bG))"
        using same[OF j(1)] same[OF j(2)] by simp
    qed
    show ?thesis using f1 f2 Some by (simp add: heavy_pick_on_def)
  qed
qed

end

context band_ram
begin

lemma heavy_weights:
  assumes trace: "heavy_on U S out ps" and r: "j \<le> 2*D"
  shows "prefix_weight mass ps j = G.vol (set_ball U S out j)"
proof -
  have d: "distinct (map snd ps)" and ids: "prefix_ball ps j = set_ball U S out j"
    using trace r unfolding heavy_on_def trace_on_def by blast+
  show ?thesis unfolding prefix_weight_def G.vol_def
    by (rule complete_prefix_count(2)[OF d ids[unfolded prefix_ball_def]])
qed

lemma seed_pick:
  assumes trace: "heavy_on U S out ps"
  shows "B.heavy_pick_on (G.vol U) (\<lambda>i. prefix_weight mass ps (B.hvrad i)) = heavy_index U S out"
  unfolding heavy_index_def by (rule B.pick_on_prefix, rule heavy_weights[OF trace B.hvrad_le], assumption)

lemma seed_limits:
  assumes trace: "heavy_on U S out ps"
  shows "start_radius U S out \<le> 2*D" "end_radius U S out \<le> 2*D" "start_radius U S out + B.hw \<le> 2*D"
proof -
  have eq: "B.heavy_pick (G.vol U) ps = heavy_index U S out"
    using seed_pick[OF trace] by (simp only: B.heavy_pick_def Let_def B.heavy_pick_on_def)
  have top: "heavy_index U S out + B.bG \<le> B.hS"
    using B.heavy_pick_range[of "G.vol U" ps] unfolding eq .
  show "start_radius U S out \<le> 2*D" by (rule B.hvrad_le) (use top in arith)
  show "end_radius U S out \<le> 2*D" by (rule B.hvrad_le) (use top B.params_pos in arith)
  show "start_radius U S out + B.hw \<le> 2*D" by (rule order_trans[OF B.hvrad_band B.hvrad_le[OF top]])
qed

lemma seed_slices:
  assumes trace: "heavy_on U S out ps"
  shows "prefix_ball ps (start_radius U S out) = set_core U S out"
    "prefix_ball ps (end_radius U S out) = set_pad U S out"
    "prefix_band ps (start_radius U S out) B.hw = band B.hw (set_height U S out) (set_threshold U S out) U"
proof -
  interpret Q: seeded_balls E c U S out D .
  have ball: "prefix_ball ps j = Q.ball j" if "j \<le> 2*D" for j using trace that unfolding heavy_on_def by blast
  note r = seed_limits[OF trace]
  show "prefix_ball ps (start_radius U S out) = set_core U S out" by (rule ball[OF r(1)])
  show "prefix_ball ps (end_radius U S out) = set_pad U S out" by (rule ball[OF r(2)])
  have lo: "start_radius U S out - B.hw \<le> 2*D" using r(1) by arith
  show "prefix_band ps (start_radius U S out) B.hw = band B.hw (set_height U S out) (set_threshold U S out) U"
    unfolding prefix_band_def ball[OF r(3)] ball[OF lo] by (rule Q.band_level[OF r(3)])
qed

end

context band_ram
begin

lemma seed_pieces:
  assumes tr: "heavy_on U S True ps" "heavy_on U S False qs"
  shows "tagged_pieces B.hw (deep_exact U (seed_plan U S)) =
      [(Some 0,set_core U S True - set_core U S False),
       (None,set_core U S True \<inter> band B.hw (set_height U S False) (set_threshold U S False) U),
       (Some 1,set_core U S True \<inter> set_core U S False),
       (None,band B.hw (set_height U S True) (set_threshold U S True) U),
       (Some 2,U - set_core U S True)]"
proof -
  interpret O: seeded_balls E c U S True D .
  interpret I: seeded_balls E c U S False D .
  let ?O = "set_core U S True" and ?I = "set_core U S False"
  let ?op = "set_threshold U S True" and ?ip = "set_threshold U S False"
  have oc: "{v\<in>U. O.height v \<le> ?op} = ?O" "{v\<in>U. ?op < O.height v} = U-?O"
    using O.core_level[OF seed_limits(1)[OF tr(1)]] by simp_all
  have sub: "?O \<subseteq> U" by (rule O.ball_sub)
  have ic: "{v\<in>?O. I.height v \<le> ?ip} = ?O - ?I" "{v\<in>?O. ?ip < I.height v} = ?O \<inter> ?I"
    using I.core_level[OF seed_limits(1)[OF tr(2)]] sub by auto
  have first: "(?O - ?I) \<union> (?O \<inter> ?I) = ?O" by blast
  have last: "?O \<union> (U - ?O) = U" using sub by blast
  have band: "band B.hw I.height ?ip ?O = ?O \<inter> band B.hw I.height ?ip U"
    using sub unfolding band_def by auto
  show ?thesis unfolding seed_plan_def deep_exact.simps oc ic
    by (simp add: first last band Un_absorb1[OF sub] Un_absorb2[OF sub])
qed

lemma heavy_view_node:
  assumes X: "X \<subseteq> V" and U: "U \<subseteq> X" and big: "heavy_seed X U S"
    and tr: "heavy_on U S True ps" "heavy_on U S False qs"
  shows "B.band_heavy_node_at U B.hvrad ps qs = seed_node U S"
  unfolding B.band_heavy_node_at_def Let_def seed_pick[OF tr(1)] seed_pick[OF tr(2)]
    seed_slices[OF tr(1)] seed_slices[OF tr(2)] seed_node_def deep_band_node_def
    seed_plan_children(2)[OF X U big] seed_pieces[OF tr] by (rule refl)

end
context band_ram
begin

lemma read_heavy:
  assumes X: "X \<subseteq> V" and U: "U \<subseteq> X" and big: "heavy_seed X U S"
    and tr: "heavy_on U S True ps" "heavy_on U S False qs"
    and Ps: "sorted_wrt (<) Ps" "set Ps = U" and scratch: "zeroed pa" "zeroed qa"
  defines "x \<equiv> rhsets Ps (G.vol U) ps qs pa qa"
  shows "nabs (fst (tval x)) = seed_node U S" "nsorted (fst (tval x))"
    "zeroed (fst (snd (tval x)))" "zeroed (snd (snd (tval x)))"
    "ttime x \<le> 68 * length Ps + 124 * length ps + 124 * length qs + 280"
proof -
  note UV = subset_trans[OF U X]
  have d: "distinct (map snd ps)" "\<forall>v \<in> set (map snd ps). v < N"
    "distinct (map snd qs)" "\<forall>v \<in> set (map snd qs). v < N"
    using tr UV region unfolding heavy_on_def trace_on_def by blast+
  have sub: "prefix_ball xs j \<subseteq> U" if "heavy_on U S out xs" "j \<le> 2*D" for xs j out
    using that seeded_balls.ball_sub[where U=U and S=S and E=E and c=c and outward=out and r=j] unfolding heavy_on_def by blast
  have z: "length pa = N" "\<forall>v<N. pa!v = 0" "length qa = N" "\<forall>v<N. qa!v = 0"
    using scratch unfolding zeroed_def by blast+
  have same: "r \<le> 2*D \<Longrightarrow> prefix_ball xs r = prefix_ball xs r \<and> prefix_weight mass xs r = prefix_weight mass xs r" for r xs by simp
  note h = rhsets_records[OF UV Ps refl same same d z sub[OF tr(1)] sub[OF tr(2)]]
  show "nabs (fst (tval x)) = seed_node U S" unfolding x_def by (rule trans[OF h(1) heavy_view_node[OF X U big tr]])
  show "nsorted (fst (tval x))" "zeroed (fst (snd (tval x)))" "zeroed (snd (snd (tval x)))"
    "ttime x \<le> 68 * length Ps + 124 * length ps + 124 * length qs + 280"
    unfolding x_def zeroed_def using h(2-7) by blast+
qed

end
end
