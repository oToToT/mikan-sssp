section \<open>Deep correction charges in the size of the input graph\<close>
theory Deep_Input_Bill
  imports "Mikan_Deep.Deep_Scale_Bill" "Mikan_RAM.Public_RAM"
begin

text \<open>The denominator in the charge is the square of a bit length
  computed on the compact graph. Its volume can be much smaller than
  the original vertex count. We therefore compare the whole ratio before
  bounding the numerator and denominator separately.\<close>

definition deep_ratio :: "nat \<Rightarrow> real" where
  "deep_ratio v = real (band_levels v) / real (band_bits v)"

lemma deep_ratio_mono:
  assumes vv: "v \<le> u"
  shows "deep_ratio v \<le> deep_ratio u"
proof -
  let ?b = "band_bits v" and ?c = "band_bits u"
  have bc: "?b \<le> ?c" by (rule band_bits_mono[OF vv])
  have b: "1 \<le> ?b" by (simp add: band_bits_def)
  obtain d where d: "?c = ?b + d" using le_Suc_ex[OF bc] by blast
  have "?c \<le> ?b * Suc d" using mult_le_mono1[OF b, of d] by (simp add: d)
  also have "\<dots> \<le> ?b * 2^(8*d)"
    by (rule mult_le_mono2, rule order_trans[OF Suc_leI[OF less_exp]], rule power_increasing) simp_all
  finally have inc: "?c \<le> ?b * 2^(8*d)" .
  have "band_levels v * ?c \<le> band_levels v * (?b * 2^(8*d))" by (rule mult_le_mono2[OF inc])
  also have "\<dots> = band_levels u * ?b" by (simp add: band_levels_pow d power_add add_mult_distrib2)
  finally have nat: "band_levels v * ?c \<le> band_levels u * ?b" .
  have key: "real (band_levels v) * real ?c \<le> real (band_levels u) * real ?b"
    using nat by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
  have pos: "0 < real ?b" "0 < real ?c" using b bc by simp_all
  show ?thesis unfolding deep_ratio_def using key pos by (simp add: field_simps)
qed

definition input_ratio :: "nat \<Rightarrow> real" where
  "input_ratio n = 2048 * real (2 * bits n + 4) / real (max 1 (bits (bits n - 1)))"

lemma deep_ratio_input:
  assumes n: "1 \<le> n" and v: "v \<le> 4 * (n*n)"
  shows "deep_ratio v \<le> input_ratio n"
proof -
  let ?u = "4 * (n*n)" and ?k = "max 1 (bits (bits n - 1))" and ?l = "2 * bits n + 4"
  have nu: "n \<le> ?u" using n by simp
  have b4: "bits 4 \<le> 3" by (rule bits_le_of_less) simp
  have bu: "Suc (bits ?u) \<le> ?l" using bits_mult[of 4 "n*n"] bits_mult[of n n] b4 by linarith
  have lu: "band_levels ?u \<le> 256 * ?l" by (rule order_trans[OF band_levels_le mult_le_mono2[OF bu]])
  have k: "bits (bits n - 1) \<le> bits (bits ?u - 1)"
    by (intro bits_mono diff_le_mono) (rule nu)
  have b: "1 \<le> band_bits ?u" by (simp add: band_bits_def)
  have kb: "?k \<le> 8 * band_bits ?u" using order_trans[OF k band_bits_ge] b by simp
  have "band_levels ?u * ?k \<le> 256 * ?l * (8 * band_bits ?u)" by (rule mult_le_mono[OF lu kb])
  also have "\<dots> = 2048 * ?l * band_bits ?u" by simp
  finally have nat: "band_levels ?u * ?k \<le> 2048 * ?l * band_bits ?u" .
  have key: "real (band_levels ?u) * real ?k \<le> 2048 * real ?l * real (band_bits ?u)"
    using of_nat_mono[OF nat, where 'a=real] by (simp only: of_nat_mult of_nat_numeral)
  have pos: "0 < real (band_bits ?u)" "0 < real ?k" using b by simp_all
  show ?thesis
    by (rule order_trans[OF deep_ratio_mono[OF v]]) (use key pos in \<open>simp add: deep_ratio_def input_ratio_def field_simps\<close>)
qed

definition deep_bill :: "nat \<Rightarrow> real" where
  "deep_bill v = 9*(25317896+7*2^25) * real v * (deep_ratio v)^2"

definition deep_input_bill :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "deep_input_bill n m W = (log 2 (real n * real W) + 3) *
    (9*(25317896+7*2^25) * real (3 * min m (n*n) + 1) * (input_ratio n)^2)"

lemma deep_volume_input:
  assumes n: "1 \<le> n" and vol: "v \<le> 3 * min m (n*n) + 1" and pos: "0 \<le> (K::real)"
  shows "K * real v * (deep_ratio v)^2 \<le> K * real (3 * min m (n*n) + 1) * (input_ratio n)^2"
proof -
  have nn: "1 \<le> n*n" using n by simp
  have vu: "v \<le> 4*(n*n)" using vol nn min.cobounded2[of m "n*n"] by linarith
  have rate: "(deep_ratio v)^2 \<le> (input_ratio n)^2"
    by (rule power_mono[OF deep_ratio_input[OF n vu]]) (simp add: deep_ratio_def)
  show ?thesis
    by (rule mult_mono[OF mult_left_mono rate]) (use vol pos in simp_all)
qed

lemma deep_bill_input:
  assumes n: "1 \<le> n" and vol: "v \<le> 3 * min m (n*n) + 1"
  shows "deep_bill v \<le> 9*(25317896+7*2^25) * real (3 * min m (n*n) + 1) * (input_ratio n)^2"
  unfolding deep_bill_def by (rule deep_volume_input[OF n vol]) simp

context unbounded_compaction
begin

text \<open>Each distinct endpoint pair in the compact graph comes from an
  original arc. Even for a multigraph, at most \<open>n*n\<close> such pairs remain.\<close>

lemma compact_vertex_count: "rN \<le> n"
proof -
  obtain seen ord where I: "dfs_inv ([],seen,ord)" by (rule dfs_final)
  have subset: "set ns \<subseteq> {..<n}" using dfs_reachable(6)[OF I] reached I
    by (auto simp: dfs_inv_def)
  have "rN = card (set ns)" by (rule distinct_card[OF ns(1), symmetric])
  also have "\<dots> \<le> card {..<n}" by (rule card_mono[OF _ subset]) simp
  finally show ?thesis by simp
qed

lemma compact_arc_count: "length C \<le> min (length A) (n*n)"
proof -
  interpret G: compact_graph n "erase_weights A" source ns "records ns" by (rule cg)
  let ?keys = "map (\<lambda>(u,v,w). (u,v)) (records ns)"
  let ?input = "map (\<lambda>(u,v,w). (compact_id ns u,compact_id ns v)) A"
  have len: "length C = card (set ?keys)"
    using distinct_card[OF record_keys[OF ns(1) reached]] by (simp add: weighted_records_def)
  have subset: "set ?keys \<subseteq> set ?input \<inter> ({..<n} \<times> {..<n})"
  proof
    fix uv assume "uv \<in> set ?keys"
    then obtain i j x where rec: "(i,j,x) \<in> set (records ns)" "uv = (i,j)" by auto
    obtain z where a: "(ns!i,ns!j,z) \<in> set A" and ij: "i < rN" "j < rN"
      using G.lift_edge[OF rec(1)] by (auto simp: erased_edge)
    have "uv \<in> set ?input"
      using a compact_id_nth[OF ns(1) ij(1)] compact_id_nth[OF ns(1) ij(2)] rec(2)
      by (auto simp: image_iff intro!: bexI[of _ "(ns!i,ns!j,z)"])
    then show "uv \<in> set ?input \<inter> ({..<n} \<times> {..<n})"
      using less_le_trans[OF ij(1) compact_vertex_count] less_le_trans[OF ij(2) compact_vertex_count]
      by (simp add: rec(2))
  qed
  have "card (set ?keys) \<le> card (set ?input)"
    by (rule card_mono[OF _ subset_trans[OF subset Int_lower1]]) simp
  also have "\<dots> \<le> length A" using card_length[of ?input] by simp
  finally have small: "length C \<le> length A" by (simp only: len)
  have "card (set ?keys) \<le> card ({..<n} \<times> {..<n})"
    by (rule card_mono[OF _ subset_trans[OF subset Int_lower2]]) simp
  then show ?thesis using small by (simp add: len)
qed

lemma compact_volume_count: "rvol \<le> 3 * min (length A) (n*n) + 1"
  using vol_le n_le_arcs compact_arc_count by linarith

interpretation Deep: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

lemma deep_scale_input:
  fixes K total :: real and flag :: bool and saved :: nat
  assumes posK: "0 \<le> K"
    and scales: "total \<le> (if flag then 0 else (log 2 (real rN * real rW) + 3 - real saved) *
       (K * real Deep.volume * (real Deep.bandL)^2 / (real Deep.bandb)^2))"
  shows "total \<le> (log 2 (real n * real (weight_bound A)) + 3) *
    (K * real (3 * min (length A) (n*n) + 1) * (input_ratio n)^2)"
proof -
  let ?charge = "K * real rvol * (deep_ratio rvol)^2"
  let ?x = "log 2 (real rN * real rW) + 3"
  let ?y = "log 2 (real n * real (weight_bound A)) + 3"
  have n: "1 \<le> n" using valid by arith
  have nonempty: "0 < rN" using ns(2) by simp
  have w: "0 < rW" by (rule weight_extent(1))
  have pos: "0 < real rN * real rW" using nonempty w by simp
  have mul: "real rN * real rW \<le> real n * real (weight_bound A)"
    by (intro mult_mono) (use compact_vertex_count wb_le in simp_all)
  have xy: "?x \<le> ?y" using pos mul by simp
  have x: "0 \<le> ?x"
  proof -
    have "real 1 * real 1 \<le> real rN * real rW" by (intro mult_mono) (use nonempty w in simp_all)
    then show ?thesis by simp
  qed
  have nn: "0 \<le> ?charge" by (intro mult_nonneg_nonneg posK) (simp_all del: of_nat_sum)
  have eq: "K * real Deep.volume * (real Deep.bandL)^2 / (real Deep.bandb)^2 = ?charge"
    unfolding deep_ratio_def rvol power_divide by (simp only: times_divide_eq_right)
  have branch: "(if p then a else b) \<le> c" if "a \<le> c" "b \<le> c"
    for p and a b c :: real using that by (cases p) simp_all
  have "total \<le> ?x * ?charge"
    apply (rule order_trans[OF scales])
    unfolding eq
    apply (rule branch)
    apply (rule mult_nonneg_nonneg[OF x nn])
    by (rule mult_right_mono[OF _ nn]) simp
  also have "\<dots> \<le> ?y * (K * real (3 * min (length A) (n*n) + 1) * (input_ratio n)^2)"
    by (rule mult_mono[OF xy deep_volume_input[OF n compact_volume_count posK] order_trans[OF x xy] nn])
  finally show ?thesis .
qed

theorem deep_input_correction_charges:
  "sum_list (map Deep.deep_scale_charge Deep.deep_scales) \<le> deep_input_bill n (length A) (weight_bound A)"
  unfolding deep_input_bill_def by (rule deep_scale_input[OF _ Deep.deep_all_scale_bills]) simp

theorem deep_input_loop_charges:
  "sum_list (map (Deep.deep_loop_scale F) Deep.deep_scales) \<le>
    (log 2 (real n * real (weight_bound A)) + 3) *
    (72 * real F * real (3 * min (length A) (n*n) + 1) * (input_ratio n)^2)"
  by (rule deep_scale_input[OF _ Deep.deep_all_loop_bills]) simp

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.deep_input_correction_charges
      unbounded_compaction.deep_input_loop_charges})
  then () else error "Unexpected oracle in the public correction bound"
\<close>

end
