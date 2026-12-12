section \<open>Cost of the two merges at a heavy seed\<close>
theory Batch_Seed_Bill
  imports Batch_Kids "Mikan_Deep.Deep_Combined_Accounting"
begin

context band_csr
begin

lemma seed_overlap:
  assumes P: "P \<subseteq> V" and out: "outercore \<subseteq> A" "A \<subseteq> P" and ins: "I \<subseteq> B" "B \<subseteq> P"
  shows "G.vol (A-I) + G.vol (A \<inter> B) + G.vol (P-outercore)
    \<le> G.vol P + (G.vol A - G.vol outercore) + (G.vol B - G.vol I)"
proof -
  have AV: "A \<subseteq> V" and BV: "B \<subseteq> V" using P out ins by blast+
  have save: "G.vol (A-I) + G.vol (A \<inter> B) =
    G.vol ((A-I) \<union> (A \<inter> B)) + G.vol ((A-I) \<inter> (A \<inter> B))"
    unfolding G.vol_def by (rule sum.union_inter[symmetric])
      (use G.finite_sub[OF AV] in auto)
  have first: "G.vol ((A-I) \<union> (A \<inter> B)) \<le> G.vol A"
    by (rule G.vol_mono[OF _ AV]) auto
  have second: "G.vol ((A-I) \<inter> (A \<inter> B)) \<le> G.vol (B-I)"
    by (rule G.vol_mono) (use BV in auto)
  have tail: "G.vol (P-outercore) = G.vol P-G.vol outercore" by (rule G.vol_diff[OF subset_trans[OF out] P])
  have diff: "G.vol (B-I) = G.vol B-G.vol I" by (rule G.vol_diff[OF ins(1) BV])
  show ?thesis using save first second tail diff G.vol_mono[OF subset_trans[OF out] P] by arith
qed

lemma two_widths:
  assumes M: "batch_v P \<le> 8*C"
  shows "2 * real (G.vol P div B.bH) \<le> real B.bG*C/(6*real L)"
    "2 * real (G.vol P div (384*L)) \<le> C/(12*real L)"
proof -
  have p: "0 < real L" "0 < real B.bH" using B.params_pos by simp_all
  have g: "0 \<le> C" using M by linarith
  have bound: "384*real L \<le> real B.bG*real B.bH"
    using of_nat_mono[OF B.heavy_blocks, where 'a=real] by simp
  have "2 * real (G.vol P div B.bH) \<le> 2 * (batch_v P / real B.bH)"
    by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> real B.bG*batch_v P/(192*real L)"
    using mult_right_mono[OF bound, of "batch_v P"] p by (simp add: field_simps mult_ac)
  also have "\<dots> \<le> real B.bG*(32*C)/(192*real L)"
    by (intro divide_right_mono mult_left_mono) (use M g in linarith)+
  also have "\<dots> = real B.bG*C/(6*real L)" by (simp add: field_simps)
  finally show "2 * real (G.vol P div B.bH) \<le> real B.bG*C/(6*real L)" .
  have "2 * real (G.vol P div (384*L)) \<le> 2*(batch_v P / real (384*L))"
    by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> C/(12*real L)" using p M g by (simp add: field_simps; linarith)
  finally show "2 * real (G.vol P div (384*L)) \<le> C/(12*real L)" .
qed

theorem seed_node_bill:
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and big: "heavy_seed X P T"
    and M: "batch_v P \<le> 8*C"
  shows "real (merge_bill G.vol (seed_node P T)) \<le>
    real (Suc (128*(4*B.bG*B.bH)))*(2*(real B.bG*C/(6*real L))+C/(12*real L)) +
    real (Suc (512*B.bH))*(2*batch_v P+real B.bG*C/(6*real L))"
proof -
  have PV: "P \<subseteq> V" using X P by blast
  note os = heavy_direction[where out=True, OF X P big]
  note ins = heavy_direction[where out=False, OF X P big]
  note plan = seed_plan_children[OF X P big]
  let ?A = "{v\<in>P. set_height P T True v \<le> set_threshold P T True}"
  let ?Z = "\<lambda>Q out. band B.hw (set_height P T out) (set_threshold P T out) Q"
  have un: "{v\<in>R. h v \<le> r} \<union> {v\<in>R. r < h v} = R" for R and h :: "nat \<Rightarrow> int" and r by auto
  have z: "G.vol (?Z ?A False) \<le> G.vol (?Z P False)"
    by (rule G.vol_mono) (use PV in \<open>auto simp: band_def\<close>)
  have bound: "B.peel_mass B.hw P (seed_plan P T) \<le> 2 * (G.vol P div B.bH)"
    using z ins(7) os(7) by (simp only: seed_plan_def deep_exact.simps exact_peels_simps verts.simps un
      list.map sum_list.Cons sum_list.Nil append_Nil append_Cons; arith)
  have peel: "real (B.peel_mass B.hw P (seed_plan P T)) \<le> real B.bG*C/(6*real L)"
    using of_nat_mono[OF bound, where 'a=real] two_widths(1)[OF M] by simp
  have total: "(\<Sum>x\<leftarrow>deep_children P (seed_plan P T). G.vol (fst x)) \<le> G.vol P + 2*(G.vol P div (384*L))"
    using seed_overlap[OF PV os(3,4) ins(3,4)] os(6) ins(6)
    by (simp only: plan(2) list.map sum_list.Cons sum_list.Nil fst_conv; arith)
  have excess: "(\<Sum>x\<leftarrow>deep_children P (seed_plan P T). batch_v (fst x))-batch_v P \<le> C/(12*real L)"
    using of_nat_mono[OF total, where 'a=real] two_widths(2)[OF M]
    by (simp only: of_nat_add of_nat_mult of_nat_numeral real_sum_list; linarith)
  show ?thesis unfolding seed_node_def B.hS_def
    by (rule B.deep_merge_bill_real_bound[OF PV plan(1) peel excess, unfolded B.hS_def])
qed

end

end
