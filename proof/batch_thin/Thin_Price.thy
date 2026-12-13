section \<open>Charging the heavy ending with either peel width\<close>
theory Thin_Price
  imports Thin_Grid
begin

context thin_grid
begin

lemma thin_copy_price:
  assumes M: "batch_v P \<le> 8*C"
  shows "2 * real (G.vol P div blocks) \<le> real width*C/(6*real L)"
    "2 * real (G.vol P div (384*L)) \<le> C/(12*real L)"
proof -
  have p: "0 < real L" "0 < real blocks" using B.params_pos hp by simp_all
  have g: "0 \<le> C" using M by linarith
  have bound: "384*real L \<le> real width*real blocks"
    using of_nat_eq_iff[where 'a=real, THEN iffD2, OF grid_size] by simp
  have "2 * real (G.vol P div blocks) \<le> 2 * (batch_v P / real blocks)"
    by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> real width*batch_v P/(192*real L)"
    using mult_right_mono[OF bound, of "batch_v P"] p by (simp add: field_simps mult_ac)
  also have "\<dots> \<le> real width*(32*C)/(192*real L)"
    by (intro divide_right_mono mult_left_mono) (use M g in linarith)+
  also have "\<dots> = real width*C/(6*real L)" by (simp add: field_simps)
  finally show "2 * real (G.vol P div blocks) \<le> real width*C/(6*real L)" .
  have "2 * real (G.vol P div (384*L)) \<le> 2*(batch_v P / real (384*L))"
    by (rule mult_left_mono[OF of_nat_div_le_of_nat]) simp
  also have "\<dots> \<le> C/(12*real L)" using p M g by (simp add: field_simps; linarith)
  finally show "2 * real (G.vol P div (384*L)) \<le> C/(12*real L)" .
qed

theorem thin_node_bill:
  assumes PV: "P \<subseteq> V" and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P T ori D)"
    and M: "batch_v P \<le> 8*C"
  shows "real (merge_bill G.vol (thin_node P T)) \<le>
    real (Suc (128*(4*width*blocks)))*(2*(real width*C/(6*real L))+C/(12*real L)) +
    real (Suc (512*blocks))*(2*batch_v P+real width*C/(6*real L))"
proof -
  note os = direction_post[where out=True, OF PV big]
  note ins = direction_post[where out=False, OF PV big]
  note plan = thin_plan_children[OF PV big]
  let ?A = "{v\<in>P. set_height P T True v \<le> threshold_at P T True}"
  let ?Z = "\<lambda>Q out. band peel (set_height P T out) (threshold_at P T out) Q"
  have un: "{v\<in>R. h v \<le> r} \<union> {v\<in>R. r < h v} = R" for R and h :: "nat \<Rightarrow> int" and r by auto
  have z: "G.vol (?Z ?A False) \<le> G.vol (?Z P False)"
    by (rule G.vol_mono) (use PV in \<open>auto simp: band_def\<close>)
  have bound: "B.peel_mass peel P (thin_plan P T) \<le> 2 * (G.vol P div blocks)"
    using z ins(7) os(7) by (simp only: thin_plan_def deep_exact.simps exact_peels_simps verts.simps un
      list.map sum_list.Cons sum_list.Nil append_Nil append_Cons; arith)
  have peel: "real (B.peel_mass peel P (thin_plan P T)) \<le> real width*C/(6*real L)"
    using of_nat_mono[OF bound, where 'a=real] thin_copy_price(1)[OF M] by simp
  have total: "(\<Sum>x\<leftarrow>deep_children P (thin_plan P T). G.vol (fst x)) \<le> G.vol P + 2*(G.vol P div (384*L))"
    using seed_overlap[OF PV os(3,4) ins(3,4)] os(6) ins(6)
    by (simp only: plan(2) list.map sum_list.Cons sum_list.Nil fst_conv; arith)
  have excess: "(\<Sum>x\<leftarrow>deep_children P (thin_plan P T). batch_v (fst x))-batch_v P \<le> C/(12*real L)"
    using of_nat_mono[OF total, where 'a=real] thin_copy_price(2)[OF M]
    by (simp only: of_nat_add of_nat_mult of_nat_numeral real_sum_list; linarith)
  show ?thesis unfolding thin_node_def length
    by (rule B.deep_merge_bill_real_bound[OF PV plan(1) peel excess, unfolded length])
qed

end

end
