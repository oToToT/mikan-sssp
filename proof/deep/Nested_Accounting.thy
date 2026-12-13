section \<open>The cost of a chain of band merges\<close>
theory Nested_Accounting
  imports Deep_Merge_Accounting
begin

text \<open>Use the same domains, piece lists and round limits as
  \<open>merge_layers\<close>. The first merge reads restrictions of the padded
  children. Subsequent merges read restrictions of exact leaves and
  one copy of each band, including repeated occurrences.\<close>

fun layers_bill where
  "layers_bill vol ks bi P [] =
    Suc bi * (vol P + sum_list (map (\<lambda>(K,e). vol (K \<inter> P)) ks))"
| "layers_bill vol ks bi P ((outs,w,bo)#ls) =
    layers_bill vol ks bi (band_union outs) ls +
    Suc bo * (vol P + sum_list (map (vol \<circ> snd) outs))"

definition frontier_bill where
  "frontier_bill vol nd ls = layers_bill vol (node_kids nd) (inner_limit nd)
    (node_domain nd) (all_layers nd ls)"

lemma frontier_bill_empty[simp]:
  "frontier_bill vol nd [] = merge_bill vol nd"
  by (cases nd) (simp add: frontier_bill_def merge_bill_def)

definition middle_layer where
  "middle_layer nd plan w bm = deep_layer (band_union (node_outer nd)) plan w bm"

context band_divider
begin

lemma band_union_cost:
  assumes "A \<subseteq> V"
  shows "G.vol (band_union (layer_pieces A plan w)) \<le> peel_mass w A plan"
proof -
  have fin: "\<forall>K\<in>set (exact_peels w (deep_exact A plan)). finite (id K)"
    using assms exact_peel_sub[where tr="deep_exact A plan" and w=w]
    by (auto intro: G.finite_sub dest: subset_trans)
  show ?thesis using vol_Union_le[OF fin] by (simp add: band_union_def exact_peels_def comp_def)
qed

lemma layer_copies:
  assumes P: "P \<subseteq> V" and plan: "deep_plan_ok E c t P plan" and A: "A \<subseteq> P"
  shows "sum_list (map (G.vol \<circ> snd) (layer_pieces A plan w)) = G.vol A + peel_mass w A plan"
proof -
  have ok: "cut_ok E c (deep_exact A plan)" by (rule deep_plan_exact[OF plan A])
  have sub: "verts (deep_exact A plan) \<subseteq> V" using P A by simp
  show ?thesis using exact_pieces_mass[OF ok sub, of w]
    by (simp only: map_map[symmetric] tagged_pieces_sets deep_exact_verts)
qed

lemma padded_copies:
  assumes P: "P \<subseteq> V" and plan: "deep_plan_ok E c t P plan" and A: "A \<subseteq> P"
  shows "(\<Sum>(K,e)\<leftarrow>deep_children P plan. G.vol (K \<inter> A)) + G.vol P \<le>
    G.vol A + sum_list (map (G.vol \<circ> fst) (deep_children P plan))"
proof -
  have ref: "padded_refinement E c t P (map fst (deep_children P plan))" by (rule deep_plan_padded[OF plan])
  have eq: "P \<inter> A = A" using A by blast
  from inner_cover_incidence[where mass="(!) mass" and U=A, OF ref G.finite_sub[OF P]]
  show ?thesis unfolding G.vol_def[abs_def] eq by (simp add: comp_def case_prod_unfold)
qed

theorem nested_bill:
  fixes Y Z X :: real and bi bo :: nat and nd :: band_node
  assumes P: "P \<subseteq> V" and plan: "deep_plan_ok E c t P plan"
    and peel: "real (peel_mass w P plan) \<le> Y" "real (peel_mass W P plan) \<le> Z"
    and padding: "(\<Sum>x\<leftarrow>deep_children P plan. real (G.vol (fst x)))-real (G.vol P) \<le> X"
  defines "nd \<equiv> deep_band_node P plan t W bi bo"
  shows "real (frontier_bill G.vol nd [middle_layer nd plan w bm]) \<le>
    real (Suc bi)*(2*Y+X) + real (Suc bm)*(2*Z+Y) + real (Suc bo)*(2*real (G.vol P)+Z)"
proof -
  let ?U = "band_union (layer_pieces P plan W)"
  let ?A = "band_union (layer_pieces ?U plan w)"
  let ?ks = "deep_children P plan"
  let ?I = "sum_list (map (\<lambda>(K,e). G.vol (K \<inter> ?A)) ?ks)"
  have U: "?U \<subseteq> P" and A: "?A \<subseteq> ?U" by (rule layer_pieces_sub)+
  have UV: "?U \<subseteq> V" by (rule subset_trans[OF U P])
  have middle: "real (peel_mass w ?U plan) \<le> Y"
    by (rule order_trans[OF of_nat_mono[OF peel_mass_mono[OF U P le_refl]] peel(1)])
  have ua: "real (G.vol ?U) \<le> Z" "real (G.vol ?A) \<le> Y"
    by (rule order_trans[OF of_nat_mono[OF band_union_cost[OF P]] peel(2)],
        rule order_trans[OF of_nat_mono[OF band_union_cost[OF UV]] middle])
  have inc: "real ?I + real (G.vol P) \<le> real (G.vol ?A) +
      real (sum_list (map (G.vol \<circ> fst) ?ks))"
    using of_nat_mono[OF padded_copies[OF P plan subset_trans[OF A U]], where 'a=real]
    by (simp only: of_nat_add)
  have work: "real (G.vol ?A) + real ?I \<le> 2*Y+X"
    using ua(2) inc padding by (simp only: real_sum_list comp_def; linarith)
  have m: "real (G.vol ?U) + (real (G.vol ?U) + real (peel_mass w ?U plan)) \<le> 2*Z+Y"
    using ua(1) middle by linarith
  have o: "real (G.vol P) + (real (G.vol P) + real (peel_mass W P plan)) \<le> 2*real (G.vol P)+Z"
    using peel(2) by linarith
  show ?thesis
    unfolding nd_def frontier_bill_def middle_layer_def deep_band_node_def deep_layer_def
      band_node.sel layers_bill.simps layer_copies[OF P plan subset_refl] layer_copies[OF P plan U]
      of_nat_add of_nat_mult
    by (intro add_mono mult_left_mono work m o) simp_all
qed

end

end
