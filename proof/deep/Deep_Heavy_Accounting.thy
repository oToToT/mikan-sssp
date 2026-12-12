section \<open>The two merges at the heavy ending\<close>
theory Deep_Heavy_Accounting
  imports Deep_Heavy "Mikan_Band.Band_Bill"
begin

context band_divider
begin

lemma ending_prefix_band_mass:
  assumes P: "P \<subseteq> V" and trace: "settled_balls E c P s out (4*D) mass ps"
  defines "i \<equiv> heavy_pick_on (G.vol P) (\<lambda>k. prefix_weight mass ps (ending_radius k))"
  shows "G.vol (prefix_band ps (ending_radius i) hw) \<le> G.vol P div bH"
proof -
  interpret S: settled_balls E c P s out "4*D" mass ps by (rule trace)
  let ?f = "\<lambda>k. prefix_weight mass ps (ending_radius k)"
  have mono: "ending_radius j \<le> ending_radius k" if "j \<le> k" for j k
    using wide_radius_mono[OF that, of D hS] by (simp add: ending_radius_def)
  have r: "ending_radius k \<le> 2*(4*D)" if "k \<le> hS" for k
  proof -
    have "ending_radius hS = 8*D" using params_pos(5) by (simp add: ending_radius_def wide_radius_def)
    then show ?thesis using mono[OF that] by simp
  qed
  have step: "ending_radius j + hw \<le> ending_radius (j+bG)" for j
  proof -
    have "D*bG div hS = hw" using params_pos by (simp add: hS_def hw_def mult_ac)
    then show ?thesis using wide_radius_step[of D hS j bG] by (simp add: ending_radius_def add.assoc)
  qed
  have f: "?f k = G.vol (S.ball (ending_radius k))" if "k \<le> hS" for k
    using S.prefix_facts(2)[OF r[OF that]] unfolding G.vol_def .
  have peak: "?f hS \<le> G.vol P" unfolding f[OF order_refl] by (rule G.vol_mono[OF S.ball_sub P])
  have grows: "?f j \<le> ?f (Suc j)" for j by (rule prefix_weight_mono, rule mono) simp
  obtain k where k: "k<bH" "4*bG*k+bG \<le> i" "i < 4*bG*k+3*bG"
    "?f (4*bG*Suc k)-?f (4*bG*k) \<le> G.vol P div bH"
    using heavy_pick_on_found[OF peak grows] unfolding i_def by blast
  have top: "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k in simp)
  have lo: "ending_radius (4*bG*k)+hw \<le> ending_radius i"
    by (rule order_trans[OF step mono]) (rule k(2))
  have hi: "ending_radius i+hw \<le> ending_radius (4*bG*Suc k)"
    by (rule order_trans[OF step mono]) (use k(3) in simp)
  have "S.vol (prefix_band ps (ending_radius i) hw) \<le>
    S.vol (S.ball (ending_radius (4*bG*Suc k))) - S.vol (S.ball (ending_radius (4*bG*k)))"
    by (rule S.prefix_band_vol[OF lo hi r[OF top]])
  then show ?thesis using k(4) f[OF top] f[of "4*bG*k"] top unfolding G.vol_def by simp
qed

theorem ending_merge_bill:
  assumes P: "P \<subseteq> V" and out: "settled_balls E c P s True (4*D) mass ps"
    and inward: "settled_balls E c P s False (4*D) mass qs"
    and lawful: "band_lawful E c d (ending_node P ps qs)"
  shows "merge_bill G.vol (ending_node P ps qs) \<le> 8192*(bG+bH)*G.vol P"
proof -
  let ?T = "G.vol P" and ?node = "ending_node P ps qs"
  let ?u = "band_union (node_outer ?node)"
  let ?i = "heavy_pick_on ?T (\<lambda>k. prefix_weight mass ps (ending_radius k))"
  let ?j = "heavy_pick_on ?T (\<lambda>k. prefix_weight mass qs (ending_radius k))"
  let ?Bp = "prefix_band ps (ending_radius ?i) hw" and ?Bq = "prefix_band qs (ending_radius ?j) hw"
  let ?oc = "prefix_ball ps (ending_radius ?i)"
  let ?op = "prefix_ball ps (ending_radius (Suc ?i))"
  let ?ic = "prefix_ball qs (ending_radius ?j)" and ?ip = "prefix_ball qs (ending_radius (Suc ?j))"
  let ?ks = "[(?op-?ic,d), (?op \<inter> ?ip,d div 2), (P-?oc,d)]"
  let ?outs = "[(Some (0::nat),?oc-?ic), (None,?oc \<inter> ?Bq), (Some 1,?oc \<inter> ?ic), (None,?Bp), (Some 2,P-?oc)]"
  have node: "?node = Band_Node P ?ks ht (128*hS) ?outs hw (512*bH)"
    unfolding ending_node_def band_heavy_node_at_def Let_def by simp
  have u: "?u = (?oc \<inter> ?Bq) \<union> ?Bp"
    by (simp add: node band_union_simps)
  have fin: "finite ?Bq" "finite ?Bp" by (simp_all add: prefix_ball_def prefix_band_def)
  have v: "G.vol ?Bp \<le> ?T div bH" "G.vol ?Bq \<le> ?T div bH"
    by (rule ending_prefix_band_mass[OF P out], rule ending_prefix_band_mass[OF P inward])
  have "G.vol ?u \<le> G.vol (?oc \<inter> ?Bq) + G.vol ?Bp"
    unfolding u by (rule vol_Un_le) (use fin in simp_all)
  also have "\<dots> \<le> G.vol ?Bq + G.vol ?Bp" by (rule add_right_mono[OF vol_Int_le[OF fin(1)]])
  also have "\<dots> \<le> 2*(?T div bH)" using v by simp
  finally have width: "G.vol ?u \<le> 2*(?T div bH)" .
  have bill: "merge_bill G.vol ?node \<le> Suc (128*hS)*(4*G.vol ?u) + Suc (512*bH)*(6*?T)"
  proof -
    have lens: "Suc (length ?ks) = 4" "Suc (length ?outs) = 6" by simp_all
    have bound: "merge_bill G.vol ?node \<le> Suc (128*hS)*(Suc (length ?ks)*G.vol (band_union ?outs)) +
        Suc (512*bH)*(Suc (length ?outs)*?T)"
      unfolding node by (rule lawful_bill[OF P lawful[unfolded node]])
    show ?thesis using bound unfolding lens node by (simp only: band_node.sel)
  qed
  have inner: "Suc (128*hS) \<le> 513*(bG*bH)" using params_pos(1,4) by (simp add: hS_def)
  have outer: "Suc (512*bH) \<le> 513*bH" using params_pos(4) by simp
  have scan: "4*G.vol ?u \<le> 8*(?T div bH)" using width by arith
  have "merge_bill G.vol ?node \<le> (513*(bG*bH))*(8*(?T div bH)) + (513*bH)*(6*?T)"
    by (rule order_trans[OF bill add_mono[OF mult_le_mono[OF inner scan] mult_le_mono1[OF outer]]])
  also have "\<dots> = 4104*bG*(bH*(?T div bH)) + 3078*bH*?T" by (simp add: mult_ac)
  also have "\<dots> \<le> 4104*bG*?T + 3078*bH*?T"
    by (rule add_right_mono[OF mult_le_mono2[OF times_div_less_eq_dividend]])
  also have "\<dots> \<le> 8192*(bG+bH)*?T" by (simp add: algebra_simps; arith)
  finally show ?thesis .
qed

end

end
