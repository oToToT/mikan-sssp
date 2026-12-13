section \<open>Summing the correction charges at the scales visited\<close>
theory Grid_Scales
  imports Grid_Correction
begin

definition grid_bill where
  "grid_bill v = 3*(25283682*real (band_bits v)+7*2^25)*real v*real ((2::nat)^band_bits v)^12"

context word_rows
begin

definition grid_scale_charge where
  "grid_scale_charge c = Recursion_Cost.tsum (grid_call_work c) (grid_calls c (Suc (volume+4*N)) V (4*N))"

theorem grid_scale_charge_bound:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "grid_scale_charge c \<le> grid_bill volume"
  unfolding grid_scale_charge_def grid_bill_def by (rule grid_correction_bill[OF low])

end

context staged_sssp
begin

interpretation Sgrid: word_scaling V H.G.E w W H.G.saved grid_tagged
proof
  show "finite V" by simp
  show "H.G.E \<subseteq> V\<times>V" using H.G.arcs by fastforce
  show "H.G.saved \<le> Suc (bits (card V))" using H.G.certified_bits(1) by simp
  show "0 < card V" using npos by simp
  show "0 < W" by (rule H.G.wpos)
  show "-int W \<le> w u v" if "(u,v) \<in> H.G.E" for u v using H.G.arcs[of u v "w u v"] that by simp
  show "\<And>c h t. grid_tagged c = (Some h,t) \<Longrightarrow> feasible H.G.E c V h" by (rule grid_sound)
  show "\<And>c. restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (grid_tagged c) \<noteq> None"
    by (rule grid_complete)
qed

abbreviation "grid_scales \<equiv> if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then []
    else Sgrid.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0)"

lemma grid_visited:
  assumes visit: "c \<in> set grid_scales"
  shows "list_all (\<lambda>z. -2 \<le> z) (costs c)" "\<exists>j q. c = Sgrid.capped j q"
proof -
  have mem: "c \<in> set (Sgrid.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0))"
    using visit by (auto split: if_splits)
  note vis = Sgrid.visited_scales[OF Sgrid.first_scale, simplified card_lessThan]
  show "list_all (\<lambda>z. -2 \<le> z) (costs c)" using vis mem unfolding E checked_costs by auto
  show "\<exists>j q. c = Sgrid.capped j q" by (rule Sgrid.visited_capped[OF mem])
qed

lemma grid_scale_sum:
  fixes bill :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> real" and limit :: real
  assumes pos: "0 \<le> limit"
    and price: "\<And>c. (\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> bill c \<le> limit"
  shows "sum_list (map bill grid_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) * limit)"
proof (cases "\<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2")
  case True then show ?thesis by simp
next
  case False
  let ?j = "bits W+(H.G.H-H.G.saved)"
  let ?cs = "Sgrid.visited_costs ?j (\<lambda>_.0)"
  note vis = Sgrid.visited_scales[OF Sgrid.first_scale, simplified card_lessThan]
  have each: "bill c \<le> limit" if mem: "c \<in> set ?cs" for c
  proof -
    have low: "-2 \<le> c u v" if "(u,v) \<in> edges" for u v using vis mem that unfolding E by auto
    show ?thesis by (rule price[OF low])
  qed
  have sum: "sum_list (map bill ?cs) \<le> real (length ?cs)*limit"
    unfolding sum_list_const_real[symmetric] by (rule sum_list_mono) (rule each)
  have l: "length ?cs \<le> ?j" using vis by simp
  have t: "real (length ?cs) \<le> log 2 (real N*real W)+3-real H.G.saved"
    by (rule order_trans[of _ "real ?j"]) (use l Sgrid.rounds_log in simp_all)
  have "sum_list (map bill ?cs) \<le> (log 2 (real N*real W)+3-real H.G.saved)*limit"
    by (rule order_trans[OF sum mult_right_mono[OF t pos]])
  then show ?thesis by (simp only: if_not_P[OF False])
qed

theorem grid_all_scale_bills:
  "sum_list (map grid_scale_charge grid_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) * grid_bill volume)"
  by (rule grid_scale_sum[OF _ grid_scale_charge_bound])
    (simp add: grid_bill_def del: of_nat_sum)

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms grid_public_correct staged_sssp.grid_all_scale_bills
      word_rows.grid_fallback_trace_paid}) then ()
  else error "Two-grid correctness or scaling charges depend on an oracle"
\<close>

end
