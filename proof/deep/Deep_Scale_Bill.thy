section \<open>Scaling with the deep correction\<close>
theory Deep_Scale_Bill
  imports Deep_Correction_Bill "Mikan_Band.Band_Cost"
begin

context word_scaling
begin

lemma visited_capped:
  assumes "c \<in> set (visited_costs k p)"
  shows "\<exists>j q. c = capped j q"
  using assms
proof (induction k arbitrary: p)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "c = capped k p \<or> (\<exists>p'. c \<in> set (visited_costs k p'))"
    using Suc.prems by (auto simp: Let_def split: option.splits)
  then show ?case using Suc.IH by blast
qed

end

context word_rows
begin

definition deep_scale_charge where
  "deep_scale_charge c =
    (if 6 \<le> bandb then tsum (deep_call_work c) (deep_calls c (Suc (volume+4*N)) V (4*N))
     else tsum (call_work c) (band_calls c (Suc (volume+4*N)) V (4*N)))"

theorem deep_scale_charge_bound:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "deep_scale_charge c \<le> 9*(25317896+7*2^25)*real volume*(real bandL)^2/(real bandb)^2"
proof -
  let ?X = "real volume*(real bandL)^2" and ?b = "real bandb"
  let ?A = "25317896+7*2^25::real"
  have bp: "0 < ?b" using band_levels_bound(2)[of volume] by simp
  have nn: "0 \<le> ?X" by (intro mult_nonneg_nonneg) (simp_all del: of_nat_sum)
  show ?thesis
  proof (cases "6 \<le> bandb")
    case True
    note exp = deep_exponent_choice[OF True]
    interpret K: deep_parameters bandb "deep_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" deep_tau
      by (rule deep_parameters.intro[OF True exp(1) refl _ refl refl exp(2)]) (rule band_levels_def)
    have bl: "?b \<le> 3*real deep_tau"
      using of_nat_mono[OF less_imp_le[OF K.admissible_exponent_bounds(1)[OF exp(3)]], where 'a=real]
      by (simp only: of_nat_mult of_nat_numeral)
    have "deep_scale_charge c \<le> (3*?A*?X)/(?b*real deep_tau)"
      using deep_correction_bill[OF low True] unfolding deep_scale_charge_def
      by (simp only: if_P[OF True] mult.assoc)
    also have "\<dots> \<le> 3*(3*?A*?X)/?b^2"
      by (rule deep_exponent_rate[OF _ bp bl]) (use nn in simp)
    finally show ?thesis by (simp only: mult.assoc; simp)
  next
    case False
    have small: "?b \<le> 5" using False by simp
    have "deep_scale_charge c \<le> (3*2^25)*?X/?b" using band_scale_bill[OF low]
      unfolding deep_scale_charge_def by (simp only: if_not_P[OF False] mult.assoc)
    also have "\<dots> \<le> 9*?A*?X/?b^2"
    proof -
      have "(3*2^25)*?b \<le> (3*2^25)*5" by (rule mult_left_mono[OF small]) simp
      also have "\<dots> \<le> 9*?A" by simp
      finally have coeff: "(3*2^25)*?b \<le> 9*?A" .
      from mult_right_mono[OF coeff nn]
      show ?thesis using bp by (simp only: power2_eq_square; simp add: field_simps; algebra)
    qed
    finally show ?thesis by (simp only: mult.assoc)
  qed
qed

definition deep_loop_scale where
  "deep_loop_scale F c = (if 6 \<le> bandb then
     tsum (deep_loop_work F) (deep_calls c (Suc (volume+4*N)) V (4*N)) else 0)"

lemma deep_loop_scale_bound:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "deep_loop_scale F c \<le> 72*real F*real volume*(real bandL)^2/(real bandb)^2"
proof (cases "6 \<le> bandb")
  case False then show ?thesis by (simp add: deep_loop_scale_def del: of_nat_sum)
next
  case True
  note exp = deep_exponent_choice[OF True]
  interpret K: deep_parameters bandb "deep_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" deep_tau
    by (rule deep_parameters.intro[OF True exp(1) refl _ refl refl exp(2)]) (rule band_levels_def)
  have bl: "real bandb \<le> 3*real deep_tau"
    using of_nat_mono[OF less_imp_le[OF K.admissible_exponent_bounds(1)[OF exp(3)]], where 'a=real]
    by (simp only: of_nat_mult of_nat_numeral)
  have bp: "0 < real bandb" using True by simp
  let ?X = "3*(8*real F)*real volume*(real bandL)^2"
  have "deep_loop_scale F c \<le> ?X/(real bandb*real deep_tau)"
    unfolding deep_loop_scale_def if_P[OF True] by (rule deep_loop_tree[OF low True])
  also have "\<dots> \<le> 3*?X/(real bandb)^2"
    by (rule deep_exponent_rate[OF _ bp bl]) (simp del: of_nat_sum)
  finally show ?thesis by (simp only: mult.assoc; simp del: of_nat_sum)
qed

definition deep_correct where
  "deep_correct c =
    (if list_all (\<lambda>z. -2 \<le> z) (costs c) then map_option (!) (done_labels (deep_solve c)) else None)"

lemma deep_oracle_sound:
  assumes got: "deep_correct c = Some p"
  shows "feasible edges c V p"
proof -
  have low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
    using got checked_costs by (auto simp: deep_correct_def split: if_splits)
  obtain ys where a: "deep_solve c = Return ys" "p = (!) ys"
    using got by (cases "deep_solve c"; auto simp: deep_correct_def split: if_splits)
  have "region_answer edges c V [0..<N] (deep_solve c)" by (rule deep_root_answer[OF low])
  then have "valid_region edges c V [0..<N] ys" by (simp only: region_answer_def a mresult.case)
  then show ?thesis by (auto simp: feasible_def valid_region_def a)
qed

lemma deep_oracle_complete:
  assumes r: "restricted edges c" and low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "deep_correct c \<noteq> None"
proof -
  have ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)" unfolding checked_costs by (auto intro: low)
  have ans: "region_answer edges c V [0..<N] (deep_solve c)" by (rule deep_root_answer[OF low])
  show ?thesis using ans r unfolding deep_correct_def
    by (cases "deep_solve c"; simp only: ok if_True region_answer_def mresult.case done_labels.simps option.map option.distinct; blast)
qed

end

context staged_sssp
begin

abbreviation "deep_tagged c \<equiv> (deep_correct c,Call V (4*N) [])"

lemma deep_sound: "deep_tagged c = (Some p,t) \<Longrightarrow> feasible H.G.E c V p"
  using deep_oracle_sound by (simp add: E)
lemma deep_complete:
  "restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (deep_tagged c) \<noteq> None"
  using deep_oracle_complete by (simp add: E)

definition deep_answer where "deep_answer = solve_with_correction deep_tagged"

theorem deep_answer_correct:
  "\<exists>r. deep_answer = Some r \<and> correct_unbounded_shortest_paths N H.input 0 r"
  unfolding deep_answer_def by (rule solve_with_correction_correct[OF deep_sound deep_complete])

interpretation Sd: word_scaling V H.G.E w W H.G.saved deep_tagged
proof
  show "finite V" by simp
  show "H.G.E \<subseteq> V\<times>V" using H.G.arcs by fastforce
  show "H.G.saved \<le> Suc (bits (card V))" using H.G.certified_bits(1) by simp
  show "0 < card V" using npos by simp
  show "0 < W" by (rule H.G.wpos)
  show "-int W \<le> w u v" if "(u,v) \<in> H.G.E" for u v using H.G.arcs[of u v "w u v"] that by simp
  show "\<And>c h t. deep_tagged c = (Some h,t) \<Longrightarrow> feasible H.G.E c V h" by (rule deep_sound)
  show "\<And>c. restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (deep_tagged c) \<noteq> None"
    by (rule deep_complete)
qed

abbreviation "deep_scales \<equiv> if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then []
    else Sd.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0)"

lemma deep_visited:
  assumes visit: "c \<in> set deep_scales"
  shows "list_all (\<lambda>z. -2 \<le> z) (costs c)" "\<exists>j q. c = Sd.capped j q"
proof -
  have mem: "c \<in> set (Sd.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0))"
    using visit by (auto split: if_splits)
  note vis = Sd.visited_scales[OF Sd.first_scale, simplified card_lessThan]
  show "list_all (\<lambda>z. -2 \<le> z) (costs c)" using vis mem unfolding E checked_costs by auto
  show "\<exists>j q. c = Sd.capped j q" by (rule Sd.visited_capped[OF mem])
qed

lemma deep_scale_sum:
  fixes bill :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> real" and limit :: real
  assumes pos: "0 \<le> limit"
    and price: "\<And>c. (\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> bill c \<le> limit"
  shows "sum_list (map bill deep_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) * limit)"
proof (cases "\<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2")
  case True then show ?thesis by simp
next
  case False
  let ?j = "bits W+(H.G.H-H.G.saved)"
  let ?cs = "Sd.visited_costs ?j (\<lambda>_.0)"
  note vis = Sd.visited_scales[OF Sd.first_scale, simplified card_lessThan]
  have each: "bill c \<le> limit" if mem: "c \<in> set ?cs" for c
  proof -
    have low: "-2 \<le> c u v" if "(u,v) \<in> edges" for u v using vis mem that unfolding E by auto
    show ?thesis by (rule price[OF low])
  qed
  have sum: "sum_list (map bill ?cs) \<le> real (length ?cs)*limit"
    unfolding sum_list_const_real[symmetric] by (rule sum_list_mono) (rule each)
  have l: "length ?cs \<le> ?j" using vis by simp
  have t: "real (length ?cs) \<le> log 2 (real N*real W)+3-real H.G.saved"
    by (rule order_trans[of _ "real ?j"]) (use l Sd.rounds_log in simp_all)
  have "sum_list (map bill ?cs) \<le> (log 2 (real N*real W)+3-real H.G.saved)*limit"
    by (rule order_trans[OF sum mult_right_mono[OF t pos]])
  then show ?thesis by (simp only: if_not_P[OF False])
qed

theorem deep_all_scale_bills:
  "sum_list (map deep_scale_charge deep_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) *
      (9*(25317896+7*2^25)*real volume*(real bandL)^2/(real bandb)^2))"
  by (rule deep_scale_sum[OF _ deep_scale_charge_bound]) (simp del: of_nat_sum)

theorem deep_all_loop_bills:
  "sum_list (map (deep_loop_scale F) deep_scales) \<le>
    (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved) *
      (72*real F*real volume*(real bandL)^2/(real bandb)^2))"
  by (rule deep_scale_sum[OF _ deep_loop_scale_bound]) (simp del: of_nat_sum)

end

definition deep_core_answer where "deep_core_answer = solve_from_rows staged_sssp.deep_answer"

definition deep_public where "deep_public = solve_reachable deep_core_answer"

context unbounded_compaction
begin

lemma deep_public_core:
  "\<exists>r. deep_core_answer C (length ns) edgeweight = Some r \<and>
    correct_unbounded_shortest_paths (length ns) C 0 r"
  unfolding deep_core_answer_def
  by (rule solve_from_rows_correct[where solver=staged_sssp.deep_answer, OF staged_sssp.deep_answer_correct])

end

theorem deep_public_correct:
  "(\<exists>r. deep_public n A s = Some r) \<longleftrightarrow> valid_unbounded_input n A s"
  "deep_public n A s = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
  unfolding deep_public_def
  by (rule solve_reachable_correct[OF unbounded_compaction.deep_public_core] | assumption)+

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms deep_public_correct staged_sssp.deep_all_scale_bills staged_sssp.deep_all_loop_bills}) then ()
  else error "The deep split correctness or cost theorem depends on an oracle"
\<close>

end
