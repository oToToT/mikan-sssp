section \<open>Paying for all wide cuts, including earlier batches\<close>
theory Batch_Wide_Bill
  imports Batch_Output
begin

context band_csr
begin

abbreviation "batch_v A \<equiv> real (G.vol A)"
abbreviation "batch_phi A \<equiv> Phi (real L) (batch_v A) (real d)"
abbreviation "batch_density X \<equiv> density (real L) (batch_v X) (real d)"
abbreviation "pad_credit X K \<equiv> size_diameter_credit (batch_v X) (real d) (batch_v K) (real d)"
abbreviation "batch_w e \<equiv> D div (4*batch_count e)"

lemma cut_payment:
  fixes K R :: "nat set"
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and M: "0 < G.vol X" and hit: "recorded X e P z"
  defines "K \<equiv> batch_pad P z" and "R \<equiv> after_wide_cut P (Some z)"
  shows "K \<subseteq> P" "8*G.vol K \<le> 7*G.vol X" "\<not> K \<subseteq> R"
    "batch_v (batch_band P (batch_w e) z) \<le> real B.bG * pad_credit X K/(6*real L)"
    "batch_v K + batch_v R - batch_v P \<le> pad_credit X K/(12*real L)"
    "batch_phi K + batch_v R * batch_density X \<le> batch_v P * batch_density X"
proof -
  let ?a = "G.vol (P-R)" and ?p = "G.vol K" and ?M = "G.vol X"
  have PV: "P \<subseteq> V" using P X by blast
  have W: "D * B.bG div batch_k e = batch_w e"
  proof -
    have "batch_k e = (4 * batch_count e) * B.bG" by (simp add: mult_ac)
    then show ?thesis using B.params_pos by simp
  qed
  have data: "P-R \<subseteq> K" "K \<subseteq> P" "0 < ?a" "4*?a \<le> ?M"
    "?p-?a \<le> ?a * deficit ?M ?a div (24*L)"
    "G.vol (batch_band P (batch_w e) z) \<le> ?a * (deficit ?M ?a * B.bG) div (12*L)"
    using hit unfolding recorded_def wide_receipt_def Let_def K_def R_def W by blast+
  show "K \<subseteq> P" by (rule data(2))
  have nonempty: "P - R \<noteq> {}" using data(3) by (metis G.vol_def sum.empty not_less0)
  show "\<not> K \<subseteq> R" using nonempty data(1) by blast
  have KV: "K \<subseteq> V" using PV data(2) by blast
  have ap: "?a \<le> ?p" by (rule G.vol_mono[OF data(1) KV])
  have KX: "?p \<le> ?M" by (rule G.vol_mono[OF subset_trans[OF data(2) P] X])
  have thin: "(?p-?a)*(24*L) \<le> ?a * deficit ?M ?a"
    by (rule order_trans[OF mult_le_mono1[OF data(5)] div_times_less_eq_dividend])
  also have "\<dots> \<le> ?a * L" by (rule mult_le_mono2[OF deficit_le[OF G.vol_le[OF X]]])
  finally have "(?p-?a)*24 \<le> ?a" using G.L_pos by (simp add: mult.assoc)
  then have skin: "24*?p \<le> 25*?a" using ap by arith
  show "8*?p \<le> 7*?M" using skin data(4) by arith
  have R: "R \<subseteq> P" unfolding R_def by (rule after_wide_sub)
  have rem: "G.vol (P-R) = G.vol P - G.vol R"
    unfolding G.vol_def by (rule sum_diff_nat[OF G.finite_sub[OF subset_trans[OF R PV]] R])
  have loss: "real ?a = batch_v P - batch_v R" unfolding rem by (rule of_nat_diff[OF G.vol_mono[OF R PV]])
  have eq: "pad_credit X K = real ?p * (log 2 (real ?M) - log 2 (real ?p))"
    by (simp add: size_diameter_credit_def)
  note paid = thin_nat_cut_charges[OF data(3) ap skin data(4) B.params_pos(6) data(6,5)]
  show "batch_v (batch_band P (batch_w e) z) \<le> real B.bG * pad_credit X K/(6*real L)"
    unfolding eq by (rule paid(1))
  show "batch_v K + batch_v R - batch_v P \<le> pad_credit X K/(12*real L)"
    using paid(2) unfolding loss eq by linarith
  have Xne: "X \<noteq> {}" using M by (auto simp: G.vol_def)
  have "batch_phi K \<le> real ?a * batch_density X"
    by (rule thin_pad_potential[OF _ _ G.log_vol_le[OF X Xne] ap KX thin[unfolded deficit_def]])
      (use G.L_pos diam in simp_all)
  then show "batch_phi K + batch_v R * batch_density X \<le> batch_v P * batch_density X"
    unfolding loss left_diff_distrib by linarith
qed

end


context band_csr
begin

theorem path_payments:
  assumes X: "X \<subseteq> V" and M: "0 < G.vol X" and A: "A \<subseteq> X"
    and path: "cut_path (recorded X e) A cs R"
  shows "(\<forall>K\<in>set (path_pads cs A). K \<subseteq> A \<and> 8*G.vol K \<le> 7*G.vol X \<and> \<not> K \<subseteq> R) \<and>
    (\<Sum>K\<leftarrow>exact_peels (batch_w e) (deep_exact A (path_plan cs A d)). batch_v K)
         \<le> (\<Sum>K\<leftarrow>path_pads cs A. real B.bG * pad_credit X K/(6*real L)) \<and>
    (\<Sum>K\<leftarrow>path_pads cs A. batch_v K) + batch_v R - batch_v A
         \<le> (\<Sum>K\<leftarrow>path_pads cs A. pad_credit X K/(12*real L)) \<and>
    (\<Sum>K\<leftarrow>path_pads cs A. batch_phi K) + batch_v R * batch_density X
         \<le> batch_v A * batch_density X"
  using A path
proof (induction cs arbitrary: A)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  let ?K = "batch_pad A z" and ?P = "after_wide_cut A (Some z)"
  have step: "recorded X e A z" and tail: "cut_path (recorded X e) ?P cs R"
    using Cons.prems by auto
  have sub: "?P \<subseteq> A" by (rule after_wide_sub)
  have rest: "R \<subseteq> ?P" by (rule cut_path_result(1)[OF tail])
  note pay = cut_payment[OF X Cons.prems(1) M step]
  note ih = Cons.IH[OF subset_trans[OF sub Cons.prems(1)] tail]
  have pads: "path_pads (z#cs) A = ?K # path_pads cs ?P"
    by (cases z) (auto split: prod.splits)
  have peel: "(\<Sum>K\<leftarrow>exact_peels (batch_w e) (deep_exact A (path_plan (z#cs) A d)). batch_v K) =
    batch_v (batch_band A (batch_w e) z) +
    (\<Sum>K\<leftarrow>exact_peels (batch_w e) (deep_exact ?P (path_plan cs ?P d)). batch_v K)"
  proof -
    obtain h r out p where z: "z = (h,r,out,p)" by (cases z) auto
    show ?thesis unfolding z batch_band.simps by (rule wide_peels_step[where select=read_cut]) simp
  qed
  have kids: "\<forall>K\<in>set (path_pads (z#cs) A). K \<subseteq> A \<and> 8*G.vol K \<le> 7*G.vol X \<and> \<not> K \<subseteq> R"
  proof (intro ballI)
    fix K assume k: "K \<in> set (path_pads (z#cs) A)"
    show "K \<subseteq> A \<and> 8*G.vol K \<le> 7*G.vol X \<and> \<not> K \<subseteq> R"
    proof (cases "K = ?K")
      case True
      have away: "\<not> ?K \<subseteq> R" proof
        assume kR: "?K \<subseteq> R"
        show False by (rule notE[OF pay(3) subset_trans[OF kR rest]])
      qed
      show ?thesis unfolding True by (intro conjI pay(1,2) away)
    next
      case False
      have k': "K \<in> set (path_pads cs ?P)" using k False unfolding pads by simp
      note prev = bspec[OF conjunct1[OF ih] k']
      show ?thesis by (rule conjI[OF subset_trans[OF conjunct1[OF prev] sub] conjunct2[OF prev]])
    qed
  qed
  show ?case
    apply (rule conjI[OF kids])
    unfolding peel pads list.map sum_list.Cons
    using pay(4-6) conjunct2[OF ih] by (elim conjE; intro conjI; linarith)
qed

end


context band_csr
begin

abbreviation "batch_pads X e \<equiv> path_pads (batch_cuts X e) X"
abbreviation "wide_credit X e \<equiv> sum_list (map (pad_credit X) (batch_pads X e))"

theorem batch_wide_bill:
  fixes nd :: band_node and C :: real and e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  defines "nd \<equiv> batch_wide X e" and "C \<equiv> wide_credit X e"
  shows "real (merge_bill G.vol nd) \<le>
    real (Suc (inner_limit nd))*(2*(real B.bG*C/(6*real L))+C/(12*real L)) +
    real (Suc (outer_limit nd))*(2*batch_v X+real B.bG*C/(6*real L))"
proof -
  let ?cs = "batch_cuts X e" and ?R = "batch_rest X e"
  let ?plan = "path_plan ?cs X d"
  note plan = batch_wide_plan(1)[OF X inv M e]
  note path = batch_output(1)[OF X inv M e]
  note pay = path_payments[OF X M subset_refl path]
  have peel: "real (B.peel_mass (batch_w e) X ?plan) \<le> real B.bG*C/(6*real L)"
    using conjunct1[OF conjunct2[OF pay]] unfolding C_def
    by (simp only: real_sum_list divide_inverse sum_list_mult_const sum_list_const_mult)
  have sum: "(\<Sum>x\<leftarrow>deep_children X ?plan. batch_v (fst x)) =
        batch_v ?R + sum_list (map (\<lambda>K. batch_v K) (batch_pads X e))"
    using wide_pad_sum[where f="\<lambda>K. batch_v K" and select=read_cut and cs="?cs" and A=X and d=d]
    unfolding cut_path_result(2)[OF path] case_prod_unfold .
  have pad: "(\<Sum>x\<leftarrow>deep_children X ?plan. batch_v (fst x))-batch_v X \<le> C/(12*real L)"
    unfolding sum C_def using conjunct1[OF conjunct2[OF conjunct2[OF pay]]]
    by (simp only: divide_inverse sum_list_mult_const add.commute)
  have limits: "inner_limit nd = 128*batch_k e" "outer_limit nd = 512*batch_count e"
    by (simp_all add: nd_def batch_wide_def deep_band_node_def)
  show ?thesis
    apply (subst limits(1), subst limits(2))
    unfolding nd_def batch_wide_def by (rule B.deep_merge_bill_real_bound[OF X plan peel pad])
qed

end

end
