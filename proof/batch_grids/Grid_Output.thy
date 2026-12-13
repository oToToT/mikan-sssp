section \<open>Wide cuts around the surviving part of each target\<close>
theory Grid_Output
  imports Grid_Frontier
begin

context grid_csr
begin

abbreviation "grid_count e \<equiv> capped_count (2*L) Gr.Go (Suc e)"
abbreviation "grid_k e \<equiv> 4 * Gr.Go * grid_count e"
abbreviation "grid_mid_count e \<equiv> Gr.G0 * grid_count e"
abbreviation "grid_mid_width e \<equiv> D div (4*grid_mid_count e)"

theorem grid_target_decision:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and P: "P \<subseteq> A"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
    and hit: "Z \<in> set (grid_targets X (2^e) A)" and go: "G.vol Z < 2 * G.vol (Z \<inter> P)"
  shows "case grid_search X e (Z \<inter> P) P of
     None \<Rightarrow> (\<forall>out. G.vol X < 4 * G.vol (seeded_balls.ball E c P (Z \<inter> P) out D))
   | Some z \<Rightarrow> (\<exists>q. wide_receipt E c P (Z \<inter> P) G.vol (G.vol X) D Gr.Go (grid_count e) L z q \<and>
      wide_receipt E c P (Z \<inter> P) G.vol (G.vol X) D Gr.Gi (grid_mid_count e) L z q)"
proof -
  have large: "G.vol X < 2^(2^e+1) * G.vol Z" using grid_target_compact[OF X inv A hit] by blast
  have fin: "finite P" by (rule G.finite_sub) (use X A P in blast)
  have v: "G.vol = sum ((!) mass)" by (simp add: G.vol_def[abs_def])
  show ?thesis unfolding Gr.nested_widths(1)
    by (rule nested_search_post[OF fin v Int_lower2 _ _ M _ Gr.nested_widths(2)
        seed_deficit[OF e large go] order_refl]) (use B.params_pos in auto)
qed

abbreviation "grid_accepts X e A \<equiv>
  tolerate (G.vol X) (2^e) (G.vol A) (sum_list (map G.vol (grid_targets X (2^e) A)))"

definition grid_round where
  "grid_round X e A = (if grid_accepts X e A then (A,[],None)
     else remove_batch G.vol (grid_search X e) (grid_targets X (2^e) A) A)"

abbreviation "grid_pass_list X e \<equiv> grid_division_trace X e (grid_search X e)"
abbreviation "grid_pass_rest X e A \<equiv> fst (grid_round X e A)"
abbreviation "grid_pass_cuts X e A \<equiv> fst (snd (grid_round X e A))"
abbreviation "grid_pass_end X e A \<equiv> snd (snd (grid_round X e A))"
definition grid_cuts where "grid_cuts X e = concat (map (grid_pass_cuts X e) (grid_pass_list X e))"
definition grid_rest where "grid_rest X e = grid_pass_rest X e (last (grid_pass_list X e))"
definition grid_end where "grid_end X e = grid_pass_end X e (last (grid_pass_list X e))"

abbreviation "grid_plan_wide X e \<equiv> path_plan (grid_cuts X e) X d"

definition grid_recorded where
  "grid_recorded X e P z \<longleftrightarrow> (\<exists>T q. wide_receipt E c P T G.vol (G.vol X) D Gr.Go (grid_count e) L z q \<and>
    wide_receipt E c P T G.vol (G.vol X) D Gr.Gi (grid_mid_count e) L z q)"

theorem grid_round_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "cut_path (grid_recorded X e) A (grid_pass_cuts X e A) (grid_pass_rest X e A)"
    "\<And>T. grid_pass_end X e A = Some T \<Longrightarrow> heavy_seed X (grid_pass_rest X e A) T"
proof -
  let ?zs = "grid_targets X (2^e) A"
  have pick: "case grid_search X e (Z \<inter> P) P of
      None \<Rightarrow> heavy_seed X P (Z \<inter> P) | Some z \<Rightarrow> grid_recorded X e P z"
    if Z: "Z \<in> set ?zs" and P: "P \<subseteq> A" and go: "G.vol Z < 2 * G.vol (Z \<inter> P)" for Z P
  proof -
    note decision = grid_target_decision[OF X inv A P M e Z go]
    have compact: "\<exists>u. directed_balls.compact_at (walk_radius E c X) D u (Z \<inter> P)"
      using grid_target_compact[OF X inv A Z] unfolding directed_balls.compact_at_def[OF walk_radius_directed]
      by blast
    show ?thesis
    proof (cases "grid_search X e (Z \<inter> P) P")
      case None
      show ?thesis using decision compact unfolding None option.case heavy_seed_def by blast
    next
      case (Some z)
      show ?thesis using decision unfolding Some option.case grid_recorded_def by blast
    qed
  qed
  obtain R cs h where eq: "grid_round X e A = (R,cs,h)" by (cases "grid_round X e A") auto
  have "cut_path (grid_recorded X e) A cs R \<and> (\<forall>T. h = Some T \<longrightarrow> heavy_seed X R T)"
  proof (cases "grid_accepts X e A")
    case True then show ?thesis using eq by (auto simp: grid_round_def)
  next
    case False
    have run: "remove_batch G.vol (grid_search X e) ?zs A = (R,cs,h)"
      using eq False by (simp add: grid_round_def)
    show ?thesis by (rule remove_batch_path[OF run]) (rule pick; assumption)
  qed
  then show "cut_path (grid_recorded X e) A (grid_pass_cuts X e A) (grid_pass_rest X e A)"
    "\<And>T. grid_pass_end X e A = Some T \<Longrightarrow> heavy_seed X (grid_pass_rest X e A) T" by (auto simp: eq)
qed

theorem grid_output:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "cut_path (grid_recorded X e) X (grid_cuts X e) (grid_rest X e)"
    "case grid_end X e of None \<Rightarrow> grid_accepts X e (grid_rest X e)
        | Some T \<Rightarrow> heavy_seed X (grid_rest X e) T"
proof -
  let ?next = "grid_next_division X (2^e) (grid_search X e)"
  let ?ok = "grid_recorded X e"
  let ?done = "\<lambda>P. case grid_pass_end X e P of None \<Rightarrow> grid_accepts X e (grid_pass_rest X e P)
        | Some T \<Rightarrow> heavy_seed X (grid_pass_rest X e P) T"
  have one: "cut_path ?ok P (grid_pass_cuts X e P) (grid_pass_rest X e P)" if "P \<subseteq> X" for P
    by (rule grid_round_post(1)[OF X inv that M e])
  have eq: "?next P =
    (if grid_accepts X e P \<or> grid_pass_end X e P \<noteq> None then None else Some (grid_pass_rest X e P))" for P
    by (auto simp: grid_next_division_def grid_round_def Let_def split: prod.splits)
  have step: "cut_path ?ok P (grid_pass_cuts X e P) Q"
    if "P \<subseteq> X" "?next P = Some Q" for P Q
    using that(2) one[OF that(1)] unfolding eq by (auto split: if_splits)
  have last: "cut_path ?ok P (grid_pass_cuts X e P) (grid_pass_rest X e P) \<and> ?done P"
    if P: "P \<subseteq> X" and stop: "?next P = None" for P
  proof (intro conjI one P)
    show "?done P"
    proof (cases "grid_pass_end X e P")
      case None
      then have acc: "grid_accepts X e P" using stop unfolding eq by (auto split: if_splits)
      have "grid_pass_rest X e P = P" by (simp add: grid_round_def acc)
      then show ?thesis using None acc by simp
    next
      case (Some T)
      then show ?thesis using grid_round_post(2)[OF X inv P M e Some] by simp
    qed
  qed
  have final: "?next (last (grid_pass_list X e)) = None" by (rule grid_divisions(1)[OF X inv])
  have all: "cut_path ?ok X (concat (map (grid_pass_cuts X e) (grid_pass_list X e)))
      (grid_pass_rest X e (last (grid_pass_list X e))) \<and> ?done (last (grid_pass_list X e))"
    by (rule trace_path[where step="?next" and cuts="grid_pass_cuts X e" and rest="grid_pass_rest X e" and finish="?done",
      OF subset_refl final]) (rule step, assumption, assumption, rule last, assumption, assumption)
  show "cut_path ?ok X (grid_cuts X e) (grid_rest X e)"
    "case grid_end X e of None \<Rightarrow> grid_accepts X e (grid_rest X e)
        | Some T \<Rightarrow> heavy_seed X (grid_rest X e) T"
    using all unfolding grid_cuts_def grid_rest_def grid_end_def by blast+
qed

lemma grid_wide_plan:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "deep_plan_ok E c (Suc (D div grid_k e)) X (path_plan (grid_cuts X e) X d)"
    "grid_rest X e \<subseteq> X" "(grid_rest X e,d) \<in> set (deep_children X (path_plan (grid_cuts X e) X d))"
proof -
  note path = grid_output(1)[OF X inv M e]
  show "deep_plan_ok E c (Suc (D div grid_k e)) X (path_plan (grid_cuts X e) X d)"
    by (rule cut_path_plan[OF path]) (auto simp: grid_recorded_def wide_receipt_def Let_def)
  show "grid_rest X e \<subseteq> X" "(grid_rest X e,d) \<in> set (deep_children X (path_plan (grid_cuts X e) X d))"
    by (rule cut_path_result[OF path])+
qed

definition grid_wide where
  "grid_wide X e = deep_band_node X (path_plan (grid_cuts X e) X d)
     (Suc (D div grid_k e)) (D div (4*grid_count e)) (128*grid_k e) (512*grid_count e)"

theorem grid_wide_lawful:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "band_lawful E c d (grid_wide X e)"
proof -
  have n: "0 < grid_count e" by (simp add: capped_count_def)
  have k: "0 < grid_k e" using n B.params_pos by simp
  have n4: "0 < 4*grid_count e" using n by simp
  have lim: "2*d \<le> Suc (512*grid_count e) * Suc (D div (4*grid_count e))"
    using round_cap[OF n4 B.D_lower] by simp
  show ?thesis unfolding grid_wide_def
    by (rule deep_band_lawful[OF grid_wide_plan(1)[OF X inv M e] _ round_cap[OF k B.D_lower] lim]) simp
qed

abbreviation "grid_middle X e \<equiv> middle_layer (grid_wide X e) (grid_plan_wide X e)
    (grid_mid_width e) (512*grid_mid_count e)"

theorem grid_middle_lawful:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "layers_ok E c d (node_kids (grid_wide X e))
    (band_union (node_outer (grid_wide X e))) [grid_middle X e]"
proof -
  have n: "0 < 4*grid_mid_count e" by (simp add: capped_count_def)
  have lim: "2*d \<le> Suc (512*grid_mid_count e) * Suc (grid_mid_width e)"
    using round_cap[OF n B.D_lower] by simp
  show ?thesis unfolding middle_layer_def grid_wide_def deep_band_node_def band_node.sel
    by (rule deep_layer_lawful[OF grid_wide_plan(1)[OF X inv M e] layer_pieces_sub lim]) simp
qed

end

subsection \<open>Charging the sequence of wide cuts\<close>

context grid_csr
begin

abbreviation "peel_scale mid \<equiv> if mid then Gr.Gi else Gr.Go"
abbreviation "peel_blocks e mid \<equiv> if mid then grid_mid_count e else grid_count e"
abbreviation "grid_w e mid \<equiv> D div (4*peel_blocks e mid)"

lemma grid_cut_payment:
  fixes K R :: "nat set"
  assumes X: "X \<subseteq> V" and P: "P \<subseteq> X" and M: "0 < G.vol X" and hit: "grid_recorded X e P z"
  defines "K \<equiv> batch_pad P z" and "R \<equiv> after_wide_cut P (Some z)"
  shows "K \<subseteq> P" "8*G.vol K \<le> 7*G.vol X" "\<not> K \<subseteq> R"
    "batch_v (batch_band P (grid_w e mid) z) \<le> real (peel_scale mid) * pad_credit X K/(6*real L)"
    "batch_v K + batch_v R - batch_v P \<le> pad_credit X K/(12*real L)"
    "batch_phi K + batch_v R * batch_density X \<le> batch_v P * batch_density X"
proof -
  let ?a = "G.vol (P-R)" and ?p = "G.vol K" and ?M = "G.vol X"
  have PV: "P \<subseteq> V" using P X by blast
  let ?g = "peel_scale mid" and ?n = "peel_blocks e mid"
  have taken: "\<exists>T q. wide_receipt E c P T G.vol (G.vol X) D ?g ?n L z q"
    using hit by (cases mid) (auto simp: grid_recorded_def)
  have W: "D * ?g div (4*?g*?n) = grid_w e mid"
  proof -
    have "4*?g*?n = (4*?n)*?g" by (simp only: mult_ac)
    then show ?thesis by (cases mid) simp_all
  qed
  have data: "P-R \<subseteq> K" "K \<subseteq> P" "0 < ?a" "4*?a \<le> ?M"
    "?p-?a \<le> ?a * deficit ?M ?a div (24*L)"
    "G.vol (batch_band P (grid_w e mid) z) \<le> ?a * (deficit ?M ?a * ?g) div (12*L)"
    using taken unfolding wide_receipt_def Let_def K_def R_def W by blast+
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
  show "batch_v (batch_band P (grid_w e mid) z) \<le> real (peel_scale mid) * pad_credit X K/(6*real L)"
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

theorem grid_path_payments:
  assumes X: "X \<subseteq> V" and M: "0 < G.vol X" and A: "A \<subseteq> X"
    and path: "cut_path (grid_recorded X e) A cs R"
  shows "(\<forall>K\<in>set (path_pads cs A). K \<subseteq> A \<and> 8*G.vol K \<le> 7*G.vol X \<and> \<not> K \<subseteq> R) \<and>
    (\<Sum>K\<leftarrow>exact_peels (grid_w e mid) (deep_exact A (path_plan cs A d)). batch_v K)
         \<le> (\<Sum>K\<leftarrow>path_pads cs A. real (peel_scale mid) * pad_credit X K/(6*real L)) \<and>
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
  have step: "grid_recorded X e A z" and tail: "cut_path (grid_recorded X e) ?P cs R"
    using Cons.prems by auto
  have sub: "?P \<subseteq> A" by (rule after_wide_sub)
  have rest: "R \<subseteq> ?P" by (rule cut_path_result(1)[OF tail])
  note pay = grid_cut_payment[OF X Cons.prems(1) M step]
  note ih = Cons.IH[OF subset_trans[OF sub Cons.prems(1)] tail]
  have pads: "path_pads (z#cs) A = ?K # path_pads cs ?P"
    by (cases z) (auto split: prod.splits)
  have peel: "(\<Sum>K\<leftarrow>exact_peels (grid_w e mid) (deep_exact A (path_plan (z#cs) A d)). batch_v K) =
    batch_v (batch_band A (grid_w e mid) z) +
    (\<Sum>K\<leftarrow>exact_peels (grid_w e mid) (deep_exact ?P (path_plan cs ?P d)). batch_v K)"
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
    using pay(4)[where mid=mid] pay(5,6) conjunct2[OF ih] by (elim conjE; intro conjI; linarith)
qed

abbreviation "grid_pads X e \<equiv> path_pads (grid_cuts X e) X"
abbreviation "grid_wide_credit X e \<equiv> sum_list (map (pad_credit X) (grid_pads X e))"

theorem grid_wide_bill:
  fixes nd :: band_node and C :: real and e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  defines "nd \<equiv> grid_wide X e" and "C \<equiv> grid_wide_credit X e"
  shows "real (frontier_bill G.vol nd [grid_middle X e]) \<le>
     real (Suc (128*grid_k e))*(2*(real Gr.Gi*C/(6*real L))+C/(12*real L)) +
     real (Suc (512*grid_mid_count e))*(2*(real Gr.Go*C/(6*real L))+real Gr.Gi*C/(6*real L)) +
     real (Suc (512*grid_count e))*(2*batch_v X+real Gr.Go*C/(6*real L))"
proof -
  let ?cs = "grid_cuts X e" and ?R = "grid_rest X e"
  let ?plan = "grid_plan_wide X e"
  note plan = grid_wide_plan(1)[OF X inv M e]
  note path = grid_output(1)[OF X inv M e]
  note pay = grid_path_payments[OF X M subset_refl path]
  have peel: "real (B.peel_mass (grid_w e mid) X ?plan) \<le> real (peel_scale mid)*C/(6*real L)" for mid
    using conjunct1[OF conjunct2[OF pay[where mid=mid]]] unfolding C_def
    by (simp only: real_sum_list divide_inverse sum_list_mult_const sum_list_const_mult)
  have sum: "(\<Sum>x\<leftarrow>deep_children X ?plan. batch_v (fst x)) =
        batch_v ?R + sum_list (map (\<lambda>K. batch_v K) (grid_pads X e))"
    using wide_pad_sum[where f="\<lambda>K. batch_v K" and select=read_cut and cs="?cs" and A=X and d=d]
    unfolding cut_path_result(2)[OF path] case_prod_unfold .
  have pad: "(\<Sum>x\<leftarrow>deep_children X ?plan. batch_v (fst x))-batch_v X \<le> C/(12*real L)"
    unfolding sum C_def using conjunct1[OF conjunct2[OF conjunct2[OF pay]]]
    by (simp only: divide_inverse sum_list_mult_const add.commute)
  show ?thesis unfolding nd_def grid_wide_def
    by (rule B.nested_bill[OF X plan peel[of True, unfolded if_True]
          peel[of False, unfolded if_False] pad])
qed

end

end
