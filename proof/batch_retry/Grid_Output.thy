section \<open>Wide cuts around the surviving part of each target\<close>
theory Grid_Output
  imports Grid_Trace
begin

context grid_csr
begin

theorem grid_target_decision:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and P: "P \<subseteq> A"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
    and hit: "Z \<in> set (grid_targets X (2^e) A)" and go: "G.vol Z < 2 * G.vol (Z \<inter> P)"
  shows "case grid_search X e (Z \<inter> P) P of
     None \<Rightarrow> (\<forall>out. G.vol X < 4 * G.vol (seeded_balls.ball E c P (Z \<inter> P) out D))
   | Some z \<Rightarrow> (\<exists>q. wide_receipt E c P (Z \<inter> P) G.vol (G.vol X) D Gr.G1
           (capped_count L Gr.G1 (Suc e)) L z q)"
proof -
  have large: "G.vol X < 2^(2^e+1) * G.vol Z" using grid_target_compact[OF X inv A hit] by blast
  have fin: "finite P" by (rule G.finite_sub) (use X A P in blast)
  have v: "G.vol = sum ((!) mass)" by (simp add: G.vol_def[abs_def])
  show ?thesis by (rule seed_search_post[OF fin v Int_lower2 _ _ M
      seed_deficit[OF e large go] order_refl]) (use B.params_pos in auto)
qed

abbreviation "grid_count e \<equiv> capped_count L Gr.G1 (Suc e)"
abbreviation "grid_k e \<equiv> 4 * Gr.G1 * grid_count e"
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

definition grid_recorded where
  "grid_recorded X e P z \<longleftrightarrow> (\<exists>T q. wide_receipt E c P T G.vol (G.vol X) D Gr.G1 (grid_count e) L z q)"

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

end

end
