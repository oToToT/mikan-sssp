section \<open>The persistent path of cuts\<close>
theory Batch_Output
  imports Batch_Decision "Mikan_Deep.Deep_Wide_Accounting"
begin

fun cut_path where
  "cut_path ok A [] R = (A = R)"
| "cut_path ok A (z#zs) R = (ok A z \<and> cut_path ok (after_wide_cut A (Some z)) zs R)"

lemma cut_path_append:
  "cut_path ok A xs B \<Longrightarrow> cut_path ok B ys R \<Longrightarrow> cut_path ok A (xs@ys) R"
  by (induction xs arbitrary: A) auto

abbreviation "read_cut \<equiv> \<lambda>z P. Some z"
abbreviation "path_plan cs A d \<equiv> carve_deep read_cut cs A d"
abbreviation "path_pads cs A \<equiv> wide_pads read_cut cs A"

lemma cut_path_result:
  assumes path: "cut_path ok A cs R"
  shows "R \<subseteq> A" "wide_remainder (\<lambda>z P. after_wide_cut P (Some z)) cs A = R"
    "(R,d) \<in> set (deep_children A (path_plan cs A d))"
proof -
  have rest: "wide_remainder (\<lambda>z P. after_wide_cut P (Some z)) cs A = R"
    using path by (induction cs arbitrary: A) auto
  show "R \<subseteq> A" unfolding rest[symmetric]
    by (rule carved_remainder_sub[where select=read_cut])
  show "wide_remainder (\<lambda>z P. after_wide_cut P (Some z)) cs A = R" by (rule rest)
  show "(R,d) \<in> set (deep_children A (path_plan cs A d))"
    using wide_remainder_leaf[where select=read_cut and P=A and cs=cs and d=d] unfolding rest .
qed

lemma cut_path_plan:
  assumes path: "cut_path ok A cs R"
    and step: "\<And>P z. ok P z \<Longrightarrow> cut_law E c P w z"
  shows "deep_plan_ok E c (Suc w) A (path_plan cs A d)"
  using path
proof (induction cs arbitrary: A)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  obtain h r out p where z: "z = (h,r,out,p)" by (cases z) auto
  have ok: "ok A z" and tail: "cut_path ok (after_wide_cut A (Some z)) zs R" using Cons.prems by auto
  show ?case using step[OF ok] Cons.IH[OF tail] by (cases out) (simp_all add: z)
qed

lemma remove_batch_path:
  fixes search :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v wide_cut option"
  assumes run: "remove_batch vol search zs A = (R,cs,h)"
    and pick: "\<And>Z P. Z \<in> set zs \<Longrightarrow> P \<subseteq> A \<Longrightarrow> vol Z < 2 * vol (Z \<inter> P) \<Longrightarrow>
      (case search (Z \<inter> P) P of None \<Rightarrow> heavy P (Z \<inter> P) | Some z \<Rightarrow> ok P z)"
  shows "cut_path ok A cs R \<and> (\<forall>T. h = Some T \<longrightarrow> heavy R T)"
  using run pick
proof (induction zs arbitrary: A cs)
  case Nil then show ?case by simp
next
  case (Cons Z zs)
  show ?case
  proof (cases "2 * vol (Z \<inter> A) \<le> vol Z")
    case True
    have tail: "remove_batch vol search zs A = (R,cs,h)"
      using Cons.prems(1) True by (simp add: Let_def)
    show ?thesis by (rule Cons.IH[OF tail]) (use Cons.prems(2) in auto)
  next
    case False
    have picked: "case search (Z \<inter> A) A of None \<Rightarrow> heavy A (Z \<inter> A) | Some z \<Rightarrow> ok A z"
      by (rule Cons.prems(2)[OF _ subset_refl]) (use False in auto)
    show ?thesis
    proof (cases "search (Z \<inter> A) A")
      case None then show ?thesis using picked Cons.prems(1) False by (auto simp: Let_def)
    next
      case (Some z)
      let ?B = "after_wide_cut A (Some z)"
      obtain ds where cs: "cs = z#ds" and tail: "remove_batch vol search zs ?B = (R,ds,h)"
        using Some Cons.prems(1) False by (auto simp: Let_def split: prod.splits)
      have "cut_path ok ?B ds R \<and> (\<forall>T. h = Some T \<longrightarrow> heavy R T)"
      proof (rule Cons.IH[OF tail])
        fix Y P assume Y: "Y \<in> set zs" "P \<subseteq> ?B" "vol Y < 2 * vol (Y \<inter> P)"
        show "case search (Y \<inter> P) P of None \<Rightarrow> heavy P (Y \<inter> P) | Some z \<Rightarrow> ok P z"
          by (rule Cons.prems(2)[OF _ subset_trans[OF Y(2) after_wide_sub] Y(3)]) (use Y in simp)
      qed
      then show ?thesis using cs picked Some by simp
    qed
  qed
qed


lemma trace_path:
  assumes A: "A \<subseteq> X" and endstep: "step (last (batch_trace step k A)) = None"
    and next_step: "\<And>P Q. P \<subseteq> X \<Longrightarrow> step P = Some Q \<Longrightarrow> cut_path ok P (cuts P) Q"
    and final_step: "\<And>P. P \<subseteq> X \<Longrightarrow> step P = None \<Longrightarrow>
      cut_path ok P (cuts P) (rest P) \<and> finish P"
  shows "cut_path ok A (concat (map cuts (batch_trace step k A))) (rest (last (batch_trace step k A)))
    \<and> finish (last (batch_trace step k A))"
  using A endstep
proof (induction k arbitrary: A)
  case 0
  have "step A = None" using "0.prems" by simp
  then show ?case using final_step[OF "0.prems"(1)] by simp
next
  case (Suc k)
  show ?case
  proof (cases "step A")
    case None then show ?thesis using final_step[OF Suc.prems(1) None] by simp
  next
    case (Some Q)
    have path: "cut_path ok A (cuts A) Q" by (rule next_step[OF Suc.prems(1) Some])
    have Q: "Q \<subseteq> X" by (rule subset_trans[OF cut_path_result(1)[OF path] Suc.prems(1)])
    have ne: "batch_trace step k Q \<noteq> []" by (cases k) auto
    have endQ: "step (last (batch_trace step k Q)) = None" using Suc.prems(2) Some ne by simp
    show ?thesis using Suc.IH[OF Q endQ] by (simp add: Some ne; blast intro: cut_path_append[OF path])
  qed
qed

context band_csr
begin

abbreviation "batch_count e \<equiv> capped_count L B.bG (Suc e)"
abbreviation "batch_k e \<equiv> 4 * B.bG * batch_count e"
abbreviation "accepts X e A \<equiv>
  tolerate (G.vol X) (2^e) (G.vol A) (sum_list (map G.vol (targets X (2^e) A)))"

definition batch_round where
  "batch_round X e A = (if accepts X e A then (A,[],None)
     else remove_batch G.vol (batch_search X e) (targets X (2^e) A) A)"

abbreviation "pass_list X e \<equiv> division_trace X e (batch_search X e)"
abbreviation "pass_rest X e A \<equiv> fst (batch_round X e A)"
abbreviation "pass_cuts X e A \<equiv> fst (snd (batch_round X e A))"
abbreviation "pass_end X e A \<equiv> snd (snd (batch_round X e A))"
definition batch_cuts where "batch_cuts X e = concat (map (pass_cuts X e) (pass_list X e))"
definition batch_rest where "batch_rest X e = pass_rest X e (last (pass_list X e))"
definition batch_end where "batch_end X e = pass_end X e (last (pass_list X e))"

definition recorded where
  "recorded X e P z \<longleftrightarrow> (\<exists>T q. wide_receipt E c P T G.vol (G.vol X) D B.bG (batch_count e) L z q)"

definition heavy_seed where
  "heavy_seed X P T \<longleftrightarrow> T \<subseteq> P \<and> (\<exists>u. directed_balls.compact_at (walk_radius E c X) D u T)
    \<and> (\<forall>out. G.vol X < 4 * G.vol (seeded_balls.ball E c P T out D))"

theorem batch_round_post:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "cut_path (recorded X e) A (pass_cuts X e A) (pass_rest X e A)"
    "\<And>T. pass_end X e A = Some T \<Longrightarrow> heavy_seed X (pass_rest X e A) T"
proof -
  let ?zs = "targets X (2^e) A"
  have pick: "case batch_search X e (Z \<inter> P) P of
      None \<Rightarrow> heavy_seed X P (Z \<inter> P) | Some z \<Rightarrow> recorded X e P z"
    if Z: "Z \<in> set ?zs" and P: "P \<subseteq> A" and go: "G.vol Z < 2 * G.vol (Z \<inter> P)" for Z P
  proof -
    note decision = target_decision[OF X inv A P M e Z go]
    have compact: "\<exists>u. directed_balls.compact_at (walk_radius E c X) D u (Z \<inter> P)"
      using target_compact[OF X inv A Z] unfolding directed_balls.compact_at_def[OF walk_radius_directed]
      by blast
    show ?thesis
    proof (cases "batch_search X e (Z \<inter> P) P")
      case None
      show ?thesis using decision compact unfolding None option.case heavy_seed_def by blast
    next
      case (Some z)
      show ?thesis using decision unfolding Some option.case recorded_def by blast
    qed
  qed
  obtain R cs h where eq: "batch_round X e A = (R,cs,h)" by (cases "batch_round X e A") auto
  have "cut_path (recorded X e) A cs R \<and> (\<forall>T. h = Some T \<longrightarrow> heavy_seed X R T)"
  proof (cases "accepts X e A")
    case True then show ?thesis using eq by (auto simp: batch_round_def)
  next
    case False
    have run: "remove_batch G.vol (batch_search X e) ?zs A = (R,cs,h)"
      using eq False by (simp add: batch_round_def)
    show ?thesis by (rule remove_batch_path[OF run]) (rule pick; assumption)
  qed
  then show "cut_path (recorded X e) A (pass_cuts X e A) (pass_rest X e A)"
    "\<And>T. pass_end X e A = Some T \<Longrightarrow> heavy_seed X (pass_rest X e A) T" by (auto simp: eq)
qed

end


context band_csr
begin

theorem batch_output:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "cut_path (recorded X e) X (batch_cuts X e) (batch_rest X e)"
    "case batch_end X e of None \<Rightarrow> accepts X e (batch_rest X e)
        | Some T \<Rightarrow> heavy_seed X (batch_rest X e) T"
proof -
  let ?next = "next_division X (2^e) (batch_search X e)"
  let ?ok = "recorded X e"
  let ?done = "\<lambda>P. case pass_end X e P of None \<Rightarrow> accepts X e (pass_rest X e P)
        | Some T \<Rightarrow> heavy_seed X (pass_rest X e P) T"
  have one: "cut_path ?ok P (pass_cuts X e P) (pass_rest X e P)" if "P \<subseteq> X" for P
    by (rule batch_round_post(1)[OF X inv that M e])
  have eq: "?next P =
    (if accepts X e P \<or> pass_end X e P \<noteq> None then None else Some (pass_rest X e P))" for P
    by (auto simp: next_division_def batch_round_def Let_def split: prod.splits)
  have step: "cut_path ?ok P (pass_cuts X e P) Q"
    if "P \<subseteq> X" "?next P = Some Q" for P Q
    using that(2) one[OF that(1)] unfolding eq by (auto split: if_splits)
  have last: "cut_path ?ok P (pass_cuts X e P) (pass_rest X e P) \<and> ?done P"
    if P: "P \<subseteq> X" and stop: "?next P = None" for P
  proof (intro conjI one P)
    show "?done P"
    proof (cases "pass_end X e P")
      case None
      then have acc: "accepts X e P" using stop unfolding eq by (auto split: if_splits)
      have "pass_rest X e P = P" by (simp add: batch_round_def acc)
      then show ?thesis using None acc by simp
    next
      case (Some T)
      then show ?thesis using batch_round_post(2)[OF X inv P M e Some] by simp
    qed
  qed
  have final: "?next (last (pass_list X e)) = None" by (rule batch_divisions(1)[OF X inv])
  have all: "cut_path ?ok X (concat (map (pass_cuts X e) (pass_list X e)))
      (pass_rest X e (last (pass_list X e))) \<and> ?done (last (pass_list X e))"
    by (rule trace_path[where step="?next" and cuts="pass_cuts X e" and rest="pass_rest X e" and finish="?done",
      OF subset_refl final]) (rule step, assumption, assumption, rule last, assumption, assumption)
  show "cut_path ?ok X (batch_cuts X e) (batch_rest X e)"
    "case batch_end X e of None \<Rightarrow> accepts X e (batch_rest X e)
        | Some T \<Rightarrow> heavy_seed X (batch_rest X e) T"
    using all unfolding batch_cuts_def batch_rest_def batch_end_def by blast+
qed

lemma batch_wide_plan:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "deep_plan_ok E c (Suc (D div batch_k e)) X (path_plan (batch_cuts X e) X d)"
    "batch_rest X e \<subseteq> X" "(batch_rest X e,d) \<in> set (deep_children X (path_plan (batch_cuts X e) X d))"
proof -
  note path = batch_output(1)[OF X inv M e]
  show "deep_plan_ok E c (Suc (D div batch_k e)) X (path_plan (batch_cuts X e) X d)"
    by (rule cut_path_plan[OF path]) (auto simp: recorded_def wide_receipt_def Let_def)
  show "batch_rest X e \<subseteq> X" "(batch_rest X e,d) \<in> set (deep_children X (path_plan (batch_cuts X e) X d))"
    by (rule cut_path_result[OF path])+
qed

end


context band_csr
begin

definition batch_wide where
  "batch_wide X e = deep_band_node X (path_plan (batch_cuts X e) X d)
     (Suc (D div batch_k e)) (D div (4*batch_count e)) (128*batch_k e) (512*batch_count e)"

theorem batch_wide_lawful:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and M: "0 < G.vol X" and e: "2 \<le> (2::nat)^e"
  shows "band_lawful E c d (batch_wide X e)"
proof -
  have n: "0 < batch_count e" by (simp add: capped_count_def)
  have k: "0 < batch_k e" using n B.params_pos by simp
  have n4: "0 < 4*batch_count e" using n by simp
  have lim: "2*d \<le> Suc (512*batch_count e) * Suc (D div (4*batch_count e))"
    using round_cap[OF n4 B.D_lower] by simp
  show ?thesis unfolding batch_wide_def
    by (rule deep_band_lawful[OF batch_wide_plan(1)[OF X inv M e] _ round_cap[OF k B.D_lower] lim]) simp
qed

end

end
