section \<open>Charging visits in chronological order\<close>
theory Batch_Sequence
  imports Batch_Store_W
begin

type_synonym removal = "nat set \<times> nat wide_cut list \<times> nat set option"

context nested_word_ram
begin

abbreviation "run_targets X \<equiv> remove_batch G.vol (grid_search X Gr.en)"

definition advance_target :: "nat set \<Rightarrow> nat set \<Rightarrow> removal \<Rightarrow> removal" where
  "advance_target X Z y = (case y of (U,cs,h) \<Rightarrow>
    if h \<noteq> None \<or> \<not> take_target Z U then y
    else case target_search X Z U of
        None \<Rightarrow> (U,cs,Some (Z \<inter> U))
      | Some z \<Rightarrow> (after_wide_cut U (Some z),cs@[z],None))"

lemma run_snoc:
  "run_targets X (zs@[Z]) A = advance_target X Z (run_targets X zs A)"
proof (induction zs arbitrary: A)
  case Nil
  show ?case by (simp only: append.simps remove_batch.simps Let_def advance_target_def prod.case)
    (auto split: option.splits)
next
  case (Cons Y ys)
  show ?case
  proof (cases "take_target Y A")
    case False
    then show ?thesis by (simp add: Let_def Cons.IH)
  next
    case True
    show ?thesis
    proof (cases "target_search X Y A")
      case None
      then show ?thesis using True by (simp add: Let_def advance_target_def)
    next
      case (Some c0)
      let ?B = "after_wide_cut A (Some c0)"
      obtain U cs h where old: "run_targets X ys ?B = (U,cs,h)" by (cases "run_targets X ys ?B")
      have no: "\<not> 2*G.vol (Y \<inter> A) \<le> G.vol Y" using True by simp
      show ?thesis unfolding append_Cons remove_batch.simps Let_def if_not_P[OF no] Some option.case Cons.IH old
        by (simp add: advance_target_def split: option.splits)
    qed
  qed
qed

text \<open>Charge a light cut to the mass it removes. Charge a heavy
  ending to the entire remaining mass. After a heavy ending the
  machine still tests the stop bit once for each unused target.\<close>

definition spent_mass :: "nat set \<Rightarrow> removal \<Rightarrow> nat" where
  "spent_mass A y = (case y of (U,cs,h) \<Rightarrow> if h = None then G.vol A - G.vol U else G.vol A)"

lemma spent_cap: "spent_mass A y \<le> G.vol A"
  unfolding spent_mass_def by (cases y) simp

lemma spent_idle:
  assumes h: "h \<noteq> None \<or> \<not> take_target Z U"
  shows "advance_target X Z (U,cs,h) = (U,cs,h)"
  unfolding advance_target_def prod.case if_P[OF h] by (rule refl)

lemma spent_change:
  assumes U: "U \<subseteq> A" and A: "A \<subseteq> V"
  shows "spent_mass A (advance_target X Z (U,cs,None)) =
    spent_mass A (U,cs,None) + (if take_target Z U then
      (case target_search X Z U of None \<Rightarrow> G.vol U | Some z \<Rightarrow> G.vol (U - after_wide_cut U (Some z))) else 0)"
proof -
  have ua: "G.vol U \<le> G.vol A" by (rule G.vol_mono[OF U A])
  have sub: "U \<subseteq> V" using U A by blast
  have drop: "G.vol U = G.vol (U-after_wide_cut U (Some z)) + G.vol (after_wide_cut U (Some z))" for z
    using G.vol_mono[OF after_wide_sub sub, of "Some z"] G.vol_diff[OF after_wide_sub sub, of "Some z"] by arith
  show ?thesis
  proof (cases "target_search X Z U")
    case None then show ?thesis using ua by (simp add: spent_mass_def advance_target_def)
  next
    case (Some z)
    show ?thesis using drop[of z] ua
      by (cases "take_target Z U"; simp add: Some spent_mass_def advance_target_def; arith)
  qed
qed

definition visit_delta where
  "visit_delta X A y Z = spent_mass A (advance_target X Z y) - spent_mass A y"

lemma spent_progress:
  assumes U: "U \<subseteq> A" and A: "A \<subseteq> V"
  shows "spent_mass A (advance_target X Z (U,cs,h)) = spent_mass A (U,cs,h) + visit_delta X A (U,cs,h) Z"
  unfolding visit_delta_def by (cases h) (simp_all add: spent_change[OF U A] spent_idle)

lemma visit_paid:
  assumes U: "U \<subseteq> A" and A: "A \<subseteq> V"
  shows "branch_debit X Z U \<le> 2 * visit_delta X A (U,cs,None) Z"
  unfolding visit_delta_def spent_change[OF U A] visit_debit_def by (simp split: option.splits)

abbreviation "pass_increment X A zs i \<equiv> visit_delta X A (run_targets X (take i zs) A) (zs!i)"

lemma run_spent:
  assumes A: "A \<subseteq> V" and i: "i \<le> length zs"
  shows "sum_list (map (pass_increment X A zs) [0..<i]) = spent_mass A (run_targets X (take i zs) A)"
  using i
proof (induction i)
  case 0 then show ?case by (simp add: spent_mass_def)
next
  case (Suc i)
  obtain U cs h where y: "run_targets X (take i zs) A = (U,cs,h)" by (cases "run_targets X (take i zs) A")
  have j: "i < length zs" using Suc.prems by simp
  note step = spent_progress[OF remove_batch_sub[OF y] A, where X=X and Z="zs!i" and cs=cs and h=h]
  show ?case unfolding upt_Suc_append[OF zero_le] map_append sum_list_append Suc.IH[OF less_imp_le[OF j]]
    take_Suc_conv_app_nth[OF j] run_snoc y step by (simp add: y)
qed

end

context nested_word_ram
begin

abbreviation "visit_allowance Z j \<equiv> 4 * G.vol Z + 70 + (2*seed_rate+1)*j"
abbreviation "loop_allowance X A zs i \<equiv> visit_allowance (zs!i) (pass_increment X A zs i) + 1"

lemma sum_visit_terms:
  fixes F J :: "nat \<Rightarrow> nat"
  shows "sum_list (map (\<lambda>i. 4*F i+70+k'*J i+1) xs) =
    4*sum_list (map F xs)+71*length xs+k'*sum_list (map J xs)"
proof (induction xs)
  case Nil show ?case by simp
next
  case (Cons i xs)
  show ?case unfolding list.map sum_list.Cons length_Cons Cons.IH distrib_left mult_Suc_right by arith
qed

lemma sum_loop_limits:
  assumes A: "A \<subseteq> V" and zs: "sum_list (map G.vol zs) \<le> G.vol A" and len: "length zs \<le> G.vol A"
  shows "sum_list (map (loop_allowance X A zs) [0..<length zs]) + 1 \<le>
      (2*seed_rate+76)*G.vol A + 1"
proof -
  let ?is = "[0..<length zs]"
  let ?d = "pass_increment X A zs"
  let ?k = "2*seed_rate+1"
  have expand: "sum_list (map (loop_allowance X A zs) ix) =
    4 * sum_list (map (\<lambda>i. G.vol (zs!i)) ix) + 71*length ix + ?k * sum_list (map ?d ix)" for ix
    by (rule sum_visit_terms[where F="\<lambda>i. G.vol (zs!i)" and J="?d"])
  have eq: "map (\<lambda>i. G.vol (zs!i)) ?is = map G.vol zs"
    by (subst map_map[symmetric, where g="(!) zs" and f=G.vol, unfolded comp_def]) (simp only: map_nth)
  have cap: "sum_list (map ?d ?is) \<le> G.vol A" by (rule order_trans[OF run_spent[OF A order_refl, THEN eq_refl] spent_cap])
  have lim: "4*sum_list (map G.vol zs)+71*length zs+?k*sum_list (map ?d ?is) \<le>
    4*G.vol A+71*G.vol A+?k*G.vol A"
    by (intro add_le_mono mult_le_mono2 zs len cap)
  show ?thesis unfolding expand eq length_upt diff_zero
    by (rule add_le_mono1[OF order_trans[OF lim]]) (simp only: distrib_right; arith)
qed

inductive stored_history :: "nat set \<Rightarrow> nat wide_cut list \<Rightarrow> wstored list \<Rightarrow> nat set \<Rightarrow> bool" where
  start: "stored_history A [] [] A"
| extend: "stored_history A cs ts U \<Longrightarrow> stored_cut U z t \<Longrightarrow>
    stored_history A (cs@[z]) (ts@[t]) (after_wide_cut U (Some z))"

lemma history_pair:
  assumes "stored_history A cs ts U"
  shows "length cs = length ts \<and> U \<subseteq> A"
  using assms
proof (induction rule: stored_history.induct)
  case (start A) then show ?case by simp
next
  case (extend A cs ts U z t)
  have sub: "after_wide_cut U (Some z) \<subseteq> A" by (rule subset_trans[OF after_wide_sub conjunct2[OF extend.IH]])
  show ?case using sub extend.IH by (simp only: length_append; simp)
qed

lemmas history_size = history_pair[THEN conjunct1] history_pair[THEN conjunct2]

lemma history_good:
  assumes "stored_history A cs ts U"
  shows "\<forall>t\<in>set ts. rgood A (cutab (peel_of mid t))"
  using assms
proof (induction rule: stored_history.induct)
  case (start A) then show ?case by simp
next
  case (extend A cs ts U z t)
  note good = stored_good[where mid=mid, OF extend.hyps(2) history_size(2)[OF extend.hyps(1)]]
  show ?case using good extend.IH by simp
qed

end
end
