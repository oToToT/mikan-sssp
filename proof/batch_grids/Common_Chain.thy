section \<open>A common remainder for both search directions\<close>
theory Common_Chain
  imports Thin_Grid
begin

text \<open>The chain records cuts in order of discovery. An inward cut
  contributes a child on the right of the recursively solved part.
  A heavy ending retains every earlier cut, in either direction.\<close>

datatype local_chain =
    Local_Stop "nat set" "nat option"
  | Local_Cut nat bool "nat set" "nat set" "nat set" local_chain

fun chain_tail where
  "chain_tail (Local_Stop R q) = R"
| "chain_tail (Local_Cut s out A B Z tr) = chain_tail tr"

fun chain_tag where
  "chain_tag (Local_Stop R q) = q"
| "chain_tag (Local_Cut s out A B Z tr) = chain_tag tr"

fun chain_rows where
  "chain_rows (Local_Stop R q) = []"
| "chain_rows (Local_Cut s out A B Z tr) = (out,A,B,Z)#chain_rows tr"

context band_csr
begin

definition cap_light_cut where
  "cap_light_cut P out Q s =
    map_option (\<lambda>i. (settled_balls.height E c Q s out D,
       settled_balls.level out (cap_rad i), out, cap_rad (Suc i) - cap_rad i))
       (cap_index (G.vol P) (points out Q s))"

lemma cap_light_cut_post:
  assumes Q: "Q \<subseteq> V" and s: "s \<in> Q"
    and split: "cap_trial (G.vol P) (points out Q s) = Some (A,B,Z)"
  shows "\<exists>h r p. cap_light_cut P out Q s = Some (h,r,out,p) \<and>
    rises E c Q h \<and> cap_skin \<le> Suc p \<and>
    low_pad Q h r out p = (if out then B else Q-A) \<and>
    high_pad Q h r out p = (if out then Q-A else B) \<and>
    (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band cap_peel h r Q"
proof -
  interpret S: settled_balls E c Q s out D mass "points out Q s" by (rule divider.traces[OF Q s])
  let ?ps = "points out Q s" and ?T = "G.vol P"
  let ?f = "\<lambda>i. prefix_weight mass ?ps (cap_rad i)"
  obtain i where pick: "cap_index ?T ?ps = Some i"
    using split unfolding cap_trial_def by (cases "cap_index ?T ?ps") auto
  then obtain k where ch: "local_pick L ?T Gr.G0 ?f Gr.N0 = Some (Light_Cut k i)"
    unfolding cap_index_def by (auto split: option.splits band_choice.splits)
  have k: "k < Gr.N0" "i < 4*Gr.G0*k+3*Gr.G0" using local_pick_light[OF ch] by simp_all
  have end_le: "4*Gr.G0*Suc k \<le> cap_shells" by (rule mult_le_mono2) (use k in simp)
  have ib: "i \<le> cap_shells" "Suc i \<le> cap_shells" "i+Gr.G0 \<le> cap_shells" using k end_le by simp_all
  have r: "cap_rad i \<le> cap_rad (Suc i)" "cap_rad (Suc i) \<le> 2*D"
    by (rule grid_mono, simp, use cap_rad_le[OF ib(2)] in linarith)
  have band: "cap_rad i + cap_peel \<le> 2*D" using grid_step[of D cap_shells i Gr.G0] cap_rad_le[OF ib(3)] by linarith
  have b: "A = Q \<inter> S.ball (cap_rad i)" "B = Q \<inter> S.ball (cap_rad (Suc i))"
    using split S.prefix_facts(1)[OF order_trans[OF r]] S.prefix_facts(1)[OF r(2)] S.ball_sub
    unfolding cap_trial_def pick by auto
  have peel: "Z = band cap_peel S.height (S.level (cap_rad i)) Q"
    using split S.prefix_band_level[OF band] unfolding cap_trial_def pick by simp
  have pad: "cap_skin \<le> Suc (cap_rad (Suc i)-cap_rad i)" using grid_step[of D cap_shells i 1] by simp
  let ?h = "S.height" and ?r = "S.level (cap_rad i)" and ?p = "cap_rad (Suc i)-cap_rad i"
  have cut: "cap_light_cut P out Q s = Some (?h,?r,out,?p)"
    unfolding cap_light_cut_def pick by simp
  have lo: "low_pad Q ?h ?r out ?p = (if out then B else Q-A)"
    and hi: "high_pad Q ?h ?r out ?p = (if out then Q-A else B)"
    using S.single.wide_ball_children[OF subset_refl r] by (simp_all only: b)
  have core: "if out then A = {v\<in>Q. ?h v \<le> ?r} else A = {v\<in>Q. ?r < ?h v}"
    using S.core_level(1)[OF order_trans[OF r]] b(1) by (cases out) auto
  show ?thesis
    by (intro exI[of _ ?h] exI[of _ ?r] exI[of _ ?p] conjI cut S.height_rises pad lo hi core peel)
qed

lemma cap_cut_post:
  assumes P: "P \<subseteq> V" and sub: "U \<subseteq> P" "W \<subseteq> P"
    and s: "s \<in> U \<inter> W" and run: "cap_budget_trial P U W s = Band_Cut out A K Z"
  defines "Q \<equiv> if out then U else W"
  shows "\<exists>h r p. cap_light_cut P out Q s = Some (h,r,out,p) \<and>
    rises E c Q h \<and> cap_skin \<le> Suc p \<and>
    low_pad Q h r out p = (if out then K else Q-A) \<and>
    high_pad Q h r out p = (if out then Q-A else K) \<and>
    (if out then A = {v\<in>Q. h v \<le> r} else A = {v\<in>Q. r < h v}) \<and> Z = band cap_peel h r Q"
proof -
  have Q: "Q \<subseteq> P" "s \<in> Q" unfolding Q_def using sub s by auto
  have side: "cap_full P out Q s = Side_Light A K Z"
    unfolding Q_def by (rule cap_measured(3)[OF P sub s run])
  have cut: "cap_trial (G.vol P) (points out Q s) = Some (A,K,Z)"
    by (rule cap_full_trial(1)[OF P Q side])
  show ?thesis by (rule cap_light_cut_post[OF subset_trans[OF Q(1) P] Q(2) cut])
qed

lemma cap_width:
  "cap_skin \<le> B.ht"
  "cap_peel = D div (4*Gr.N0)"
  "cap_peel \<le> Inner.peel"
proof -
  have pos: "0 < B.hS" "0 < 4*Gr.H0" by (simp_all add: Inner.length)
  have more: "B.hS \<le> cap_shells" unfolding Inner.length by (rule mult_le_mono2) simp
  show "cap_skin \<le> B.ht" using div_le_mono2[OF pos(1) more, of D] by simp
  show eq: "cap_peel = D div (4*Gr.N0)" by (simp add: mult_ac)
  show "cap_peel \<le> Inner.peel" unfolding eq by (rule div_le_mono2[OF pos(2)]) simp
qed

lemma cap_big:
  assumes "divider.large_balls P s"
  shows "G.vol P \<le> 8 * G.vol (set_ball P {s} out D)"
  using assms by (simp add: seeded_balls.ball_def)

lemma cap_middle:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and large: "divider.large_balls P s"
  defines "K \<equiv> Inner.outer_ball P {s} True \<inter> Inner.outer_ball P {s} False"
  shows "s \<in> K" "directed_balls.compact_at (walk_radius E c P) D s K"
proof -
  have seed: "{s} \<subseteq> Inner.outer_ball P {s} out" for out
    by (rule seeded_balls.seed_in) (use s in simp)
  show "s \<in> K" using seed[of True] seed[of False] unfolding K_def by blast
  have bound: "Inner.outer_ball P {s} out \<subseteq> set_ball P {s} out (2*D)" for out
    by (rule seeded_balls.ball_mono[OF Inner.direction_post(2)[OF P cap_big[OF large]]])
  interpret Balls: directed_balls "walk_radius E c P" by (rule walk_radius_directed)
  have vert: "v \<in> oriented_ball E c P s out (2*D)" if "v\<in>K" for v out
    using that bound[of out] unfolding K_def seeded_balls.ball_def by (cases out) auto
  show "Balls.compact_at D s K" unfolding Balls.compact_at_def
    using oriented_stretch[OF vert, where z="4*D" and out=True]
      oriented_stretch[OF vert, where z="4*D" and out=False] by simp
qed

fun cap_sweep where
  "cap_sweep P [] R = Local_Stop R None"
| "cap_sweep P (s#ss) R =
    (if 4*G.vol R \<le> 3*G.vol P then Local_Stop R None
     else if s\<notin>R then cap_sweep P ss R
     else case cap_budget_trial P R R s of
       Band_Heavy \<Rightarrow> Local_Stop R (Some s)
     | Band_Cut out A B Z \<Rightarrow> Local_Cut s out A B Z (cap_sweep P ss (R-A)))"

fun valid_chain where
  "valid_chain P R (Local_Stop X None) \<longleftrightarrow> X=R \<and> 4*G.vol R \<le> 3*G.vol P"
| "valid_chain P R (Local_Stop X (Some s)) \<longleftrightarrow> X=R \<and> s\<in>R \<and> cap_budget_trial P R R s = Band_Heavy"
| "valid_chain P R (Local_Cut s out A B Z tr) \<longleftrightarrow> s\<in>R \<and>
    cap_budget_trial P R R s = Band_Cut out A B Z \<and> valid_chain P (R-A) tr"

fun chain_plan where
  "chain_plan P R (Local_Stop X None) = Deep_Leaf d"
| "chain_plan P R (Local_Stop X (Some s)) = Inner.thin_plan R {s}"
| "chain_plan P R (Local_Cut s out A B Z tr) =
    (case the (cap_light_cut P out R s) of (h,r,b,p) \<Rightarrow>
      if out then Deep_Cut h r True p (Deep_Leaf d) (chain_plan P (R-A) tr)
      else Deep_Cut h r False p (chain_plan P (R-A) tr) (Deep_Leaf d))"

fun chain_work where
  "chain_work P R (Local_Stop X None) = 0"
| "chain_work P R (Local_Stop X (Some s)) = cap_spent P R R s + 2*G.vol P"
| "chain_work P R (Local_Cut s out A B Z tr) = cap_spent P R R s + chain_work P (R-A) tr"

abbreviation "chain_kids P R tr \<equiv> deep_children R (chain_plan P R tr)"
definition cap_allowance where "cap_allowance P ss R = chain_work P R (cap_sweep P ss R)"
abbreviation "cap_collection P \<equiv> cap_sweep P (sorted_list_of_set P) P"
definition cap_plan where "cap_plan P = chain_plan P P (cap_collection P)"
abbreviation "cap_center P \<equiv> chain_tag (cap_collection P)"

lemma light_data:
  assumes P: "P \<subseteq> V" and R: "R \<subseteq> P" and s: "s\<in>R" and cut: "cap_budget_trial P R R s = Band_Cut out A B Z"
  shows "s\<in>A" "A\<subseteq>B" "B\<subseteq>R" "G.vol A < (G.vol P+7) div 8"
    "G.vol B-G.vol A \<le> fraction (G.vol A) (bits (G.vol P div G.vol A)-1) (24*L)"
proof -
  have sr: "s\<in>R\<inter>R" using s by simp
  note g = cap_ok_cases(2)[OF cap_budget_ok[OF P] R R sr cut]
  show "s\<in>A" "A\<subseteq>B" "B\<subseteq>R" "G.vol A < (G.vol P+7) div 8"
    "G.vol B-G.vol A \<le> fraction (G.vol A) (bits (G.vol P div G.vol A)-1) (24*L)"
    using g by (simp only: if_cancel; blast)+
qed

theorem sweep_valid:
  assumes P: "P \<subseteq> V" and R: "R \<subseteq> P" and ss: "R \<subseteq> set ss"
  shows "valid_chain P R (cap_sweep P ss R)"
  using R ss
proof (induction ss arbitrary: R)
  case Nil then show ?case by (simp add: G.vol_def)
next
  case (Cons s ss)
  show ?case
  proof (cases "4*G.vol R \<le> 3*G.vol P \<or> s\<notin>R")
    case True
    have "s\<notin>R \<Longrightarrow> valid_chain P R (cap_sweep P ss R)"
      by (rule Cons.IH[OF Cons.prems(1)]) (use Cons.prems(2) in auto)
    then show ?thesis using True by auto
  next
    case False
    then have s: "s\<in>R" by simp
    show ?thesis
    proof (cases "cap_budget_trial P R R s")
      case Band_Heavy then show ?thesis using False by simp
    next
      case (Band_Cut out A B Z)
      have sa: "s\<in>A" by (rule light_data(1)[OF P Cons.prems(1) s Band_Cut])
      have "valid_chain P (R-A) (cap_sweep P ss (R-A))" by (rule Cons.IH) (use sa Cons.prems in auto)
      then show ?thesis using False Band_Cut by simp
    qed
  qed
qed

lemma collection_valid: "P\<subseteq>V \<Longrightarrow> valid_chain P P (cap_collection P)"
  by (rule sweep_valid[OF _ subset_refl]) (simp_all add: G.finite_sub)

lemma chain_cut:
  fixes tr
  assumes P: "P\<subseteq>V" and R: "R\<subseteq>P" and s: "s\<in>R"
    and cut: "cap_budget_trial P R R s = Band_Cut out A B Z"
  defines "ch \<equiv> Local_Cut s out A B Z tr"
  shows "deep_plan_ok E c cap_skin (R-A) (chain_plan P (R-A) tr) \<Longrightarrow>
           deep_plan_ok E c cap_skin R (chain_plan P R ch)"
    "chain_kids P R ch = (if out then (B,d)#chain_kids P (R-A) tr else chain_kids P (R-A) tr @ [(B,d)])"
    "pieces cap_peel (deep_exact R (chain_plan P R ch)) =
      (if out then A # Z # pieces cap_peel (deep_exact (R-A) (chain_plan P (R-A) tr))
       else pieces cap_peel (deep_exact (R-A) (chain_plan P (R-A) tr)) @ [Z,A])"
proof -
  have sr: "s\<in>R\<inter>R" using s by simp
  obtain h r p where eq: "cap_light_cut P out R s = Some (h,r,out,p)"
    "rises E c R h" "cap_skin \<le> Suc p"
    "low_pad R h r out p = (if out then B else R-A)"
    "high_pad R h r out p = (if out then R-A else B)"
    "(if out then A = {v\<in>R. h v \<le> r} else A = {v\<in>R. r < h v})" "Z = band cap_peel h r R"
    using cap_cut_post[OF P R R sr cut] by (simp only: if_cancel; blast)
  show "deep_plan_ok E c cap_skin (R-A) (chain_plan P (R-A) tr) \<Longrightarrow>
           deep_plan_ok E c cap_skin R (chain_plan P R ch)"
    "chain_kids P R ch = (if out then (B,d)#chain_kids P (R-A) tr else chain_kids P (R-A) tr @ [(B,d)])"
    by (cases out; use eq(1-5) in \<open>simp add: ch_def\<close>)+
  have lo: "{v\<in>R. h v \<le> r} = (if out then A else R-A)"
    and hi: "{v\<in>R. r < h v} = (if out then R-A else A)" using eq(6) by (cases out; auto)+
  have un: "{v\<in>R. h v \<le> r} \<union> {v\<in>R. r < h v} = R" by auto
  show "pieces cap_peel (deep_exact R (chain_plan P R ch)) =
      (if out then A # Z # pieces cap_peel (deep_exact (R-A) (chain_plan P (R-A) tr))
       else pieces cap_peel (deep_exact (R-A) (chain_plan P (R-A) tr)) @ [Z,A])"
    unfolding ch_def chain_plan.simps eq(1) option.sel prod.case
    by (cases out; simp only: if_True if_False deep_exact.simps pieces.simps deep_exact_verts verts.simps un;
        simp only: lo hi eq(7); simp)
qed

end
end
