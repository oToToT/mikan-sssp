section \<open>The persistent path of cuts\<close>
theory Batch_Merges
  imports Batch_Decision "Mikan_Deep.Deep_Merge_Accounting" "Mikan_Deep.Deep_Recursion"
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

lemma path_requests:
  assumes "cut_path ok A cs R"
  shows "set (deep_children A (path_plan cs A d)) =
    insert (R,d) ((\<lambda>K. (K,d)) ` set (path_pads cs A))"
  using assms
proof (induction cs arbitrary: A)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  have tail: "cut_path ok (after_wide_cut A (Some z)) cs R" using Cons.prems by simp
  obtain h r out p where z: "z = (h,r,out,p)" by (cases z) auto
  show ?case using Cons.IH[OF tail] by (cases out) (auto simp: z)
qed

context band_csr
begin

definition heavy_seed where
  "heavy_seed X P T \<longleftrightarrow> T \<subseteq> P \<and> (\<exists>u. directed_balls.compact_at (walk_radius E c X) D u T)
    \<and> (\<forall>out. G.vol X < 4 * G.vol (seeded_balls.ball E c P T out D))"

abbreviation "batch_v A \<equiv> real (G.vol A)"
abbreviation "batch_phi A \<equiv> Phi (real L) (batch_v A) (real d)"
abbreviation "batch_density X \<equiv> density (real L) (batch_v X) (real d)"
abbreviation "pad_credit X K \<equiv> size_diameter_credit (batch_v X) (real d) (batch_v K) (real d)"

end

subsection \<open>Combining the two pairs of merges\<close>

lemma merge_work_from_round_limits:
  fixes work inner outer N G P X M :: real
  assumes raw: "work \<le> inner*(2*P+X) + outer*(2*M+P)"
    and caps: "inner \<le> 513*N*G" "outer \<le> 513*N"
    and nonneg: "0 \<le> P" "0 \<le> X" "0 \<le> M"
  shows "work \<le> 513*(N*(2*M+P)+N*G*(2*P+X))"
proof -
  have "work \<le> (513*N*G)*(2*P+X) + (513*N)*(2*M+P)"
    by (rule order_trans[OF raw], intro add_mono mult_right_mono caps) (use nonneg in simp_all)
  also have "\<dots> = 513*(N*(2*M+P)+N*G*(2*P+X))" by algebra
  finally show ?thesis .
qed

definition merge_units where
  "merge_units G N M P Z = N*(2*M+P)+N*G*(2*P+Z::real)"

lemma priced_merge:
  fixes n g :: nat and cost P Z M P' Z' M' :: real
  assumes n: "0 < n" and g: "0 < g"
    and bill: "cost \<le> real (Suc (128*(4*g*n)))*(2*P+Z) + real (Suc (512*n))*(2*M+P)"
    and pos: "0 \<le> P'" "0 \<le> Z'" "0 \<le> M'"
    and larger: "P \<le> P'" "Z \<le> Z'" "M \<le> M'"
  shows "cost \<le> 513 * merge_units (real g) (real n) M' P' Z'"
proof -
  have one: "1 \<le> g*n" using n g by simp
  have "real (Suc (128*(4*g*n))) \<le> real (513*g*n)"
    using one by (simp only: of_nat_le_iff; simp add: algebra_simps; arith)
  then have i: "real (Suc (128*(4*g*n))) \<le> 513*real n*real g" by (simp add: mult_ac)
  have "real (Suc (512*n)) \<le> real (513*n)" using n by (simp only: of_nat_le_iff; arith)
  then have o': "real (Suc (512*n)) \<le> 513*real n" by simp
  have "cost \<le> real (Suc (128*(4*g*n)))*(2*P'+Z') + real (Suc (512*n))*(2*M'+P')"
    by (rule order_trans[OF bill], intro add_mono mult_left_mono) (use larger in linarith)+
  then show ?thesis unfolding merge_units_def
    by (rule merge_work_from_round_limits[OF _ i o' pos])
qed

context band_csr
begin

abbreviation "set_ball P T out \<equiv> seeded_balls.ball E c P T out"
abbreviation "set_height P T out \<equiv> seeded_balls.height E c P T out D"
abbreviation "set_level out \<equiv> seeded_balls.level out"

lemma lawful_covers:
  assumes P: "P \<subseteq> V" and dom: "node_domain nd = P" and law: "band_lawful E c d nd"
  shows "G.vol P \<le> (\<Sum>(K,k)\<leftarrow>node_kids nd. G.vol K)"
proof -
  have ref: "\<exists>t. padded_refinement E c t P (map fst (node_kids nd))"
    using dom law by (cases nd) (auto simp: band_lawful_def)
  then obtain t where pad: "padded_refinement E c t P (map fst (node_kids nd))" by blast
  show ?thesis using divider.padded_mass[OF pad P] by (simp only: map_map comp_def case_prod_unfold)
qed

lemma seed_overlap:
  assumes P: "P \<subseteq> V" and out: "outercore \<subseteq> A" "A \<subseteq> P" and ins: "I \<subseteq> B" "B \<subseteq> P"
  shows "G.vol (A-I) + G.vol (A \<inter> B) + G.vol (P-outercore)
    \<le> G.vol P + (G.vol A - G.vol outercore) + (G.vol B - G.vol I)"
proof -
  have AV: "A \<subseteq> V" and BV: "B \<subseteq> V" using P out ins by blast+
  have save: "G.vol (A-I) + G.vol (A \<inter> B) =
    G.vol ((A-I) \<union> (A \<inter> B)) + G.vol ((A-I) \<inter> (A \<inter> B))"
    unfolding G.vol_def by (rule sum.union_inter[symmetric])
      (use G.finite_sub[OF AV] in auto)
  have first: "G.vol ((A-I) \<union> (A \<inter> B)) \<le> G.vol A"
    by (rule G.vol_mono[OF _ AV]) auto
  have second: "G.vol ((A-I) \<inter> (A \<inter> B)) \<le> G.vol (B-I)"
    by (rule G.vol_mono) (use BV in auto)
  have tail: "G.vol (P-outercore) = G.vol P-G.vol outercore" by (rule G.vol_diff[OF subset_trans[OF out] P])
  have diff: "G.vol (B-I) = G.vol B-G.vol I" by (rule G.vol_diff[OF ins(1) BV])
  show ?thesis using save first second tail diff G.vol_mono[OF subset_trans[OF out] P] by arith
qed

end

end
