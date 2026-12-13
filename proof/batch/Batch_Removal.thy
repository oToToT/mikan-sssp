section \<open>Exact mass and the stopping rule\<close>
theory Batch_Removal
  imports "Mikan_Deep.Deep_Local_Cuts" Batch_Blocks
begin

text \<open>We use both traversals of the computed plan in the same order.
  A member of the output is an exact set. The test uses its own padded
  leaf, even when two padded leaves happen to be equal.\<close>

fun batch_targets :: "('v set \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    'v set list \<Rightarrow> ('v set \<times> nat) list \<Rightarrow> 'v set list" where
  "batch_targets vol M t (Z#zs) ((Q,e)#ks) =
    (let tail = batch_targets vol M t zs ks in
     if M < 2^t * vol Q \<and> vol Q < 2 * vol Z then Z#tail else tail)"
| "batch_targets vol M t _ _ = []"

definition tolerate :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "tolerate M t A C \<longleftrightarrow> 2*C \<le> A \<or> t*C \<le> M"

lemma exact_partition_mass:
  fixes m :: "'a \<Rightarrow> nat"
  assumes "finite A"
  shows "sum_list (map (sum m) (leaves (deep_exact A plan))) = sum m A"
  using assms
proof (induction plan arbitrary: A)
  case (Deep_Leaf d) then show ?case by simp
next
  case (Deep_Cut h r out p lo hi)
  let ?B = "{v\<in>A. h v \<le> r}" and ?C = "{v\<in>A. r < h v}"
  have fin: "finite ?B" "finite ?C" using Deep_Cut.prems by auto
  have disj: "?B \<inter> ?C = {}" and eq: "?B \<union> ?C = A" by auto
  show ?case by (simp only: deep_exact.simps leaves.simps map_append sum_list_append
      Deep_Cut.IH(1)[OF fin(1)] Deep_Cut.IH(2)[OF fin(2)] sum.union_disjoint[OF fin disj, symmetric] eq)
qed

lemma exact_intersect:
  "map (\<lambda>Z. Z \<inter> R) (leaves (deep_exact A plan)) = leaves (deep_exact (A \<inter> R) plan)"
proof (induction plan arbitrary: A)
  case (Deep_Cut h r out p lo hi)
  have eq: "{v\<in>A. P v} \<inter> R = {v\<in>A \<inter> R. P v}" for P by auto
  show ?case by (simp add: Deep_Cut.IH eq)
qed simp

lemma batch_subset_mass:
  fixes w :: "'a set \<Rightarrow> nat"
  shows "sum_list (map w (batch_targets vol M t zs ks)) \<le> sum_list (map w zs)"
  by (induction vol M t zs ks rule: batch_targets.induct) (auto simp: Let_def)

lemma batch_target_origin:
  assumes z: "Z \<in> set (batch_targets vol M t zs ks)"
    and align: "list_all2 (\<subseteq>) zs (map fst ks)"
  shows "\<exists>Q e. (Q,e) \<in> set ks \<and> Z \<subseteq> Q \<and> M < 2^t * vol Q \<and> vol Q < 2 * vol Z"
  using z align
  by (induction vol M t zs ks rule: batch_targets.induct) (auto simp: Let_def split: if_splits)

lemma batch_complement:
  fixes vol :: "nat set \<Rightarrow> nat"
  assumes align: "list_all2 (\<subseteq>) zs (map fst ks)"
    and ok: "\<And>Q e. (Q,e) \<in> set ks \<Longrightarrow> vol Q \<le> M \<and> 1 \<le> e \<and> e \<le> d \<and>
      (\<forall>Z\<subseteq>Q. vol Z \<le> vol Q)"
  shows "real t * (real (sum_list (map vol zs)) -
            real (sum_list (map vol (batch_targets vol M t zs ks)))) \<le>
     node_credit M d vol ks +
       real t * (real (sum_list (map (vol \<circ> fst) ks)) - real (sum_list (map vol zs)))"
  using align ok
proof (induction ks arbitrary: zs)
  case Nil then show ?case by simp
next
  case (Cons y ks)
  obtain Q e where y: "y = (Q,e)" by (cases y)
  obtain Z rs where zs: "zs = Z#rs" and Z: "Z \<subseteq> Q"
    and align: "list_all2 (\<subseteq>) rs (map fst ks)" using Cons.prems(1) by (cases zs) (auto simp: y)
  have pre: "vol Q \<le> M" "1 \<le> e" "e \<le> d" "vol Z \<le> vol Q"
    using Cons.prems(2)[of Q e] Z by (auto simp: y)
  have y0: "real (vol Q) = 0 \<or> 1 \<le> real (vol Q)" by (cases "vol Q") simp_all
  let ?cr = "size_diameter_credit (real M) (real d) (real (vol Q)) (real e)"
  have pay: "real j * real (vol Q) \<le> ?cr" if "2^j * vol Q \<le> M" for j
  proof (rule stage_credit[OF y0])
    show "2^j * real (vol Q) \<le> real M" using of_nat_mono[OF that, where 'a=real] by simp
  qed (use pre in simp_all)
  have nn: "0 \<le> ?cr" using pay[of 0] pre(1) by simp
  have sub: "real t * real (vol Z) \<le> real t * real (vol Q)"
    by (rule mult_left_mono) (use pre(4) in simp_all)
  have rest: "real t * (real (sum_list (map vol rs)) -
        real (sum_list (map vol (batch_targets vol M t rs ks)))) \<le>
      node_credit M d vol ks + real t *
        (real (sum_list (map (vol \<circ> fst) ks)) - real (sum_list (map vol rs)))"
    by (rule Cons.IH[OF align]) (use Cons.prems(2) in auto)
  show ?case
  proof (cases "2^t * vol Q \<le> M")
    case True
    then show ?thesis using rest sub pay[OF True]
      by (simp add: y zs comp_def Let_def right_diff_distrib distrib_left split: if_splits; linarith)
  next
    case False
    show ?thesis
    proof (cases "vol Q < 2 * vol Z")
      case True
      then show ?thesis using False rest sub nn
        by (simp add: y zs comp_def Let_def right_diff_distrib distrib_left mult.left_commute[of "real t" 2] split: if_splits; linarith)
    next
      case False
      then have "real t * (2 * real (vol Z)) \<le> real t * real (vol Q)"
        using of_nat_mono[OF not_less[THEN iffD1, OF False], where 'a=real]
        by (intro mult_left_mono) simp_all
      then show ?thesis using False rest nn
        by (simp add: y zs comp_def Let_def right_diff_distrib distrib_left mult.left_commute[of "real t" 2] split: if_splits; linarith)
    qed
  qed
qed

subsection \<open>Wide cuts on a shrinking remainder\<close>

text \<open>A successful search gives a cut of the current remainder. A
  search returning None asks for a heavy ending on that same remainder.
  The guard against a small intersection is tested before each search.\<close>

fun remove_batch :: "('v set \<Rightarrow> nat) \<Rightarrow>
    ('v set \<Rightarrow> 'v set \<Rightarrow> 'v wide_cut option) \<Rightarrow>
    'v set list \<Rightarrow> 'v set \<Rightarrow> 'v set \<times> 'v wide_cut list \<times> 'v set option" where
  "remove_batch vol search [] A = (A,[],None)"
| "remove_batch vol search (Z#zs) A =
    (let S = Z \<inter> A in
     if 2 * vol S \<le> vol Z then remove_batch vol search zs A
     else case search S A of
       None \<Rightarrow> (A,[],Some S)
     | Some c \<Rightarrow> (case remove_batch vol search zs (after_wide_cut A (Some c)) of
          (R,cs,h) \<Rightarrow> (R,c#cs,h)))"

lemma remove_batch_sub:
  assumes "remove_batch vol search zs A = (R,cs,h)"
  shows "R \<subseteq> A"
  using assms
proof (induction zs arbitrary: A cs)
  case Nil then show ?case by simp
next
  case (Cons Z zs)
  then show ?case
    by (auto simp: Let_def simp del: after_wide_cut.simps split: if_splits option.splits prod.splits;
        meson subsetD after_wide_sub)
qed

context recursion
begin

lemma batch_removed:
  assumes run: "remove_batch vol search zs A = (R,cs,None)" and A: "A \<subseteq> U"
    and cut: "\<And>Z P c. Z \<in> set zs \<Longrightarrow> P \<subseteq> A \<Longrightarrow> vol Z < 2 * vol (Z \<inter> P) \<Longrightarrow>
      search (Z \<inter> P) P = Some c \<Longrightarrow> after_wide_cut P (Some c) \<inter> Z = {}"
    and sub: "\<And>Z. Z \<in> set zs \<Longrightarrow> Z \<subseteq> A"
  shows "sum_list (map vol zs) \<le> 2 * sum_list (map (\<lambda>Z. vol (Z \<inter> (A-R))) zs)"
proof -
  have gone: "2 * vol (Z \<inter> R) \<le> vol Z" if "Z \<in> set zs" for Z
    using run cut that A
  proof (induction zs arbitrary: A cs)
    case Nil then show ?case by simp
  next
    case (Cons Y ys)
    show ?case
    proof (cases "2 * vol (Y \<inter> A) \<le> vol Y")
      case True
      have tail: "remove_batch vol search ys A = (R,cs,None)"
        using Cons.prems(1) True by (simp add: Let_def)
      show ?thesis
      proof (cases "Z = Y")
        case True
        have "vol (Y \<inter> R) \<le> vol (Y \<inter> A)"
          by (rule vol_mono) (use remove_batch_sub[OF tail] Cons.prems(4) in auto)
        then show ?thesis using True \<open>2 * vol (Y \<inter> A) \<le> vol Y\<close> by simp
      next
        case False
        show ?thesis by (rule Cons.IH[OF tail]) (use Cons.prems False in auto)
      qed
    next
      case False
      obtain c ds where hit: "search (Y \<inter> A) A = Some c"
        and tail: "remove_batch vol search ys (after_wide_cut A (Some c)) = (R,ds,None)"
        using Cons.prems(1) False by (auto simp: Let_def split: option.splits prod.splits)
      show ?thesis
      proof (cases "Z = Y")
        case True
        have "after_wide_cut A (Some c) \<inter> Y = {}"
          by (rule Cons.prems(2)[OF _ subset_refl _ hit]) (use False in auto)
        then have "Z \<inter> R = {}" using True remove_batch_sub[OF tail] by blast
        then show ?thesis by (simp add: vol_def)
      next
        case False
        show ?thesis by (rule Cons.IH[OF tail])
          (use Cons.prems after_wide_sub[of A "Some c"] False in \<open>auto; meson subset_trans\<close>)+
      qed
    qed
  qed
  have each: "vol Z \<le> 2 * vol (Z \<inter> (A-R))" if z: "Z \<in> set zs" for Z
  proof -
    have fin: "finite Z" by (rule finite_sub[OF subset_trans[OF sub[OF z] A]])
    have eq: "Z \<inter> (A-R) = Z - (Z \<inter> R)" using sub[OF z] by blast
    have "vol (Z \<inter> (A-R)) = vol Z - vol (Z \<inter> R)"
      unfolding vol_def eq by (rule sum_diff_nat) (use fin in auto)
    then show ?thesis using gone[OF z] by arith
  qed
  show ?thesis unfolding sum_list_const_mult[symmetric] by (intro sum_list_mono each)
qed

end

context directed_balls
begin

lemma seed_diameter:
  assumes Z: "compact_at D u Z"
    and inward: "a \<in> Z" "reaches_in x (4*D) a"
    and outward: "b \<in> Z" "reaches_in b (4*D) y"
  shows "reaches_in x (16*D) y"
proof -
  have mid: "reaches_in a (4*D) u" "reaches_in u (4*D) b"
    using Z inward(1) outward(1) by (auto simp: compact_at_def)
  have eq: "4*D+4*D+(4*D+4*D) = 16*D" by arith
  show ?thesis using compose[OF compose[OF inward(2) mid(1)] compose[OF mid(2) outward(2)]]
    unfolding eq .
qed

end

subsection \<open>Bounding all the divisions, including the discarded ones\<close>

fun batch_trace :: "('a \<Rightarrow> 'a option) \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "batch_trace step 0 A = [A]"
| "batch_trace step (Suc k) A =
    (A # (case step A of None \<Rightarrow> [] | Some R \<Rightarrow> batch_trace step k R))"

lemma batch_trace_bound:
  fixes vol :: "'v set \<Rightarrow> nat"
  assumes sub: "A \<subseteq> X"
    and step: "\<And>P R. P \<subseteq> X \<Longrightarrow> step P = Some R \<Longrightarrow>
      R \<subseteq> P \<and> 4*vol R < 3*vol P \<and> vol X < 2^e * vol P"
    and room: "2^e * 3^k * vol A \<le> 4^k * vol X"
  shows "step (last (batch_trace step k A)) = None \<and>
    length (batch_trace step k A) \<le> Suc k \<and>
    sum_list (map vol (batch_trace step k A)) \<le> 4 * vol A \<and>
    (\<forall>P\<in>set (batch_trace step k A). P \<subseteq> X)"
  using sub room
proof (induction k arbitrary: A)
  case 0
  have "step A = None" using step[OF "0.prems"(1)] "0.prems"(2) by (cases "step A") auto
  then show ?case using "0.prems"(1) by simp
next
  case (Suc k)
  show ?case
  proof (cases "step A")
    case None then show ?thesis using Suc.prems by simp
  next
    case (Some R)
    have R: "R \<subseteq> X" "4 * vol R \<le> 3 * vol A"
      using step[OF Suc.prems(1) Some] Suc.prems(1) by auto
    have "4 * (2^e * 3^k * vol R) \<le> 2^e * 3^(Suc k) * vol A"
      using mult_le_mono2[OF R(2), of "2^e * 3^k"] by (simp add: mult_ac)
    also have "\<dots> \<le> 4 * (4^k * vol X)" using Suc.prems(2) by (simp add: mult_ac)
    finally have fuel: "2^e * 3^k * vol R \<le> 4^k * vol X" by simp
    have ne: "batch_trace step k R \<noteq> []" by (cases k) simp_all
    show ?thesis using Suc.IH[OF R(1) fuel] R(2) Suc.prems(1)
      by (simp add: Some ne; arith)
  qed
qed

lemma batch_trace_fuel: "(2::nat)^e * 3^(3*e) * M \<le> 4^(3*e) * M"
proof -
  have "(2*3^3::nat)^e \<le> (4^3)^e" by (intro power_mono) simp_all
  then show ?thesis unfolding power_mult power_mult_distrib by (rule mult_le_mono1)
qed

end
