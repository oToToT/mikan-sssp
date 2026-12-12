section \<open>Wide cuts on a shrinking remainder\<close>
theory Batch_Removal
  imports Batch_Frontier Batch_Blocks "Mikan_Deep.Deep_Search_Accounting"
begin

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


context band_csr
begin

theorem abort_shrinks:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and abort: "\<not> tolerate (G.vol X) t (G.vol A) (sum_list (map G.vol (targets X t A)))"
    and run: "remove_batch G.vol search (targets X t A) A = (R,cs,None)"
    and cut: "\<And>Z P z. Z \<in> set (targets X t A) \<Longrightarrow> P \<subseteq> A \<Longrightarrow>
      G.vol Z < 2 * G.vol (Z \<inter> P) \<Longrightarrow> search (Z \<inter> P) P = Some z \<Longrightarrow>
      after_wide_cut P (Some z) \<inter> Z = {}"
  shows "4*G.vol R < 3*G.vol A" "G.vol X < t * G.vol A"
proof -
  have sub: "Z \<subseteq> A" if "Z \<in> set (targets X t A)" for Z
    using target_compact[OF X inv A that] by blast
  have AV: "A \<subseteq> V" using A X by blast
  let ?C = "sum_list (map G.vol (targets X t A))"
  have C: "?C \<le> G.vol A" using targets_mass[OF AV, where R=UNIV and X=X and t=t] by simp
  have "?C \<le> 2 * G.vol (A \<inter> (A-R))"
    by (rule order_trans[OF G.batch_removed[OF run AV cut sub] mult_le_mono2[OF targets_mass[OF AV]]])
  moreover have "G.vol (A \<inter> (A-R)) = G.vol A - G.vol R"
    unfolding G.vol_def Int_absorb1[OF Diff_subset]
    by (rule sum_diff_nat[OF finite_subset[OF remove_batch_sub[OF run] G.finite_sub[OF AV]]
      remove_batch_sub[OF run]])
  moreover have "G.vol A < 2 * ?C" "G.vol X < t * ?C" using abort unfolding tolerate_def by auto
  ultimately show "4*G.vol R < 3*G.vol A" "G.vol X < t * G.vol A"
    using mult_le_mono2[OF C, of t] by arith+
qed

end

context directed_balls
begin

lemma seed_diameter:
  assumes Z: "compact_at D u Z"
    and inward: "a \<in> Z" "reaches_in x (2*D) a"
    and outward: "b \<in> Z" "reaches_in b (2*D) y"
  shows "reaches_in x (8*D) y"
proof -
  have mid: "reaches_in a (2*D) u" "reaches_in u (2*D) b"
    using Z inward(1) outward(1) by (auto simp: compact_at_def)
  have eq: "2*D+2*D+(2*D+2*D) = 8*D" by arith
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


context band_csr
begin

definition next_division where
  "next_division X t search A =
    (let zs = targets X t A in
     if tolerate (G.vol X) t (G.vol A) (sum_list (map G.vol zs)) then None
     else (case remove_batch G.vol search zs A of
        (R,cs,h) \<Rightarrow> if h = None then Some R else None))"

abbreviation "division_trace X e search \<equiv>
  batch_trace (next_division X (2^e) search) (3*e) X"

theorem division_trace_bound:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and cut: "\<And>S P z. S \<subseteq> P \<Longrightarrow> P \<subseteq> X \<Longrightarrow> search S P = Some z \<Longrightarrow>
      after_wide_cut P (Some z) \<inter> S = {}"
  defines "As \<equiv> division_trace X e search"
  shows "next_division X (2^e) search (last As) = None"
    "length As \<le> Suc (3*e)" "sum_list (map G.vol As) \<le> 4 * G.vol X"
    "\<And>P. P \<in> set As \<Longrightarrow> P \<subseteq> X"
proof -
  have step: "R \<subseteq> A \<and> 4*G.vol R < 3*G.vol A \<and> G.vol X < 2^e * G.vol A"
    if A: "A \<subseteq> X" and nextA: "next_division X (2^e) search A = Some R" for A R
  proof -
    let ?zs = "targets X (2^e) A"
    obtain cs where run: "remove_batch G.vol search ?zs A = (R,cs,None)"
      and abort: "\<not> tolerate (G.vol X) (2^e) (G.vol A) (sum_list (map G.vol ?zs))"
      using nextA by (auto simp: next_division_def Let_def split: if_splits prod.splits)
    have hit: "after_wide_cut P (Some z) \<inter> Z = {}"
      if "Z \<in> set ?zs" "P \<subseteq> A" "G.vol Z < 2 * G.vol (Z \<inter> P)"
        "search (Z \<inter> P) P = Some z" for Z P z
      using cut[OF Int_lower2 subset_trans[OF that(2) A] that(4)] after_wide_sub[of P "Some z"] by blast
    show ?thesis using abort_shrinks[OF X inv A abort run hit] remove_batch_sub[OF run] by blast
  qed
  note all = batch_trace_bound[OF subset_refl step batch_trace_fuel]
  show "next_division X (2^e) search (last As) = None"
    "length As \<le> Suc (3*e)" "sum_list (map G.vol As) \<le> 4 * G.vol X"
    "\<And>P. P \<in> set As \<Longrightarrow> P \<subseteq> X" using all unfolding As_def by blast+
qed

end


context band_csr
begin

definition division_searches where
  "division_searches X t A =
    expanded_work (\<lambda>P. band_allowance P (sorted_list_of_set P) P P) (residual_tree X t A)"

theorem all_division_searches:
  fixes e :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and cut: "\<And>S P z. S \<subseteq> P \<Longrightarrow> P \<subseteq> X \<Longrightarrow> search S P = Some z \<Longrightarrow>
      after_wide_cut P (Some z) \<inter> S = {}"
  shows "real (sum_list (map (division_searches X (2^e)) (division_trace X e search)))
    \<le> 4 * real (26*Suc B.bG+8) * real (8*2^e) * (143/128) * real (G.vol X)"
proof -
  let ?As = "division_trace X e search"
  let ?K = "real (26*Suc B.bG+8) * real (8*2^e) * (143/128)"
  note trace = division_trace_bound[where e=e and search=search, OF X inv cut]
  have "real (sum_list (map (division_searches X (2^e)) ?As)) \<le>
      sum_list (map (\<lambda>A. ?K * real (G.vol A)) ?As)"
    unfolding real_sum_list division_searches_def
    by (rule sum_list_mono) (rule budgeted_residual_allowance[OF X inv trace(4)]; assumption)
  also have "\<dots> = ?K * real (sum_list (map G.vol ?As))"
    by (simp only: real_sum_list sum_list_const_mult)
  also have "\<dots> \<le> ?K * real (4 * G.vol X)"
    by (rule mult_left_mono[OF of_nat_mono[OF trace(3)]]; (assumption | simp))
  finally show ?thesis by (simp only: of_nat_mult of_nat_numeral mult_ac)
qed

end

end
