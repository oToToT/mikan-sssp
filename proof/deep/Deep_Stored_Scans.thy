section \<open>Counting passes over a stored ball\<close>
theory Deep_Stored_Scans
  imports Deep_Attempts Deep_Search_Accounting "Mikan_Staged.Peel_Cursor"
begin

fun find_with_count where
  "find_with_count p [] = (None,0)"
| "find_with_count p (x#xs) =
    (if p x then (Some x,1) else map_prod id Suc (find_with_count p xs))"

lemma find_with_count_result[simp]: "fst (find_with_count p xs) = List.find p xs"
  by (induction xs) (auto simp: map_prod_def split: prod.splits)

lemma find_with_count_bound: "snd (find_with_count p xs) \<le> length xs"
  by (induction xs) (auto simp: map_prod_def split: prod.splits)

definition wide_choice_reads where
  "wide_choice_reads L T G s e =
    (let (block,n) = find_with_count (dy_block L T G s) [0..<wide_blocks L G e] in
     case block of None \<Rightarrow> (None,n,0)
       | Some k \<Rightarrow> (let (result,m) = find_with_count (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G]
                    in (result,n,m)))"

lemma wide_choice_reads_post:
  assumes run: "wide_choice_reads L T G s e = (result,n,m)"
  shows "result = choose_wide L T G s e \<and> n \<le> wide_blocks L G e \<and> m \<le> 2*G"
proof -
  obtain hit b where hit: "find_with_count (dy_block L T G s) [0..<wide_blocks L G e] = (hit,b)"
    by (cases "find_with_count (dy_block L T G s) [0..<wide_blocks L G e]") auto
  have b: "b \<le> wide_blocks L G e" using find_with_count_bound[of "dy_block L T G s" "[0..<wide_blocks L G e]"] unfolding hit by simp
  have block: "List.find (dy_block L T G s) [0..<wide_blocks L G e] = hit"
    using find_with_count_result[of "dy_block L T G s" "[0..<wide_blocks L G e]"] unfolding hit by simp
  show ?thesis
  proof (cases hit)
    case None
    then show ?thesis using run b by (simp add: wide_choice_reads_def choose_wide_def hit block)
  next
    case (Some k)
    let ?xs = "[4*G*k+G..<4*G*k+3*G]"
    obtain cut a where cut: "find_with_count (band_cut_test L T G s) ?xs = (cut,a)"
      by (cases "find_with_count (band_cut_test L T G s) ?xs") auto
    have key: "List.find (band_cut_test L T G s) ?xs = cut"
      using find_with_count_result[of "band_cut_test L T G s" ?xs] unfolding cut by simp
    have a: "a \<le> length ?xs" using find_with_count_bound[of "band_cut_test L T G s" ?xs] unfolding cut by simp
    have "length ?xs = 2*G" by simp
    then show ?thesis using run a b by (simp add: wide_choice_reads_def choose_wide_def hit block Some cut key)
  qed
qed

context shell_points
begin

abbreviation "wide_cursor_pass radius k \<equiv> (\<Sum>i\<leftarrow>[0..<k]. Sum_any (the_acost (shell_cursor_cost
    (prefix_count (radius i) - (if i=0 then 0 else prefix_count (radius (i-1)))))))"

lemma wide_cursor_pass_bound:
  assumes "mono radius"
  shows "wide_cursor_pass radius k \<le> 13*q + 7*k"
proof -
  have eq: "wide_cursor_pass radius k = 13*(if k=0 then 0 else prefix_count (radius (k-1))) + 7*k"
    by (rule radii_cursor_credits[OF assms])
  have le: "(if k=0 then 0 else prefix_count (radius (k-1))) \<le> q" by (simp add: count_bound)
  show ?thesis unfolding eq by (rule add_right_mono[OF mult_le_mono2[OF le]])
qed

text \<open>
  The block pass reads its starting prefix and one new prefix for each test.
  Four cursors read the lower peel radius, the core, the pad and the upper
  peel radius for each tested shell. The initial filter reads each stored
  record once. Copying the core, pad and peel and removing the core use at
  most four passes over the filtered records. The bill also counts the tests.
\<close>
lemma wide_choice_scan_bound:
  assumes reads: "wide_choice_reads L T G s e = (result,n,m)"
    and ranges: "mono blocks" "mono lower" "mono core" "mono pad" "mono upper"
    and filter: "q \<le> stored"
  shows "stored + 4*q + wide_cursor_pass blocks (Suc n) + wide_cursor_pass lower m +
    wide_cursor_pass core m + wide_cursor_pass pad m + wide_cursor_pass upper m + n + m
    \<le> 70*stored + 8*wide_blocks L G e + 58*G + 7"
proof -
  have n: "n \<le> wide_blocks L G e" and m: "m \<le> 2*G" using wide_choice_reads_post[OF reads] by blast+
  have "stored + 4*q + wide_cursor_pass blocks (Suc n) + wide_cursor_pass lower m +
      wide_cursor_pass core m + wide_cursor_pass pad m + wide_cursor_pass upper m + n + m \<le>
      stored + 4*q + (13*q + 7*Suc n) + (13*q + 7 * m) + (13*q + 7 * m) + (13*q + 7 * m) + (13*q + 7 * m) + n + m"
    by (intro add_mono wide_cursor_pass_bound ranges order_refl)
  also have "\<dots> = stored + 69*q + 8*n + 29 * m + 7" by arith
  also have "\<dots> \<le> stored + 69*stored + 8*wide_blocks L G e + 29*(2*G) + 7"
    by (intro add_mono mult_le_mono2 filter n m order_refl)
  also have "\<dots> = 70*stored + 8*wide_blocks L G e + 58*G + 7" by (simp add: algebra_simps)
  finally show ?thesis .
qed

end

context queue_view
begin

lemma stored_record_count: "length points \<le> ovol"
proof -
  have eq: "points = records ovol" by (simp only: points_def settled_def)
  have in_range: "x < N" if "(k,x) \<in> set points" for k x
    using budget_post(2)[of ovol, unfolded Q.ball_post_def] that by (simp only: eq; blast)
  have one: "1 \<le> mass ! snd p" if "p \<in> set points" for p
  proof -
    obtain k x where p: "p = (k,x)" by (cases p)
    have "deg st x < mass ! x" by (rule degrees[OF in_range[OF that[unfolded p]]])
    then show ?thesis unfolding p by simp
  qed
  have cost: "(\<Sum>p\<leftarrow>points. 1::nat) \<le> (\<Sum>p\<leftarrow>points. mass ! snd p)"
    by (rule sum_list_mono) (rule one)
  have units: "(\<Sum>p\<leftarrow>ps. 1::nat) = length ps" for ps by (induction ps) simp_all
  have "length points \<le> vol_pts mass points" using cost[unfolded units[of points]]
    by (simp only: vol_pts_def case_prod_unfold)
  then show ?thesis using points_correct(2) by linarith
qed

end

fun attempt_charge where
  "attempt_charge 0 attempt bill cs = (0::real)"
| "attempt_charge (Suc k) attempt bill cs =
    bill cs + (case attempt cs of Inl z \<Rightarrow> attempt_charge k attempt bill (z#cs) | Inr result \<Rightarrow> 0)"

lemma attempt_charge_bound:
  assumes valid: "ok cs" and per_attempt: "\<And>cs. ok cs \<Longrightarrow> bill cs \<le> B"
    and step: "\<And>cs z. ok cs \<Longrightarrow> attempt cs = Inl z \<Longrightarrow> ok (z#cs)"
    and nonneg: "0 \<le> B"
  shows "attempt_charge k attempt bill cs \<le> real k*B"
  using valid
proof (induction k arbitrary: cs)
  case 0
  show ?case by simp
next
  case (Suc k)
  have curr: "bill cs \<le> B" by (rule per_attempt[OF Suc.prems])
  have rest: "(case attempt cs of Inl z \<Rightarrow> attempt_charge k attempt bill (z#cs) | Inr result \<Rightarrow> 0) \<le> real k*B"
  proof (cases "attempt cs")
    case (Inl z)
    then show ?thesis using Suc.IH[OF step[OF Suc.prems Inl]] by simp
  next
    case (Inr result)
    then show ?thesis using nonneg by simp
  qed
  show ?case using add_mono[OF curr rest] by (simp add: algebra_simps)
qed

context deep_attempt_context
begin

lemma stored_wide_prefix_mass:
  assumes u: "u \<in> P" and j: "j \<le> 4*B.bG*wide_blocks L B.bG e"
  defines "r \<equiv> wide_radius D (4*B.bG*wide_blocks L B.bG e) j"
  shows "prefix_weight mass (filter (\<lambda>p. snd p \<in> A) (ending_points out P u)) r =
    G.vol (A \<inter> oriented_ball E c P u out r)"
proof -
  interpret C: csr_regions V mass L N st to eid cst E c "4*D" d arrange by (rule csr_regions_axioms)
  interpret Q: queue_view N "st out" "to out" "eid out" cst P mass u "4*D" arrange E c out by (rule C.view[OF P(1) u])
  let ?S = "4*B.bG*wide_blocks L B.bG e"
  have "r \<le> wide_radius D ?S ?S" unfolding r_def by (rule wide_radius_mono[OF j])
  also have "\<dots> = 7*D" using B.params_pos(1) by (simp add: wide_radius_def wide_blocks_def)
  finally have "r \<le> 2*(4*D)" by simp
  then show ?thesis unfolding prefix_weight_def G.vol_def by (rule Q.active_record_mass)
qed

definition stored_scan_charge where
  "stored_scan_charge cs = (\<Sum>(Z,u,out)\<leftarrow>cs.
    70*length (ending_points out P u) + 8*wide_blocks L B.bG e + 58*B.bG + 7)"

lemma stored_attempt_scan_bill:
  assumes ok: "attempt_centers_ok cs"
  shows "stored_scan_charge cs \<le> 2^(2^e)*(70*G.vol P + 8*wide_blocks L B.bG e + 58*B.bG + 7)"
proof -
  interpret R: wide_restarts P "(!) mass" "2^e" D "walk_radius E c P"
    by (rule wide_restarts.intro[OF G.finite_sub[OF P(1)] _ walk_radius_directed])
      (use G.vol_pos[OF P(1,2)] in \<open>simp add: G.vol_def\<close>)
  interpret C: csr_regions V mass L N st to eid cst E c "4*D" d arrange by (rule csr_regions_axioms)
  interpret W: deep_wide_stage E c P mass D L B.bG e "\<lambda>out u. ending_points out P u"
    by (rule deep_wide_stage.intro)
      (use G.finite_sub[OF P(1)] G.vol_pos[OF P(1,2)] B.params_pos C.region_points(1)[OF P(1)] in
        \<open>auto simp: G.vol_def\<close>)
  have store: "R.stored_ok cs" using ok by (simp add: attempt_centers_ok_def)
  have centers: "W.wide_centers_ok cs" using ok by (simp add: attempt_centers_ok_def)
  have count: "length cs \<le> 2^(2^e)" using R.stored_count[OF store] by simp
  let ?n = "8*wide_blocks L B.bG e + 58*B.bG + 7"
  have each: "70*length (ending_points out P u) + ?n \<le> 70*G.vol P + ?n"
    if "(Z,u,out) \<in> set cs" for Z u out
  proof -
    have "u \<in> P" using centers that unfolding W.wide_centers_ok_def by auto
    then interpret Q: queue_view N "st out" "to out" "eid out" cst P mass u "4*D" arrange E c out
      by (rule C.view[OF P(1)])
    have "length (ending_points out P u) \<le> G.vol P"
      using Q.stored_record_count unfolding G.vol_def .
    then show ?thesis by simp
  qed
  have "(\<Sum>(Z,u,out)\<leftarrow>cs. 70*length (ending_points out P u) + ?n) \<le> (\<Sum>x\<leftarrow>cs. 70*G.vol P + ?n)"
    by (rule sum_list_mono) (use each in \<open>auto split: prod.splits\<close>)
  also have "\<dots> = length cs*(70*G.vol P + ?n)" by (induction cs) simp_all
  also have "\<dots> \<le> 2^(2^e)*(70*G.vol P + ?n)" by (rule mult_le_mono1[OF count])
  finally show ?thesis unfolding stored_scan_charge_def by (simp only: add.assoc)
qed

theorem stored_scans_across_attempts:
  shows "attempt_charge (2^(2^e)) deep_attempt (real \<circ> stored_scan_charge) [] \<le>
    (real ((2::nat)^(2^e)))^2 * real (70*G.vol P + 8*wide_blocks L B.bG e + 58*B.bG + 7)"
proof -
  let ?a = "(2::nat)^(2^e)"
  let ?B = "real (?a*(70*G.vol P + 8*wide_blocks L B.bG e + 58*B.bG + 7))"
  have one: "(real \<circ> stored_scan_charge) cs \<le> ?B" if "attempt_centers_ok cs" for cs
    using stored_attempt_scan_bill[OF that] by (simp only: of_nat_le_iff comp_apply)
  have "attempt_charge ?a deep_attempt (real \<circ> stored_scan_charge) [] \<le> real ?a*?B"
    by (rule attempt_charge_bound[where ok=attempt_centers_ok, OF attempt_empty one attempt_step]) simp_all
  then show ?thesis by (simp only: of_nat_mult power2_eq_square mult.assoc)
qed

theorem residual_searches_across_attempts:
  "attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs.
     real (expanded_work (\<lambda>A. band_allowance A (sorted_list_of_set A) A A)
       (residual_tree P (2^e) (attempt_region cs)))) []
   \<le> real ((2::nat)^(2^e))*real (26*Suc B.bG+8)*real (8*(2::nat)^e)*(143/128)*real (G.vol P)"
proof -
  let ?a = "(2::nat)^(2^e)"
  let ?c = "real (26*Suc B.bG+8)*real (8*(2::nat)^e)*(143/128)"
  let ?work = "\<lambda>cs. real (expanded_work (\<lambda>A. band_allowance A (sorted_list_of_set A) A A)
       (residual_tree P (2^e) (attempt_region cs)))"
  have charge: "?work cs \<le> ?c*real (G.vol P)" if "attempt_centers_ok cs" for cs
  proof -
    have A: "attempt_region cs \<subseteq> P" by (rule attempt_region_sub[OF that])
    have "?work cs \<le> ?c*real (G.vol (attempt_region cs))"
      by (rule budgeted_residual_allowance[OF P(1,3) A])
    also have "\<dots> \<le> ?c*real (G.vol P)"
      by (rule mult_left_mono) (use G.vol_mono[OF A P(1)] in simp_all)
    finally show ?thesis .
  qed
  have "attempt_charge ?a deep_attempt ?work [] \<le> real ?a*(?c*real (G.vol P))"
    by (rule attempt_charge_bound[where ok=attempt_centers_ok, OF attempt_empty charge attempt_step]) simp_all
  then show ?thesis by (simp only: mult.assoc)
qed

end

end
