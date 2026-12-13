section \<open>Prefix masses and the cost of advancing through sorted points\<close>
theory Shell_Points
  imports NREST_Loops "Mikan_Math.Shell_Model"
begin

definition hlist :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> helem list" where
  "hlist ks vs n = take n (zip ks vs)"

text \<open>The decomposition proofs need the cursor's exact credit vector
and the mass of each prefix. The array implementation and its refinement
are checked separately in \<open>Shell_Cursor\<close>.\<close>

abbreviation "shell_guard_charge \<equiv> Abstract_Cost.cost ''icmp_slt'' (1::nat) + Abstract_Cost.cost ''if'' 1 + mop_array_nth_cost + Abstract_Cost.cost ''icmp_sle'' 1"
abbreviation "shell_step_charge \<equiv> mop_array_nth_cost + mop_array_nth_cost + Abstract_Cost.cost ''add'' (2::nat)"
abbreviation "shell_guard_exit \<equiv> shell_guard_charge + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
abbreviation "shell_cursor_unit \<equiv> shell_guard_charge + shell_step_charge + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"

definition shell_cursor_cost where
  "shell_cursor_cost delta = delta *m shell_cursor_unit + shell_guard_exit"
definition shell_mass where
  "shell_mass (mass::nat list) verts k = (\<Sum>i\<leftarrow>[0..<k]. mass!(verts!i))"
lemma shell_mass_mono: "i\<le>j \<Longrightarrow> shell_mass mass verts i \<le> shell_mass mass verts j"
  unfolding shell_mass_def by (induction j) (auto simp: le_Suc_eq)

lemma shell_hlist_mass: "q\<le>length keys \<Longrightarrow> q\<le>length verts \<Longrightarrow>
    vol_pts mass (hlist keys verts q)=shell_mass mass verts q"
  unfolding hlist_def by (induction q) (simp_all add: shell_mass_def vol_pts_def take_Suc_conv_app_nth)

locale shell_points =
  fixes keys :: "int list" and verts mass :: "nat list" and q :: nat
  assumes valid_points: "q\<le>length keys" "q\<le>length verts" "q<max_snat 64"
    "\<And>i. i<q \<Longrightarrow> verts!i<length mass" "shell_mass mass verts q<max_snat 64"
begin

abbreviation "points \<equiv> hlist keys verts q"
abbreviation "prefix_count r \<equiv> length (upto r points)"
abbreviation "prefix_volume r \<equiv> vol_pts mass (upto r points)"

lemma points_length: "length points=q" using valid_points by (simp add: hlist_def)
lemma point_at: "i<q \<Longrightarrow> points!i=(keys!i,verts!i)" using valid_points by (simp add: hlist_def)
lemma count_bound: "prefix_count r \<le> q" using length_takeWhile_le[of _ points] by (simp add: upto_def points_length)
lemma count_mono: "r \<le> r' \<Longrightarrow> prefix_count r \<le> prefix_count r'" using upto_mono[of r r' points] by auto

lemma cursor_vol: "a\<le>q \<Longrightarrow> vol_pts mass (take a points)=shell_mass mass verts a"
  by (induction a) (simp_all add: shell_mass_def vol_pts_def take_Suc_conv_app_nth points_length point_at)

lemma radius_vol: "prefix_volume r=shell_mass mass verts (prefix_count r)"
  using cursor_vol[OF count_bound[of r]] takeWhile_eq_take[of "\<lambda>(k,x). k\<le>r" points]
  unfolding upto_def by metis

lemma radius_cut: "(keys!i\<le>r)=(i<prefix_count r)" if "i\<le>prefix_count r" "i<q"
proof (cases "i<prefix_count r")
  case True then have "upto r points!i \<in> set(upto r points)" by simp
  then have "fst(upto r points!i)\<le>r" unfolding upto_def using set_takeWhileD by fastforce
  then show ?thesis using True takeWhile_nth[OF True[unfolded upto_def]] point_at[OF that(2)] by (simp add: upto_def)
next
  case False then have i: "i=prefix_count r" using that by simp
  have "\<not> (case points!i of (k,x) \<Rightarrow> k\<le>r)"
    using nth_length_takeWhile[of "\<lambda>(k,x). k\<le>r" points] that(2) by (simp add: i upto_def points_length)
  then show ?thesis using point_at[OF that(2)] False by simp
qed

end

lemma shell_cursor_credits: "Sum_any (the_acost (shell_cursor_cost k)) = 13*k+7"
  unfolding shell_cursor_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

context shell_points
begin

lemma radii_cursor_credits:
  assumes order: "mono radius"
  shows "(\<Sum>i\<leftarrow>[0..<k]. Sum_any (the_acost (shell_cursor_cost
    (prefix_count (radius i) - (if i=0 then 0 else prefix_count (radius (i-1)))))))
    = 13*(if k=0 then 0 else prefix_count (radius (k-1))) + 7*k"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  let ?old = "if k=0 then 0 else prefix_count (radius (k-1))"
  have le: "?old \<le> prefix_count (radius k)"
    using count_mono[OF monoD[OF order, of "k-1" k]] by simp
  have step: "13*?old + 7*k + (13*(prefix_count (radius k)-?old)+7) =
    13*prefix_count (radius k)+7*Suc k" using le by arith
  show ?case by (simp only: upt_Suc_append[OF le0] map_append list.map sum_list_append sum_list.Cons sum_list.Nil add_0_right Suc.IH; simp add: shell_cursor_credits step)
qed

end

end
