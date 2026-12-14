section \<open>Polynomial arithmetic and address bounds on the word RAM\<close>
theory Public_Words
  imports Public_Rate
begin
hide_const (open) Correctness.cost

definition ram_size where
  "ram_size n A s = n + length A + mag A + s + 8"

lemma size_pos: "1 \<le> ram_size n A s" by (simp add: ram_size_def)

lemma ram_polynomial:
  fixes n m Y s :: nat
  defines "u \<equiv> n + m + Y + s + 8"
  shows "public_max n m Y \<le> 2^200 * u^9"
proof -
  have pos: "1 \<le> u" unfolding u_def by simp
  have one: "u^1 \<le> u^9" by (rule power_increasing) (use pos in simp_all)
  have powers: "u \<le> u^9" "u^4 \<le> u^9"
    by (rule one[unfolded power_one_right], rule power_increasing, simp, rule pos)
  have big: "1 \<le> u^9" using pos powers(1) by simp
  have a: "512 * (n + m + (n+2 * m) + (4*n+4)+1) \<le> 4096 * u"
    unfolding u_def distrib_left by linarith
  have b: "n+4 \<le> u" "n+8 \<le> u" "Suc Y+1 \<le> u" "m+2 \<le> u" "n+m+Y+8 \<le> u"
    unfolding u_def by simp_all
  have p: "price_bound n (Suc Y) \<le> 32*u*u*u"
    unfolding price_bound_def by (intro mult_le_mono b order_refl)
  have x: "public_max n m Y \<le>
      2^88 * (4096*u)^9 + 8*u*(32*u*u*u + 4) + 2*u + 8*u"
    unfolding public_max_def scale_max_def
    by (intro add_mono mult_le_mono order_refl power_mono a b p) auto
  have eq: "8*u*(32*u*u*u + 4) = 256 * u^4 + 32*u"
    by (simp add: power_numeral_even power2_eq_square algebra_simps)
  show ?thesis by (rule order_trans[OF x])
    (use powers big in \<open>simp only: power_mult_distrib eq; simp; linarith\<close>)
qed

context unbounded_compaction
begin

lemma inside_polynomial:
  "inside_cost \<le> 2^116 * ram_size n A source ^ 4"
proof -
  let ?u = "ram_size n A source"
  have u: "Suc rvol \<le> 4 * ?u"
    using compact_volume_count min.cobounded1[of "length A" "n*n"]
    unfolding ram_size_def distrib_left by linarith
  have b: "scale_units rvol \<le> 2^78 * (4 * ?u)^3"
  proof -
    have le: "scale_units rvol \<le> scale_time rvol" by simp
    show ?thesis by (rule order_trans[OF le], rule order_trans[OF scale_time_polynomial],
        rule mult_le_mono2, rule power_mono[OF u]) simp
  qed
  have k: "P.round_count+1 \<le> ?u"
    using bits_le[of rW] bits_le[of rN] compact_vertex_count
      order_trans[OF wb_le input_weight_mag] unfolding ram_size_def by arith
  have eq: "2^32 * (2^78 * (4 * ?u)^3) * ?u = 2^116 * ?u^4"
    by (simp add: power_mult_distrib power3_eq_cube power_numeral_even power2_eq_square Let_def mult_ac)
  show ?thesis by (rule order_trans[OF inside_nat], subst eq[symmetric], intro mult_le_mono b k order_refl)
qed

end

lemma search_polynomial: "search_cost n A s \<le> 2^116 * ram_size n A s ^ 4"
proof (cases "valid_unbounded_input n A s")
  case False then show ?thesis by (simp add: search_cost_def)
next
  case True
  obtain ns where c: "unbounded_compaction n A s ns" "\<exists>ord. dfs_data.dfs A s = Some ([],rev ns,ord)"
    by (rule tpub_prepare_ready[OF True]) (blast intro: that)
  obtain ord where d: "dfs_data.dfs A s = Some ([],rev ns,ord)" using c(2) by blast
  show ?thesis unfolding search_cost_def
    by (simp only: True if_True d option.case prod.case rev_rev_ident unbounded_compaction.inside_polynomial[OF c(1)])
qed

lemma time_polynomial: "public_time n A s \<le> 2^117 * ram_size n A s ^ 4"
proof -
  let ?u = "ram_size n A s"
  have l: "?u^1 \<le> ?u^4" by (rule power_increasing) (simp, rule size_pos)
  have u: "n + length A + 1 \<le> ?u" by (simp add: ram_size_def)
  show ?thesis unfolding public_time_def
    using l u search_polynomial[of n A s] by (simp; linarith)
qed

abbreviation "entry_units \<equiv> Sum_any (the_acost Kentry)"

text \<open>Choose b to cover the fixed number of words per array element and per call frame.
  This bound allows all allocations to remain live until the end of the run.\<close>

definition ram_width :: "nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat" where
  "ram_width b n A s = 202 + 9 * bits (ram_size n A s) + bits (Suc b * Suc entry_units)"

lemma width_log:
  fixes Y :: nat
  assumes ok: "valid_unbounded_input n A s" and w: "\<And>u v z. (u,v,z)\<in>set A \<Longrightarrow> \<bar>z\<bar> \<le> int Y"
  shows "real (ram_width b n A s) \<le> 238 + real (bits (Suc b * Suc entry_units)) +
     9 * log 2 (real (n + length A + Y + 8))"
proof -
  let ?x = "n + length A + Y + 8"
  have s: "s<n" using ok unfolding valid_unbounded_input_def by simp
  have m: "mag A \<le> n + Y"
  proof (unfold mag_list_le, intro ballI)
    fix x assume x: "x\<in>set A"
    obtain u v z where e: "x = (u,v,z)" by (cases x)
    have ends: "u < n \<and> v < n" using ok x unfolding valid_unbounded_input_def list_all_iff e by auto
    have weight: "mag z \<le> Y" by (rule mag_absI[OF w[OF x[unfolded e]]])
    show "mag x \<le> n+Y" unfolding e mag_prod_def using weight ends by simp
  qed
  have a: "ram_size n A s \<le> 3 * ?x" using m s unfolding ram_size_def distrib_left by linarith
  have k: "bits (ram_size n A s) \<le> 3 + bits ?x"
    by (rule order_trans[OF bits_mono[OF a]], rule order_trans[OF bits_mult])
      (rule add_right_mono[OF bits_le])
  have g: "0 < ?x" by simp
  show ?thesis using of_nat_mono[OF k, where 'a=real] bits_le_log_plus_one[OF g]
    unfolding ram_width_def by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
qed

definition public_contract where
  "public_contract n A s z \<longleftrightarrow> wpub_layout n z \<and>
     (if valid_unbounded_input n A s then
        \<exists>r. wpub_observe z = Some r \<and> correct_unbounded_shortest_paths n A s r
      else wpub_observe z = None)"

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms width_log}) then ()
  else error "Oracle in the final word-RAM bounds"
\<close>

lemma public_tags:
  assumes result: "public_contract n A s (tag,marks,labels)"
  shows "(tag=0) \<longleftrightarrow> \<not> valid_unbounded_input n A s"
    "(tag=1) \<longleftrightarrow> valid_unbounded_input n A s \<and> reachable_negative_cycle A s"
    "(tag=3) \<longleftrightarrow> valid_unbounded_input n A s \<and> \<not> reachable_negative_cycle A s"
    "tag=3 \<Longrightarrow> length marks = n \<and> length labels = n"
proof -
  have t: "tag=0 \<or> tag=1 \<or> tag=3" and
    L: "tag=3 \<Longrightarrow> length marks = n \<and> length labels = n"
    using result unfolding public_contract_def wpub_layout_def by auto
  show "(tag=0) \<longleftrightarrow> \<not> valid_unbounded_input n A s"
    "(tag=1) \<longleftrightarrow> valid_unbounded_input n A s \<and> reachable_negative_cycle A s"
    "(tag=3) \<longleftrightarrow> valid_unbounded_input n A s \<and> \<not> reachable_negative_cycle A s"
    using result t by (auto simp: public_contract_def wpub_observe_def correct_shortest_paths_def
        split: if_splits)
  show "tag=3 \<Longrightarrow> length marks = n \<and> length labels = n" by (rule L)
qed

lemma public_distances:
  assumes result: "public_contract n A s (3,marks,labels)" and v: "v<n"
  shows "marks ! v \<longleftrightarrow> reachable A s v"
    "marks ! v \<Longrightarrow> is_shortest_distance A s v (labels ! v)"
proof -
  have V: "valid_unbounded_input n A s" and len: "length marks = n"
    using public_tags[OF result] by auto
  have c: "correct_distance_label (\<lambda>_. True) A s v (wpub_project (marks,labels) v)"
    using result v by (simp add: public_contract_def V wpub_observe_def
        correct_shortest_paths_def len nth_map)
  show "marks ! v \<longleftrightarrow> reachable A s v"
    "marks ! v \<Longrightarrow> is_shortest_distance A s v (labels ! v)"
    using c by (cases "marks ! v"; auto simp: wpub_project_def correct_distance_label_def
      is_shortest_distance_def reachable_def)+
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms public_tags public_distances})
  then () else error "Oracle in the output representation"\<close>

end
