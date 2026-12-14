section \<open>The word RAM contract including a simple negative cycle\<close>
theory Cycle_Words
  imports Cycle_Rate
begin

context unbounded_compaction
begin

lemma cycle_inside_polynomial:
  "cycle_inside_cost \<le> 2^121 * ram_size n A source ^ 4"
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
  have k: "cycle_rounds+1 \<le> 4 * ?u"
    using bits_le[of rW] bits_le[of rN] compact_vertex_count
      order_trans[OF wb_le input_weight_mag] unfolding cycle_bits_def ram_size_def distrib_left by linarith
  have eq: "2^35 * (2^78 * (4 * ?u)^3) * (4 * ?u) = 2^121 * ?u^4"
    by (simp add: power_mult_distrib power3_eq_cube power_numeral_even power2_eq_square Let_def mult_ac)
  show ?thesis by (rule order_trans[OF cycle_inside_nat], subst eq[symmetric], intro mult_le_mono b k order_refl)
qed

end

lemma witness_polynomial:
  "witness_time n A s \<le> 2^122 * ram_size n A s ^ 4"
proof -
  let ?u = "ram_size n A s"
  have l: "?u^1 \<le> ?u^4" by (rule power_increasing) (simp, rule size_pos)
  have u: "n + length A + 1 \<le> ?u" by (simp add: ram_size_def)
  have r: "recovery_cost n A s \<le> 33*n + 37*length A + 27 + 2^121 * ?u^4"
  proof (cases "grid_public n A s = Some Negative_Cycle")
    case False then show ?thesis by (simp add: recovery_cost_def)
  next
    case True
    obtain ns where c: "unbounded_compaction n A s ns"
        "recovery_cost n A s = 33*n + 37*length A + 27 + unbounded_compaction.cycle_inside_cost A ns"
      by (rule recovery_nonempty[OF True]) (rule that)
    show ?thesis unfolding c(2) by (rule add_left_mono[OF unbounded_compaction.cycle_inside_polynomial[OF c(1)]])
  qed
  show ?thesis unfolding witness_time_def using l u r time_polynomial[of n A s] by (simp; linarith)
qed

lemma cycle_numeric_bound:
  "8 * (cycle_limit n (Suc (mag A))+4) \<le> 2^200 * ram_size n A s ^ 9"
proof -
  let ?u = "ram_size n A s"
  have a: "n+1 \<le> ?u" "Suc (mag A)+1 \<le> ?u" by (simp_all add: ram_size_def)
  have q: "cycle_limit n (Suc (mag A)) \<le> 256 * ?u * ?u * ?u * ?u * ?u"
    unfolding cycle_limit_def by (intro mult_le_mono order_refl a)
  have p: "?u^5 \<le> ?u^9" by (rule power_increasing) (simp, rule size_pos)
  have b: "1 \<le> ?u^9" by (rule one_le_power, rule size_pos)
  have five: "(5::nat) = Suc (Suc (Suc (Suc (Suc 0))))" by simp
  have "256 * ?u * ?u * ?u * ?u * ?u = 256 * ?u^5"
    by (simp only: five power_Suc power_0 mult_1_right mult.assoc)
  then show ?thesis using p b q by (simp; linarith)
qed

definition witness_space where
  "witness_space b n A s =
     b * (ram_size n A s + Sum_any (the_acost (witness_credits n A s)))"

definition witness_width where
  "witness_width b n A s = 202 + 9 * bits (ram_size n A s) + bits (Suc b * Suc cycle_units)"

lemma witness_space_poly:
  fixes b u X T :: nat
  assumes t: "T \<le> 2^122 * u^4" and pos: "1 \<le> u"
  shows "b * (u + T * X) \<le> 2^200 * u^9 * (Suc b * Suc X)"
proof -
  let ?P = "2^200 * u^9"
  have i: "u^1 \<le> u^9" by (rule power_increasing) (use pos in simp_all)
  have j: "u \<le> ?P" by (rule order_trans[OF i[unfolded power_one_right]]) simp
  have k: "T \<le> ?P"
    by (rule order_trans[OF t], rule mult_le_mono, simp, rule power_increasing) (use pos in simp_all)
  have "b * (u + T * X) \<le> Suc b * (?P + ?P * X)"
    by (intro mult_le_mono add_mono j k) simp_all
  also have "\<dots> = ?P * (Suc b * Suc X)" by (simp add: algebra_simps)
  finally show ?thesis .
qed

theorem witness_fits:
  assumes width: "witness_width b n A s \<le> LENGTH('l::len2)"
  shows "public_max n (length A) (mag A) < max_snat LENGTH('l)"
    "8*(cycle_limit n (Suc (mag A))+4) < max_snat LENGTH('l)"
    "witness_space b n A s < max_snat LENGTH('l)"
    "s < max_snat LENGTH('l)"
proof -
  let ?u = "ram_size n A s"
  let ?c = "Suc b * Suc cycle_units" and ?P = "2^200 * ?u^9"
  have aux: "200 + bits ?u * 9 + bits ?c < LENGTH('l)-1"
    using width unfolding witness_width_def by arith
  have "2^200 * ?u^9 * ?c \<le> 2^200 * (2^bits ?u)^9 * 2^bits ?c"
    by (intro mult_le_mono power_mono order_refl less_imp_le[OF less_two_power_bits]) simp
  also have "\<dots> = 2 ^ (200 + bits ?u * 9 + bits ?c)"
    by (simp only: power_add power_mult)
  also have "\<dots> < max_snat LENGTH('l)" using aux by (simp add: max_snat_def)
  finally have limit: "?P * ?c < max_snat LENGTH('l)" .
  have c: "1 \<le> ?c" by simp
  have u: "?P \<le> ?P * ?c" using mult_le_mono2[OF c, of ?P] by (simp only: mult_1_right)
  have p: "?P < max_snat LENGTH('l)" by (rule le_less_trans[OF u limit])
  show "public_max n (length A) (mag A) < max_snat LENGTH('l)"
    by (rule le_less_trans[OF _ p], unfold ram_size_def, rule ram_polynomial)
  show "8*(cycle_limit n (Suc (mag A))+4) < max_snat LENGTH('l)"
    by (rule le_less_trans[OF cycle_numeric_bound p])
  show "witness_space b n A s < max_snat LENGTH('l)"
    unfolding witness_space_def witness_credits_def sum_credits_mult
    by (rule le_less_trans[OF witness_space_poly[OF witness_polynomial size_pos] limit])
  have i: "?u^1 \<le> ?u^9" by (rule power_increasing) (simp, rule size_pos)
  have "s \<le> ?u" by (simp add: ram_size_def)
  also have "\<dots> \<le> ?P" by (rule order_trans[OF i[unfolded power_one_right]]) simp
  finally show "s < max_snat LENGTH('l)" by (rule le_less_trans[OF _ p])
qed

lemma witness_width_log:
  fixes Y :: nat
  assumes ok: "valid_unbounded_input n A s" and w: "\<And>u v z. (u,v,z)\<in>set A \<Longrightarrow> \<bar>z\<bar> \<le> int Y"
  shows "real (witness_width b n A s) \<le> 238 + real (bits (Suc b * Suc cycle_units)) +
     9 * log 2 (real (n + length A + Y + 8))"
proof -
  have "real (ram_width b n A s) \<le> 238 + real (bits (Suc b * Suc entry_units)) +
     9 * log 2 (real (n + length A + Y + 8))" by (rule width_log[OF ok], erule w)
  then show ?thesis unfolding ram_width_def witness_width_def by (simp only: of_nat_add; linarith)
qed

definition witness_contract where
  "witness_contract n A s r \<longleftrightarrow> (case r of (z,out) \<Rightarrow> public_contract n A s z \<and>
     (if wpub_observe z = Some Negative_Cycle then reported_cycle A s out else out = (0,[])))"

theorem witness_ram:
  assumes width: "witness_width b n A s \<le> LENGTH('l::len2)"
  shows "wcycle_entry TYPE('l) n (length A) s A \<le>
    SPECT (emb (witness_contract n A s) (lift_acost (witness_credits n A s)))"
proof (unfold witness_credits_def, rule spec_postK[OF witness_bound[OF witness_fits(1,2)[OF width]]])
  fix r assume result: "witness_result n A s r"
  obtain z out where r: "r=(z,out)" by (cases r)
  have eq: "wpub_observe z = grid_public n A s" and c: "cycle_result n A s out" and lay: "wpub_layout n z"
    using result by (simp_all add: witness_result_def r)
  have ok: "public_contract n A s z"
    unfolding public_contract_def eq using lay grid_public_correct[of n A s]
    by (cases "grid_public n A s") auto
  show "witness_contract n A s r" using c by (simp add: r witness_contract_def ok eq cycle_result_def)
qed

lemmas witness_ram_llvm = llvm_costed_refinement[OF
  wcycle_entry_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] witness_ram]

lemma reachable_cycle_report:
  assumes ok: "valid_unbounded_input n A s" "witness_contract n A s (z,k,zs)"
  shows "reachable_negative_cycle A s \<longleftrightarrow> wpub_observe z=Some Negative_Cycle"
    "reachable_negative_cycle A s \<Longrightarrow> k=length zs \<and> cycle_witness A s zs \<and> minimum_cycle_mean A s zs"
    "\<not>reachable_negative_cycle A s \<Longrightarrow> k=0 \<and> zs=[]"
proof -
  obtain r where r: "wpub_observe z=Some r" "correct_unbounded_shortest_paths n A s r"
    using ok by (auto simp: public_contract_def witness_contract_def)
  show eq: "reachable_negative_cycle A s \<longleftrightarrow> wpub_observe z=Some Negative_Cycle"
    using r by (cases r; simp_all add: correct_shortest_paths_def)
  show "reachable_negative_cycle A s \<Longrightarrow> k=length zs \<and> cycle_witness A s zs \<and> minimum_cycle_mean A s zs"
    "\<not>reachable_negative_cycle A s \<Longrightarrow> k=0 \<and> zs=[]"
    using ok(2) by (auto simp: eq witness_contract_def reported_cycle_def split: if_splits)
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms witness_ram_llvm witness_width_log witness_fits
      witness_instruction_bound reachable_cycle_report}) then ()
  else error "Oracle in the word RAM proof with a sized cycle witness"
\<close>

end
