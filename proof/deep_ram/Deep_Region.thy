section \<open>Paying for a band subtree inside the deep recursion\<close>
theory Deep_Region
  imports Deep_Fallback
begin

context band_word_ram
begin

text \<open>A small region inside a large graph is a leaf of the deep
  call tree. Its implementation can still make many recursive band
  calls. The bound below includes those calls, the scan deciding
  whether to make them, and one step for the branch. Of the 50 units
  per unit of volume reserved in \<open>rband_spec\<close>, at least 45 remain
  for the caller.\<close>

lemma deep_region_scan:
  assumes vs: "sorted_wrt (<) vs" "set vs \<subseteq> V" "vs \<noteq> []"
  shows "ttime (tdeep_region ms vs cutoff) + 1 \<le> 5 * region_mass (set vs)"
proof -
  have dis: "distinct vs" using vs(1) by (simp add: strict_sorted_iff)
  have count: "length vs \<le> region_mass (set vs)"
    using card_vol_masses[OF vs(2)] distinct_card[OF dis] by simp
  have pos: "0 < length vs" using vs(3) by simp
  show ?thesis unfolding tdeep_region_time using count pos by linarith
qed

abbreviation "solve_deep \<equiv> deep_regions sorted_list_of_set
    (trial_region N (st True) (to True) (eid True) cst) deep_enabled bsolve
    (deep_shape_at c) Bs.rows.combine"

lemma deep_leaf_value:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)"
    and off: "\<not> deep_enabled (set vs)"
    and A: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> incoming" "call_inv edges c (set vs) incoming"
      "region_mass (set vs) + incoming < f" "bws_ok W"
  shows "fst (tval (rband f vs incoming W)) = solve_deep f (set vs) incoming"
    "bws_ok (snd (tval (rband f vs incoming W)))"
proof -
  have eq: "solve_deep f (set vs) incoming = bsolve f (set vs) incoming"
    by (rule deep_disabled_region, rule off)
  show "fst (tval (rband f vs incoming W)) = solve_deep f (set vs) incoming"
    "bws_ok (snd (tval (rband f vs incoming W)))"
    unfolding eq using rband_spec[OF SQ A] by blast+
qed

lemma deep_leaf_time:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)"
    and b: "6 \<le> bandb" and off: "\<not> deep_enabled (set vs)" and ne: "vs \<noteq> []"
    and A: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> incoming" "call_inv edges c (set vs) incoming"
      "region_mass (set vs) + incoming < f" "bws_ok W"
  shows "real (ttime (tdeep_region ms vs cutoff) + 1 + ttime (rband f vs incoming W) +
            45 * region_mass (set vs)) \<le>
         real (2*Q + 200) * deep_call_work c (deep_calls c f (set vs) incoming) + 4"
proof -
  let ?t = "deep_calls c f (set vs) incoming"
  let ?u = "band_calls c f (set vs) incoming"
  let ?m = "region_mass (set vs)"
  have leaf: "?t = Call (set vs) (min incoming (4*card (set vs))) []"
    by (cases f) (simp_all add: Let_def off)
  have nonempty: "set vs \<noteq> {}" using ne by simp
  have sub: "real (ntsum nwork ?u) \<le> deep_call_work c ?t"
    unfolding ntsum_real leaf deep_call_work_def
    apply (simp only: call.sel off refl not_True_eq_False if_False)
    by (rule deep_fallback_bill[where c=c, OF _ b off A(2) nonempty A(4,3)], rule low, assumption)
  have direct: "ttime (rband f vs incoming W) + 50 * ?m \<le> (2*Q + 200) * ntsum nwork ?u + 4"
    using rband_spec[OF SQ A] by blast
  have nat: "ttime (tdeep_region ms vs cutoff) + 1 + ttime (rband f vs incoming W) +
          45 * ?m \<le> (2*Q + 200) * ntsum nwork ?u + 4"
    using direct deep_region_scan[OF A(1,2) ne, of cutoff] by linarith
  have "real (ttime (tdeep_region ms vs cutoff) + 1 + ttime (rband f vs incoming W) + 45 * ?m)
          \<le> real (2*Q + 200) * real (ntsum nwork ?u) + 4"
    using of_nat_mono[OF nat, where 'a=real] by (simp only: of_nat_add of_nat_mult of_nat_numeral)
  also have "\<dots> \<le> real (2*Q + 200) * deep_call_work c ?t + 4"
    by (rule add_mono[OF mult_left_mono[OF sub] order_refl]) simp
  finally show ?thesis .
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.deep_leaf_time band_word_ram.deep_leaf_value})
  then () else error "Unexpected oracle in the cost of a band subtree"
\<close>

end
