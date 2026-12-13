section \<open>The trial passes at a batched node\<close>
theory Batch_Test
  imports "Mikan_Batch_Fallback.Batch_Gate_W"
begin

context band_word_ram
begin

abbreviation "batch_trial vs \<equiv> trial_region N (st True) (to True) (eid True) cst vs"
abbreviation "blank_marks \<equiv> replicate N False"
abbreviation "blank_indices \<equiv> replicate N (0::nat)"
abbreviation "trial_head vs incoming \<equiv> rbex_head vs incoming blank_marks blank_indices"
abbreviation "test_ticks vs \<equiv> 128 * region_mass (set vs) + 128"

lemma trial_head_value:
  fixes incoming :: nat
  assumes vs: "sorted_wrt (<) vs" "set vs \<subseteq> V" "vs \<noteq> []"
  defines "d \<equiv> min incoming (4*length vs)"
  shows "tval (trial_head vs incoming) =
         tval (tband_head_result (length vs) d (batch_trial vs,blank_marks,blank_indices))"
    "ttime (trial_head vs incoming) \<le> test_ticks vs"
proof -
  have dis: "distinct vs" using vs(1) by (simp add: strict_sorted_iff)
  have vN: "set vs \<subseteq> {..<N}" using vs(2) by simp
  let ?tr = "rtrial (st True) (to True) (eid True) cst vs blank_marks blank_indices"
  have TR: "tval ?tr = (batch_trial vs,blank_marks,blank_indices)"
    "ttime ?tr \<le> 100 * (length vs + sum_list (map (deg (st True)) vs) + 1)"
    by (rule rtrial_spec[OF csr(1)[of True] csr(2)[of True] csr(3)[of True] _ dis vN],
        use csr(5) in blast)+
  show "tval (trial_head vs incoming) =
         tval (tband_head_result (length vs) d (batch_trial vs,blank_marks,blank_indices))"
    unfolding tband_head_def d_def by (simp add: TR(1) vs(3))
  have t: "ttime (tband_head_result (length vs) d (batch_trial vs,blank_marks,blank_indices)) \<le> 1"
    by (cases "batch_trial vs" rule: potential_ops.gres.exhaust)
      (simp_all add: tband_head_result_def potential_ops.gres.case split: if_splits)
  have n: "(length vs = 0) = False" using vs(3) by simp
  show "ttime (trial_head vs incoming) \<le> test_ticks vs"
    unfolding tband_head_def prod.case tlen_eq tick_simps n if_False TR(1)
    using TR(2) t[unfolded d_def] vol_list[OF dis vN] unfolding distrib_left by linarith
qed

definition test_result where
  "test_result f vs incoming tag ls d \<longleftrightarrow>
   (if tag < 2 then mround_result (tag=1,ls) = batches f (set vs) incoming
    else batch_trial vs = potential_ops.GMore \<and> 16 < length vs \<and>
      d = min incoming (4 * length vs) \<and> 2 \<le> d)"

lemma trial_head_result:
  assumes vs: "sorted_wrt (<) vs" "set vs \<subseteq> V" "vs \<noteq> []"
    and active: "batch_enabled (set vs)"
    and out: "wbhead_obs (tag,ls,d,legacy_d,mb,ix) = tval (trial_head vs incoming)"
  shows "test_result (Suc f) vs incoming tag ls d \<and> mb=blank_marks \<and> ix=blank_indices"
proof -
  have sort: "sorted_list_of_set (set vs) = vs" by (rule sorted_set_eq[OF vs(1)])
  note obs = out[unfolded trial_head_value(1)[OF vs] wbhead_obs_def prod.case tband_head_result_def]
  show ?thesis
    using obs
    unfolding test_result_def mround_result_def prod.case deep_regions.simps(2) Let_def sort
         if_not_P[OF vs(3)] if_not_P[OF not_not[THEN iffD2, OF active]]
    by (cases "batch_trial vs" rule: potential_ops.gres.exhaust;
       auto simp: potential_ops.gres.case potential_ops.gres.distinct potential_ops.gres.inject
        split: if_splits; arith)
qed

end
end
