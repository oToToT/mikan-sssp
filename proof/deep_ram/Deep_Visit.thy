section \<open>Reading a saved array without changing it\<close>
theory Deep_Visit
  imports Deep_Select
begin

text \<open>Translate distances once when saving a center. Later visits copy
  just the live records into a new array, in distance order. The caller
  uses the returned array together with indices into it. The stored
  array remains available for the next attempt.\<close>

definition live_records :: "bool list \<Rightarrow> helem list \<Rightarrow> helem list" where
  "live_records a ps = filter (\<lambda>p. a ! snd p) ps"

lemma live_records_rebased:
  "live_records a (rebased k ps) = rebased k (live_records a ps)"
  by (induction ps) (auto simp: live_records_def rebased_def split: prod.splits)

lemma live_records_bounds:
  "length (live_records a ps) \<le> length ps"
  "vol_pts mass (live_records a ps) \<le> vol_pts mass ps"
  "mag (live_records a ps) \<le> mag ps"
  unfolding live_records_def vol_pts_def by (auto intro: length_filter_le mag_filter_le sum_list_filter_le_nat)

definition twide_filter :: "bool list \<Rightarrow> helem list \<Rightarrow> helem list tick" where
  "twide_filter a ps = do {
    _ \<leftarrow> step 1 ();
    tfilter 2 (\<lambda>p. a ! snd p) ps }"

lemma twide_filter_eq:
  "twide_filter a ps = step (3 * length ps + 2) (live_records a ps)"
  by (simp add: twide_filter_def tfilter_eq step_pad live_records_def)

context rreader
begin

definition rwide_visit :: "bool list \<Rightarrow> nat \<Rightarrow> (helem list \<times> rside) tick" where
  "rwide_visit a fuel = do {
     kept \<leftarrow> twide_filter a ps;
     z \<leftarrow> rreader.rwide_select mass kept btab L T G n D S w fuel;
     tret (kept,z) }"

lemma rwide_visit_value:
  "tval (rwide_visit a fuel) = (live_records a ps,
     tval (rreader.rwide_select mass (live_records a ps) btab L T G n D S w fuel))"
  by (simp only: rwide_visit_def twide_filter_eq tick_simps)

lemma rwide_visit_time:
  "ttime (rwide_visit a fuel) \<le> 125*q + 153"
proof -
  interpret R: rreader mass "live_records a ps" btab L T G n D S w by unfold_locales (rule btab)
  show ?thesis using R.rwide_select_time[of fuel] live_records_bounds(1)[of a ps]
    unfolding rwide_visit_def twide_filter_eq tick_simps by linarith
qed

lemma live_const:
  assumes C: "rconst B"
  shows "rreader.rconst mass (live_records a ps) T G n D w B"
proof -
  interpret R: rreader mass "live_records a ps" btab L T G n D S w by unfold_locales (rule btab)
  show ?thesis unfolding R.rconst_def using C[unfolded rconst_def]
    live_records_bounds(1)[of a ps] live_records_bounds(2)[of mass a ps] by (blast intro: order.trans)
qed

lemma rwide_visit_mag:
  assumes C: "rconst B" and H: "8*(T+1) \<le> B" and P: "mag ps \<le> B"
  shows "tmag (rwide_visit a fuel) \<le> B" "mag (tval (rwide_visit a fuel)) \<le> B"
proof -
  interpret R: rreader mass "live_records a ps" btab L T G n D S w by unfold_locales (rule btab)
  have c: "R.rconst B" by (rule live_const[OF C])
  have m: "mag (live_records a ps) \<le> B" by (rule order_trans[OF live_records_bounds(3) P])
  show "tmag (rwide_visit a fuel) \<le> B" "mag (tval (rwide_visit a fuel)) \<le> B"
    using R.rwide_select_mag[OF c H, of fuel] m by (simp_all add: rwide_visit_def twide_filter_eq)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name rreader.rwide_visit};
  val _ = if null (Thm_Deps.all_oracles @{thms rreader.rwide_visit_value rreader.rwide_visit_time
      rreader.rwide_visit_mag live_records_rebased})
    then () else error "Unexpected oracle in the visit to a saved array";
\<close>

end
