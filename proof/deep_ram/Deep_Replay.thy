section \<open>Extracting the residual and restoring the ambient marks\<close>
theory Deep_Replay
  imports Deep_Pass_Bill
begin

text \<open>The residual division uses a sorted vertex array. Filtering
  the parent array gives that order even when the searches break ties
  differently. Restore the marks of the parent before returning. A
  proposed center must be examined in the entire parent region, and
  any restart needs the same marks again.\<close>

type_synonym replay_result = "nat list \<times> nat \<times> bool list \<times> wide_record list"

context band_ram
begin

definition rwide_replay ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow>
     saved_array list \<Rightarrow> bool list \<Rightarrow> replay_result tick" where
  "rwide_replay T g n den peel fuel Ps xs a = do {
     y \<leftarrow> rwide_pass T g n den peel fuel xs (a,T);
     R \<leftarrow> tfilter 2 ((!) (fst (fst y))) Ps;
     b' \<leftarrow> tfoldl 3 (\<lambda>v m. m[v := True]) Ps (fst (fst y));
     tret (R,snd (fst y),b',snd y) }"

end

context candidate_attempt
begin

abbreviation "saved_replay \<equiv> rwide_replay (G.vol P) B.bG wide_count wide_den wide_peel (2^(2^e))"

lemma replay_extract:
  assumes sorted: "sorted_wrt (<) Ps" and ps: "set Ps = P" and init: "length a = N" "marked a = P"
    and rest: "wide_state_ok (attempt_region cs) av"
  shows "filter ((!) (fst av)) Ps = sorted_list_of_set (attempt_region cs)"
    "fold (\<lambda>v m. m[v := True]) Ps (fst av) = a"
    "snd av = G.vol (attempt_region cs)"
proof -
  let ?R = "attempt_region cs"
  have sub: "?R \<subseteq> P" by (rule carved_remainder_sub)
  have marks: "marked (fst av) = ?R" "length (fst av) = N" using rest by (auto simp: wide_state_ok_def)
  have ids: "set Ps \<subseteq> {..<N}" using ps P(1) region by blast
  have "filter ((!) (fst av)) Ps = filter (\<lambda>v. v \<in> ?R) Ps"
    by (rule filter_cong[OF refl]) (use ids marks in \<open>auto simp: marked_def\<close>)
  also have "\<dots> = sorted_list_of_set ?R"
    by (rule sorted_filter_set[symmetric, OF sorted]) (use sub ps in simp)
  finally show "filter ((!) (fst av)) Ps = sorted_list_of_set ?R" .
  note fold = fold_mark[OF marks(2) ids, of True]
  show "fold (\<lambda>v m. m[v := True]) Ps (fst av) = a"
    by (rule nth_equalityI) (use fold init marks ps sub in \<open>auto simp: marked_def\<close>)
  show "snd av = G.vol ?R" using rest by (simp add: wide_state_ok_def)
qed

lemma rwide_replay_spec:
  assumes good: "list_all2 saved_ok cs xs" and ps: "sorted_wrt (<) Ps" "set Ps = P"
    and init: "length a = N" "marked a = P"
  defines "x \<equiv> saved_replay Ps xs a"
  shows "tval x = (sorted_list_of_set (attempt_region cs),G.vol (attempt_region cs),a,
      snd (tval (saved_pass xs (a,G.vol P))))"
    "ttime x \<le> (125 * G.vol P + 159) * length cs + 4 + 16 * card P"
proof -
  note S = saved_pass_result[OF good init]
  note X = replay_extract[OF ps init S(1)]
  have l: "length Ps = card P" using ps distinct_card[of Ps] by (simp add: strict_sorted_iff)
  show "tval x = (sorted_list_of_set (attempt_region cs),G.vol (attempt_region cs),a,
      snd (tval (saved_pass xs (a,G.vol P))))"
    unfolding x_def rwide_replay_def tfilter_eq tmark_eq tick_simps X by (rule refl)
  show "ttime x \<le> (125 * G.vol P + 159) * length cs + 4 + 16 * card P"
    unfolding x_def rwide_replay_def tfilter_eq tmark_eq tick_simps l using S(3) by arith
qed

lemma rwide_replay_mag:
  fixes a :: "bool list"
  assumes C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b" and ps: "set Ps = P"
    and good: "list_all2 saved_ok cs xs" and mag: "mag xs \<le> B"
  defines "x \<equiv> saved_replay Ps xs a"
  shows "tmag x \<le> B" "mag (tval x) \<le> B"
proof -
  let ?p = "saved_pass xs (a,G.vol P)"
  have T: "G.vol P \<le> Tm" using G.vol_mono[OF P(1) subset_refl] Tm by arith
  have av: "mag (a,G.vol P) \<le> B" using bconst_T1[OF C T] by simp
  note m = saved_pass_mag[OF C large good mag av]
  have v: "mag (snd (fst (tval ?p))) \<le> B" and z: "mag (snd (tval ?p)) \<le> B"
    by (rule wide_snd_mag[OF wide_fst_mag[OF m[THEN conjunct2]]], rule wide_snd_mag[OF m[THEN conjunct2]])
  have n: "N \<le> B" using C by (simp add: bconst_def)
  have pm: "mag Ps \<le> B" using ps P(1) region n unfolding mag_nat_list_le by auto
  have filt: "mag (filter ((!) (fst (fst (tval ?p)))) Ps) \<le> B" by (rule mag_filter_le[OF pm])
  show "tmag x \<le> B" "mag (tval x) \<le> B"
    unfolding x_def rwide_replay_def tfilter_eq tmark_eq tick_simps tmag_simps
    using m[THEN conjunct1] v z filt by (simp_all only: mag_simps mag_bool_list max.bounded_iff zero_le)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name band_ram.rwide_replay}
  val _ = if null (Thm_Deps.all_oracles @{thms candidate_attempt.rwide_replay_spec
      candidate_attempt.rwide_replay_mag}) then () else error "Unexpected oracle while extracting the residual"
\<close>

end
