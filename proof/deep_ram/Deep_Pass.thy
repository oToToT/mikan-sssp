section \<open>Applying the saved centers in order\<close>
theory Deep_Pass
  imports Deep_Saved
begin

text \<open>A skipped center leaves an empty removal prefix. All other
  centers remove just the first prefix of the live records. Keeping
  the records and the four indices lets the merge reuse the same
  search. The saved arrays survive for the next attempt.\<close>

fun remove_count :: "rside \<Rightarrow> nat" where
  "remove_count RMore = 0"
| "remove_count RHeavy = 0"
| "remove_count (RLight i j lo hi) = i"

lemma remove_count_mag: "remove_count x \<le> mag x"
  by (cases x) simp_all

lemma remove_count_cut:
  assumes "rabs ps z = wide_side A w cut"
  shows "rslice ps (remove_count z) = A - after_wide_cut A cut"
proof (cases cut)
  case None then show ?thesis using assms by (cases z) (simp_all add: rabs_def rslice_def)
next
  case (Some x)
  obtain h r out b where "x = (h,r,out,b)" by (cases x)
  then show ?thesis using assms Some by (cases z) (simp_all add: rabs_def rslice_def)
qed

lemma live_prefix_size:
  assumes dist: "distinct (map snd ps)"
  shows "length (take i (live_records a ps)) = card (rslice (live_records a ps) i)"
proof -
  have eq: "map snd (live_records a ps) = filter ((!) a) (map snd ps)"
    by (induction ps) (simp_all add: live_records_def)
  have d: "distinct (map snd (take i (live_records a ps)))"
    unfolding take_map[symmetric] eq by (intro distinct_take distinct_filter dist)
  show ?thesis unfolding rslice_def distinct_card[OF d] by simp
qed

type_synonym saved_array = "bool \<times> helem list"
type_synonym wide_record = "helem list \<times> rside"
type_synonym wide_state = "bool list \<times> nat"

context band_ram
begin

lemma unmark_prefix_time:
  "ttime (unmark a v i ps) \<le> 10 * length (take i ps) + 1"
proof (induction ps arbitrary: a v i)
  case Nil then show ?case by (cases i) simp_all
next
  case (Cons p ps)
  show ?case
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc j)
    show ?thesis
      using Cons.IH[of "a[snd p := False]" "v - mass ! snd p" j] Cons.IH[of a v j]
      unfolding Suc by (cases "snd p < N \<and> a ! snd p"; simp del: de_Morgan_conj; linarith)
  qed
qed

definition rwide_step ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> helem list \<Rightarrow>
     wide_state \<Rightarrow> (wide_state \<times> wide_record) tick" where
  "rwide_step T g n den peel fuel ps av = do {
     z \<leftarrow> rreader.rwide_visit mass ps btab L T g n D den peel (fst av) fuel;
     i \<leftarrow> step 1 (remove_count (snd z));
     bv \<leftarrow> unmark (fst av) (snd av) i (fst z);
     tret (bv,z) }"

fun rwide_pass ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> saved_array list \<Rightarrow>
     wide_state \<Rightarrow> (wide_state \<times> wide_record list) tick" where
  "rwide_pass T g n den peel fuel [] av = step 1 (av,[])"
| "rwide_pass T g n den peel fuel (p#ps) av = do {
     x \<leftarrow> rwide_step T g n den peel fuel (snd p) av;
     y \<leftarrow> rwide_pass T g n den peel fuel ps (fst x);
     step 4 (fst y, snd x # snd y) }"

lemma rwide_pass_length:
  "length (snd (tval (rwide_pass T g n den peel fuel ps av))) = length ps"
  by (induction ps arbitrary: av) simp_all

lemma rwide_pass_snoc:
  "tval (rwide_pass T g n den peel fuel (ps @ [p]) av) =
     (let y = tval (rwide_pass T g n den peel fuel ps av);
          x = tval (rwide_step T g n den peel fuel (snd p) (fst y))
      in (fst x, snd y @ [snd x]))"
    "ttime (rwide_pass T g n den peel fuel (ps @ [p]) av) =
       ttime (rwide_pass T g n den peel fuel ps av) +
       (ttime (rwide_step T g n den peel fuel (snd p) (fst (tval (rwide_pass T g n den peel fuel ps av)))) + 4)"
  by (induction ps arbitrary: av) (simp_all add: Let_def add.assoc add.left_commute add.commute)

end

fun wide_trace where
  "wide_trace select w [] A = []"
| "wide_trace select w (z#zs) A = wide_side A w (select z A) #
     wide_trace select w zs (after_wide_cut A (select z A))"

context candidate_attempt
begin

abbreviation "select_saved \<equiv> deep_wide_stage.stored_wide_cut E c P mass D L B.bG e"
abbreviation "after_saved z A \<equiv> after_wide_cut A (select_saved z A)"
abbreviation "saved_step \<equiv> rwide_step (G.vol P) B.bG wide_count wide_den wide_peel (2^(2^e))"
abbreviation "saved_pass \<equiv> rwide_pass (G.vol P) B.bG wide_count wide_den wide_peel (2^(2^e))"

definition saved_ok where
  "saved_ok z p \<longleftrightarrow> (case z of (Z,s,out) \<Rightarrow>
    s \<in> P \<and> 4 * G.vol (oriented_ball E c P s out (7*D)) \<le> G.vol P \<and>
    fst p = out \<and> (\<exists>ps. records_ok out P s ps \<and> snd p = rebased (6*D) ps))"

lemma save_light:
  assumes cs: "attempt_centers_ok cs" and hit: "deep_attempt cs = Inl (Z,s,out)"
    and ok: "records_ok out P s ps" and saved: "list_all2 saved_ok cs xs"
  shows "list_all2 saved_ok ((Z,s,out)#cs) ((out,tval (trebase (6*D) ps))#xs)"
proof -
  interpret W: deep_wide_stage E c P mass D L B.bG e "\<lambda>out u. ending_points out P u"
    by (rule deep_wide_stage.intro)
       (use G.finite_sub[OF P(1)] G.vol_pos[OF P(1,2)] B.params_pos
          Full.region_points(1)[OF P(1)] in \<open>auto simp: G.vol_def\<close>)
  have head: "s \<in> P \<and> 4 * G.vol (oriented_ball E c P s out (7*D)) \<le> G.vol P"
    using attempt_step[OF cs hit] by (simp add: attempt_centers_ok_def W.wide_centers_ok_def G.vol_def)
  show ?thesis using ok saved head by (auto simp: saved_ok_def trebase_eq)
qed

definition wide_state_ok where
  "wide_state_ok A av \<longleftrightarrow> length (fst av) = N \<and> marked (fst av) = A \<and> snd av = G.vol A"

lemma saved_step_spec:
  assumes good: "saved_ok z p" and sub: "A \<subseteq> P" and init: "wide_state_ok A av"
  defines "x \<equiv> saved_step (snd p) av"
  shows "wide_state_ok (after_saved z A) (fst (tval x))"
    "rabs (fst (snd (tval x))) (snd (snd (tval x))) = wide_side A wide_peel (select_saved z A)"
    "ttime x + 10 * card (after_saved z A) \<le> 125 * length (snd p) + 155 + 10 * card A"
    "length (snd p) \<le> G.vol P"
proof -
  interpret W: deep_wide_stage E c P mass D L B.bG e "\<lambda>out u. ending_points out P u"
    by (rule deep_wide_stage.intro)
       (use G.finite_sub[OF P(1)] G.vol_pos[OF P(1,2)] B.params_pos
          Full.region_points(1)[OF P(1)] in \<open>auto simp: G.vol_def\<close>)
  obtain Z s out where z: "z = (Z,s,out)" by (cases z)
  obtain ps where ok: "records_ok out P s ps" and s: "s \<in> P"
    and cap: "4 * G.vol (oriented_ball E c P s out (7*D)) \<le> G.vol P"
    and arr: "snd p = rebased (6*D) ps" using good by (auto simp: saved_ok_def z)
  obtain a v where av: "av = (a,v)" by (cases av)
  have a: "length a = N" "marked a = A" "v = G.vol (marked a)"
    using init by (auto simp: av wide_state_ok_def)
  interpret R: rreader mass "snd p" btab L "G.vol P" B.bG wide_count D wide_den wide_peel
    by (rule saved_reader)
  let ?visit = "R.rwide_visit a (2^(2^e))"
  let ?y = "tval ?visit"
  let ?i = "remove_count (snd ?y)"
  let ?u = "unmark a v ?i (fst ?y)"
  let ?rest = "after_saved z A"
  have eq: "tval x = (tval ?u,?y)" "ttime x = ttime ?visit + (1 + (ttime ?u + 0))"
    by (simp_all only: x_def av rwide_step_def fst_conv snd_conv tick_simps)
  have side: "rabs (fst ?y) (snd ?y) = wide_side A wide_peel (select_saved z A)"
    unfolding arr z W.stored_wide_cut_def prod.case
    using saved_visit[OF ok s sub[folded a(2)] cap] by (simp only: a(2))
  show "rabs (fst (snd (tval x))) (snd (snd (tval x))) = wide_side A wide_peel (select_saved z A)"
    unfolding eq(1) snd_conv by (rule side)
  have rem: "rslice (fst ?y) ?i = A - ?rest" by (rule remove_count_cut[OF side])
  have sub': "?rest \<subseteq> A" by (rule after_wide_sub)
  have diff: "marked a - set (map snd (take ?i (fst ?y))) = ?rest"
    using rem[unfolded rslice_def] sub' a(2) by blast
  show "wide_state_ok ?rest (fst (tval x))"
    using unmark_spec[OF a(1,3), of ?i "fst ?y"] unfolding eq(1) fst_conv wide_state_ok_def diff by simp
  have d: "distinct (map snd (snd p))" using ok by (simp add: arr records_ok_def)
  have take: "length (take ?i (fst ?y)) = card (rslice (fst ?y) ?i)"
    unfolding R.rwide_visit_value fst_conv by (rule live_prefix_size[OF d])
  have fin: "finite A" using marked_fin[of a] a(2) by simp
  have part: "length (take ?i (fst ?y)) + card ?rest = card A"
    unfolding take rem using card_Diff_subset[OF finite_subset[OF sub' fin] sub'] card_mono[OF fin sub'] by arith
  show "ttime x + 10 * card ?rest \<le> 125 * length (snd p) + 155 + 10 * card A"
    unfolding eq(2) using part R.rwide_visit_time[of a "2^(2^e)"] unmark_prefix_time[of a v ?i "fst ?y"] by linarith
  show "length (snd p) \<le> G.vol P" using ok by (simp add: arr records_ok_def)
qed

text \<open>The last term pays for unmarking. Its telescoping form is
  important since two saved searches may contain the same vertex.\<close>

abbreviation "saved_size ps \<equiv> sum_list (map (\<lambda>p. length (snd p)) ps)"

lemma saved_pass_spec:
  assumes good: "list_all2 saved_ok cs ps" and sub: "A \<subseteq> P" and init: "wide_state_ok A av"
  shows "wide_state_ok (wide_remainder after_saved cs A) (fst (tval (saved_pass ps av))) \<and>
    map (\<lambda>r. rabs (fst r) (snd r)) (snd (tval (saved_pass ps av))) = wide_trace select_saved wide_peel cs A \<and>
    ttime (saved_pass ps av) + 10 * card (wide_remainder after_saved cs A)
      \<le> 125 * saved_size ps + 159 * length cs + 1 + 10 * card A \<and>
    saved_size ps \<le> length cs * G.vol P"
  using good sub init
proof (induction cs arbitrary: ps A av)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  obtain p qs where ps: "ps = p # qs" and p: "saved_ok z p" and qs: "list_all2 saved_ok cs qs"
    using Cons.prems(1) by (cases ps) auto
  let ?x = "saved_step (snd p) av"
  let ?R = "after_saved z A"
  note X = saved_step_spec[OF p Cons.prems(2,3)]
  note I = Cons.IH[OF qs subset_trans[OF after_wide_sub Cons.prems(2)] X(1)]
  show ?case
    unfolding ps rwide_pass.simps tick_simps wide_remainder.simps wide_trace.simps
    using X(3,4) I[THEN conjunct2, THEN conjunct2]
    by (simp add: X(2) I[THEN conjunct1] I[THEN conjunct2, THEN conjunct1]; arith)
qed

corollary saved_pass_result:
  assumes good: "list_all2 saved_ok cs ps" and init: "length a = N" "marked a = P"
  defines "x \<equiv> saved_pass ps (a,G.vol P)"
  shows "wide_state_ok (attempt_region cs) (fst (tval x))"
    "map (\<lambda>r. rabs (fst r) (snd r)) (snd (tval x)) = wide_trace select_saved wide_peel cs P"
    "ttime x \<le> (125 * G.vol P + 159) * length cs + 1 + 10 * card P"
proof -
  have av: "wide_state_ok P (a,G.vol P)" using init by (simp add: wide_state_ok_def)
  note S = saved_pass_spec[OF good subset_refl av, folded x_def]
  show "wide_state_ok (attempt_region cs) (fst (tval x))"
    "map (\<lambda>r. rabs (fst r) (snd r)) (snd (tval x)) = wide_trace select_saved wide_peel cs P"
    using S by blast+
  show "ttime x \<le> (125 * G.vol P + 159) * length cs + 1 + 10 * card P"
    using S by (simp only: add_mult_distrib mult.assoc mult.commute[of "G.vol P" "length cs"]; arith)
qed

lemma saved_step_mag:
  assumes good: "saved_ok z p" and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and mag: "mag p \<le> B" "mag av \<le> B"
  defines "x \<equiv> saved_step (snd p) av"
  shows "tmag x \<le> B" "mag (tval x) \<le> B"
proof -
  interpret R: rreader mass "snd p" btab L "G.vol P" B.bG wide_count D wide_den wide_peel
    by (rule saved_reader)
  obtain ps s out where ok: "records_ok out P s ps" and eq: "snd p = rebased (6*D) ps"
    using good by (auto simp: saved_ok_def split: prod.splits)
  note constants = saved_bounds[OF ok C large, folded eq]
  have p: "mag (snd p) \<le> B" and v: "snd av \<le> B" using mag by (simp_all add: mag_prod_def)
  let ?visit = "R.rwide_visit (fst av) (2^(2^e))"
  let ?y = "tval ?visit"
  let ?u = "unmark (fst av) (snd av) (remove_count (snd ?y)) (fst ?y)"
  have t: "tmag ?visit \<le> B" and y: "mag ?y \<le> B" by (rule R.rwide_visit_mag[OF constants(1,2) p])+
  have i: "remove_count (snd ?y) \<le> B"
    by (rule order_trans[OF remove_count_mag]) (use y in \<open>simp add: mag_prod_def\<close>)
  have u: "tmag ?u \<le> B" "snd (tval ?u) \<le> B"
    by (rule order_trans[OF unmark_mag v], rule order_trans[OF unmark_vol v])
  have val: "mag (tval ?u) \<le> B" using u(2) by (simp add: mag_prod_def)
  show "tmag x \<le> B" "mag (tval x) \<le> B"
    unfolding x_def rwide_step_def tick_simps tmag_simps mag_simps max.bounded_iff
    by (intro conjI t y i u(1) val)+
qed

lemma wide_fst_mag: "mag p \<le> B \<Longrightarrow> mag (fst p) \<le> B"
  by (simp only: mag_prod_def max.bounded_iff)

lemma wide_snd_mag: "mag p \<le> B \<Longrightarrow> mag (snd p) \<le> B"
  by (simp only: mag_prod_def max.bounded_iff)

lemma saved_pass_mag:
  assumes C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and good: "list_all2 saved_ok cs ps" and mag: "mag ps \<le> B" "mag av \<le> B"
  shows "tmag (saved_pass ps av) \<le> B \<and> mag (tval (saved_pass ps av)) \<le> B"
  using good mag
proof (induction cs arbitrary: ps av)
  case Nil then show ?case by simp
next
  case (Cons z cs)
  obtain p qs where ps: "ps = p # qs" and p: "saved_ok z p" and qs: "list_all2 saved_ok cs qs"
    using Cons.prems(1) by (cases ps) auto
  have m: "mag p \<le> B" "mag qs \<le> B" using Cons.prems(2) by (simp_all only: ps mag_list.simps max.bounded_iff)
  note X = saved_step_mag[OF p C large m(1) Cons.prems(3)]
  have av: "mag (fst (tval (saved_step (snd p) av))) \<le> B" by (rule wide_fst_mag[OF X(2)])
  note I = Cons.IH[OF qs m(2) av]
  show ?case unfolding ps rwide_pass.simps tick_simps tmag_simps
    unfolding mag_simps mag_list.simps max.bounded_iff
    by (intro conjI X(1) I[THEN conjunct1] wide_fst_mag[OF I[THEN conjunct2]]
      wide_snd_mag[OF I[THEN conjunct2]] wide_snd_mag[OF X(2)])
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name band_ram.rwide_pass}
  val _ = if null (Thm_Deps.all_oracles @{thms candidate_attempt.saved_pass_result
      candidate_attempt.saved_pass_mag}) then () else error "Unexpected oracle in wide pass"
\<close>

end
