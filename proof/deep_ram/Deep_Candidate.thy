section \<open>Choosing a side or finishing with a heavy split\<close>
theory Deep_Candidate
  imports Deep_Records Deep_Rebase "Mikan_Deep.Deep_Stored_Scans"
begin

context band_ram
begin

lemma rdeep_probe_sorted:
  assumes P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and W: "ws_ok ws"
  shows "sorted (map fst (fst (snd (tval (rdeep_probe out delta T s ua ws)))))"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    using W by (simp_all add: ws ws_ok_def)
  have marks: "(\<lambda>v. v < N \<and> ua ! v) = (\<lambda>v. v \<in> P)" using P(3) by (auto simp: marked_def)
  interpret S: search_ram N "st out" "to out" "eid out" cst "\<lambda>v. v < N \<and> ua ! v"
      mass s "int (2*D)" t r k w ltb
    unfolding marks by (rule ram_search[OF P(1,2)])
  show ?thesis unfolding ws rdeep_probe_def prod.case tick_simps fst_conv snd_conv
    using S.rsearch_spec(1)[OF w0, of T] unfolding S.ball_post_def by blast
qed

end

text \<open>We need two search radii at the same recursive call. The
  smaller grid controls the width of a shell. The larger one supplies
  the cap for searching the ambient region. Both use the same queue.\<close>

type_synonym candidate_result =
  "bool \<times> bool \<times> helem list \<times> (rnode \<times> nat list \<times> nat list) \<times> wstate"

locale candidate_ram =
  band_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm +
  Full: band_ram V mass L N st to eid cst E c "4*D" d arrange b r k w ltb btab Tm
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm
begin

text \<open>The first bit indicates whether a new center is to be stored.
  If so the second bit names the direction. Only a heavy ending uses
  the node component. On the light branches the machine allocates
  two empty tables for that component.\<close>

definition rdeep_candidate ::
  "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wstate \<Rightarrow>
     candidate_result tick" where
  "rdeep_candidate Ps T s ua pa qa ws = do {
     big \<leftarrow> step 1 (4*D);
     x \<leftarrow> band_ram.rdeep_probe mass N st to eid cst big r ltb True D T s ua ws;
     (if fst x then step 2 (True, True, fst (snd x), (RNode Ps [] 1 0 [] 0 0,pa,qa), snd (snd x))
      else do {
        y \<leftarrow> band_ram.rdeep_probe mass N st to eid cst big r ltb False D T s ua (snd (snd x));
        (if fst y then step 2 (True, False, fst (snd y), (RNode Ps [] 1 0 [] 0 0,pa,qa), snd (snd y))
         else do {
           h \<leftarrow> rdeep_ending Ps T (fst (snd x)) (fst (snd y)) pa qa;
           step 1 (False, False, [], h, snd (snd y)) }) }) }"

abbreviation "center_workspace z \<equiv> snd (snd (snd (snd z)))"
abbreviation "center_layout z \<equiv> fst (snd (snd (snd z)))"
abbreviation "center_records z \<equiv> fst (snd (snd z))"

definition records_ok where
  "records_ok out P s ps \<longleftrightarrow> sorted (map fst ps) \<and> distinct (map snd ps) \<and> set (map snd ps) \<subseteq> P \<and>
     length ps \<le> G.vol P \<and> vol_pts mass ps \<le> G.vol P \<and>
     (\<forall>u\<le>8*D. prefix_ball ps u = prefix_ball (ending_points out P s) u \<and>
       prefix_weight mass ps u = prefix_weight mass (ending_points out P s) u)"

definition center_answer where
  "center_answer z =
    (if fst z then Inl (fst (snd z)) else Inr (nabs (fst (center_layout z))))"

definition center_decision where
  "center_decision P s =
    (if 4 * prefix_weight mass (ending_points True P s) (7*D) \<le> G.vol P then Inl True
     else if 4 * prefix_weight mass (ending_points False P s) (7*D) \<le> G.vol P then Inl False
     else Inr (computed_ending b P s))"

abbreviation "candidate_cost \<equiv> 2*SC + 342"

definition center_ok where
  "center_ok P s ws z \<longleftrightarrow>
     center_answer z = center_decision P s \<and>
     (if fst z then records_ok (fst (snd z)) P s (center_records z)
      else nsorted (fst (center_layout z))) \<and>
     zeroed (fst (snd (center_layout z))) \<and> zeroed (snd (snd (center_layout z))) \<and>
     ws_ok (center_workspace z) \<and> ep (center_workspace z) \<le> ep ws + 2"

lemma probe_records_ok:
  assumes P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and W: "ws_ok ws"
  shows "records_ok out P s (fst (snd (tval (Full.rdeep_probe out D T s ua ws))))"
proof -
  note A = Full.rdeep_probe_records[where out=out and delta=D, OF P W]
  note R = Full.rdeep_probe_spec(5)[where out=out and delta=D, OF refl P W]
  have L: "u \<le> 8*D \<Longrightarrow> u \<le> 2*(4*D)" for u by simp
  show ?thesis unfolding records_ok_def
    by (intro conjI Full.rdeep_probe_sorted[OF P W] A(1,5) allI impI;
        use R[OF L] A(3,4) P(4) in auto)
qed

lemma records_after_filter:
  fixes A :: "nat set"
  assumes ok: "records_ok out P s ps" and r: "u \<le> 8*D"
  defines "active \<equiv> filter (\<lambda>p. snd p \<in> A) ps"
  shows "prefix_ball active u = A \<inter> prefix_ball (ending_points out P s) u"
    "prefix_weight mass active u = G.vol (A \<inter> prefix_ball (ending_points out P s) u)"
proof -
  have order: "sorted (map fst ps)" and dist: "distinct (map snd ps)"
    and eq: "prefix_ball ps u = prefix_ball (ending_points out P s) u"
    using ok r unfolding records_ok_def by blast+
  have order': "sorted (map fst active)" unfolding active_def using order by (induction ps) auto
  show "prefix_ball active u = A \<inter> prefix_ball (ending_points out P s) u"
    apply (subst eq[symmetric])
    apply (simp only: prefix_ball_def set_map sorted_upto[OF order] sorted_upto[OF order'])
    unfolding active_def set_filter by auto
  show "prefix_weight mass active u = G.vol (A \<inter> prefix_ball (ending_points out P s) u)"
    unfolding active_def prefix_weight_def G.vol_def prefix_ball_def
    by (rule filtered_ball_mass[OF order dist eq[unfolded prefix_ball_def]])
qed

lemma rdeep_candidate_spec:
  assumes P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and Ps: "sorted_wrt (<) Ps" "set Ps = P" and W: "ws_ok ws"
    and Z: "zeroed pa" "zeroed qa"
  defines "z \<equiv> rdeep_candidate Ps T s ua pa qa ws"
  shows "center_ok P s ws (tval z)" "ttime z \<le> candidate_cost * (T+1)"
proof -
  let ?u = "Full.rdeep_probe True D T s ua ws"
  let ?x = "tval ?u"
  let ?w = "snd (snd ?x)"
  let ?v = "Full.rdeep_probe False D T s ua ?w"
  let ?y = "tval ?v"
  let ?p = "fst (snd ?x)" and ?q = "fst (snd ?y)"
  let ?h = "rdeep_ending Ps T ?p ?q pa qa"
  note A = Full.rdeep_probe_spec[where out=True and delta=D, OF refl P W]
  note Q = Full.rdeep_probe_spec[where out=False and delta=D, OF refl P A(2)]
  note X = Full.rdeep_probe_records[where out=True and delta=D, OF P W]
  note Y = Full.rdeep_probe_records[where out=False and delta=D, OF P A(2)]
  have p0: "length pa = N" "\<forall>v<N. pa ! v = 0" "length qa = N" "\<forall>v<N. qa ! v = 0"
    using Z by (simp_all add: zeroed_def)
  have r: "u \<le> 8*D \<Longrightarrow> u \<le> 2*(4*D)" for u by simp
  have agree: "prefix_ball ?p u = prefix_ball (ending_points True P s) u \<and>
        prefix_weight mass ?p u = prefix_weight mass (ending_points True P s) u"
      "prefix_ball ?q u = prefix_ball (ending_points False P s) u \<and>
        prefix_weight mass ?q u = prefix_weight mass (ending_points False P s) u"
    if "u \<le> 8*D" for u by (intro A(5)[OF r[OF that]] Q(5)[OF r[OF that]])+
  note H = rdeep_ending_spec[OF P(1,2) Ps P(4) agree X(1,2) Y(1,2) p0]
  have z0: "zeroed (fst (snd (tval ?h)))" "zeroed (snd (snd (tval ?h)))"
    unfolding zeroed_def using H(3-6) by simp_all
  note R = probe_records_ok[where out=True, OF P W] probe_records_ok[where out=False, OF P A(2)]
  have tag: "center_decision P s = (if fst ?x then Inl True else if fst ?y then Inl False
      else Inr (computed_ending b P s))"
    by (simp only: center_decision_def A(1) Q(1) P(4)[symmetric])
  show "center_ok P s ws (tval z)"
    unfolding z_def rdeep_candidate_def center_ok_def center_answer_def
    by (cases "fst ?x"; cases "fst ?y";
      simp only: tick_simps if_True if_False tag fst_conv snd_conv R H(1,2) Z z0 A(2,3) Q(2,3); simp)
  have PN: "P \<subseteq> {..<N}" using P(1) region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have len: "length Ps \<le> T" using card_le_vol[OF PN] distinct_card[OF dis] Ps(2) P(4) by simp
  have th: "ttime ?h \<le> 68 * length Ps + 131 * length ?p + 131 * length ?q + 283"
    by (rule H(7); assumption)
  have cost: "ttime ?u + ttime ?v + ttime ?h + 3 \<le> candidate_cost * (T+1)"
  proof -
    have "ttime ?u + ttime ?v + ttime ?h + 3 \<le>
      ((SC+6)*(T+1)+2) + ((SC+6)*(T+1)+2) + (68*T+131*T+131*T+283) + 3"
      by (intro add_mono A(4) Q(4) order.trans[OF th] mult_le_mono2 len X(3) Y(3) order_refl)
    also have "\<dots> = 2*(SC*(T+1)) + 342*T + 302" by (simp add: algebra_simps)
    also have "\<dots> \<le> candidate_cost * (T+1)" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  show "ttime z \<le> candidate_cost * (T+1)"
    unfolding z_def rdeep_candidate_def
    using cost by (cases "fst ?x"; cases "fst ?y"; simp only: tick_simps if_True if_False; linarith)
qed

lemma rdeep_candidate_mag:
  assumes P: "P \<subseteq> V" "s \<in> P" "marked ua = P" "T = G.vol P"
    and Ps: "set Ps = P" and W: "ws_ok ws"
    and C: "bconst B" "Full.probe_const B" "wmag B ws" "ep ws + 2 \<le> B"
    and Z: "mag pa \<le> B" "mag qa \<le> B"
  defines "z \<equiv> rdeep_candidate Ps T s ua pa qa ws"
  shows "tmag z \<le> B" "mag (tval z) \<le> B"
proof -
  let ?u = "Full.rdeep_probe True D T s ua ws"
  let ?x = "tval ?u"
  let ?w = "snd (snd ?x)"
  let ?v = "Full.rdeep_probe False D T s ua ?w"
  let ?y = "tval ?v"
  let ?p = "fst (snd ?x)" and ?q = "fst (snd ?y)"
  note A = Full.rdeep_probe_spec[where out=True and delta=D, OF refl P W]
  note X = Full.rdeep_probe_records[where out=True and delta=D, OF P W]
  note Y = Full.rdeep_probe_records[where out=False and delta=D, OF P A(2)]
  have stamps: "Suc (ep ws) \<le> B" "Suc (ep ?w) \<le> B" using C(4) A(3) by simp_all
  note M = Full.rdeep_probe_mag[where out=True and delta=D, OF refl P W C(2,3) stamps(1)]
  have wm: "mag ?w \<le> B" by (intro mag_snd_le M(2))
  have w: "wmag B ?w" using wm by (cases ?w) (simp add: wmag_def)
  note Q = Full.rdeep_probe_mag[where out=False and delta=D, OF refl P A(2) C(2) w stamps(2)]
  have pm: "mag ?p \<le> B" "mag ?q \<le> B" "mag (snd (snd ?y)) \<le> B"
    by (intro mag_fst_le mag_snd_le M(2) Q(2))+
  have tb: "T \<le> B" by (rule Full.deep_probe_fits(1)[where delta=D, OF C(2) refl P(1,4)])
  have vx: "\<forall>v\<in>set Ps. v < N" using Ps P(1) region by blast
  note H = rdeep_ending_mag[OF C(1) order.trans[OF X(3) tb] order.trans[OF X(4) tb] pm(1)
      order.trans[OF Y(3) tb] order.trans[OF Y(4) tb] pm(2) vx Z tb]
  have vs: "mag Ps \<le> B" using vx bconst_facts(3)[OF C(1)] unfolding mag_nat_list_le by (blast intro: order.trans less_imp_le)
  have nd: "mag (RNode Ps [] 1 0 [] 0 0) \<le> B" using vs C(4) by simp
  have big: "mag (4*D) \<le> B" using D_upper bconst_facts(4)[OF C(1)] unfolding mag_nat_def by linarith
  have f: "mag True \<le> B" "mag False \<le> B" "mag ([]::helem list) \<le> B" by simp_all
  show "tmag z \<le> B" "mag (tval z) \<le> B"
    unfolding z_def rdeep_candidate_def
    apply (cases "fst ?x"; cases "fst ?y"; simp only: tick_simps tmag_simps if_True if_False;
      intro max.boundedI pair_magI big f nd Z H wm pm M(1) Q(1))
    by (cases "fst ?x"; cases "fst ?y"; simp only: tick_simps if_True if_False;
      intro pair_magI f nd Z H(2) wm pm)
qed

end

text \<open>Link the machine decision to the branch taken by a restart.
  The residual division names a center in a subset of the remaining
  vertices. Both searches use the marks of the full parent.\<close>

locale candidate_attempt =
  candidate_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm +
  deep_attempt_context V mass L N st to eid cst E c D d arrange b P e
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm P e
begin

lemma candidate_in_attempt:
  assumes cs: "attempt_centers_ok cs"
    and div: "computed_division P (2^e) (attempt_region cs) = Inl (Z,s)"
    and marks: "marked ua = P" "T = G.vol P"
    and Ps: "sorted_wrt (<) Ps" "set Ps = P" and W: "ws_ok ws"
    and zeros: "zeroed pa" "zeroed qa"
  defines "z \<equiv> tval (rdeep_candidate Ps T s ua pa qa ws)"
  shows "deep_attempt cs = (case center_answer z of
      Inl out \<Rightarrow> Inl (Z,s,out) | Inr nd \<Rightarrow> Inr (Inl nd))"
    "center_ok P s ws z"
proof -
  have A: "attempt_region cs \<subseteq> P" by (rule attempt_region_sub[OF cs])
  have s: "s \<in> P"
    using computed_division_post[where depth_bits="2^e", OF P(1,3) A] A
    by (simp only: div sum.case prod.case; blast)
  show ok: "center_ok P s ws z" unfolding z_def
    by (rule rdeep_candidate_spec(1)[OF P(1) s marks Ps W zeros])
  have ans: "center_answer z = center_decision P s" using ok unfolding center_ok_def by blast
  show "deep_attempt cs = (case center_answer z of
      Inl out \<Rightarrow> Inl (Z,s,out) | Inr nd \<Rightarrow> Inr (Inl nd))"
    unfolding ans center_decision_def deep_attempt_def Let_def
    by (auto simp: div split: if_splits)
qed

end

context band_word_ram
begin

lemma candidate_at:
  assumes "2 \<le> d" "d \<le> 4*N"
  shows "candidate_ram V ms bL N st to eid cl edges c (d div 32) d (\<lambda>_ h. h) bb r k w lt btab Tm"
  by (rule candidate_ram.intro[OF deep_ram_at[OF assms order_refl] deep_center_at[OF assms]]) simp

lemma candidate_constants:
  assumes d: "2 \<le> d" "d \<le> 4*N" and C: "BC B"
  shows "band_ram.bconst bL N to cl (d div 32) d bb r k w Tm (4*B)"
    "band_ram.probe_const N to cl (4*(d div 32)) r k w Tm (4*B)"
proof -
  show "band_ram.bconst bL N to cl (d div 32) d bb r k w Tm (4*B)"
    by (rule deep_grid_const[OF d C])
  interpret A: candidate_ram V ms bL N st to eid cl edges c "d div 32" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule candidate_at[OF d])
  have lift: "x \<le> 2*B \<Longrightarrow> x \<le> 4*B" for x :: nat by linarith
  show "A.Full.probe_const (4*B)" using deep_center_const[OF d C]
    unfolding A.Full.probe_const_def by (blast intro: lift)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name candidate_ram.rdeep_candidate};
  val _ = if null (Thm_Deps.all_oracles @{thms candidate_ram.rdeep_candidate_spec
      candidate_ram.rdeep_candidate_mag candidate_ram.records_after_filter candidate_attempt.candidate_in_attempt
      band_word_ram.candidate_at band_word_ram.candidate_constants})
    then () else error "Unexpected oracle in the candidate test";
\<close>

end
