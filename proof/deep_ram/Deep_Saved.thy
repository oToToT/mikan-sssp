section \<open>What the four indices of a saved center represent\<close>
theory Deep_Saved
  imports Deep_Visit Deep_Candidate Deep_Wide_Reads
begin

text \<open>For a cut, the first prefix is removed from the active set.
  The second is the padded child, and the difference of the last two
  prefixes is the band for the merge. The direction determines whether
  that child is on the left or the right.\<close>

fun wide_side where
  "wide_side A thickness None = Side_More"
| "wide_side A thickness (Some (h,r,out,p)) =
     Side_Light (A - after_wide_cut A (Some (h,r,out,p)))
       (if out then low_pad A h r out p else high_pad A h r out p)
       (band thickness h r A)"

context settled_balls
begin

lemma wide_side_prefixes:
  assumes A: "A \<subseteq> U" and radii: "x \<le> y" "y \<le> 2*D" "x+w \<le> 2*D"
    and eq: "\<And>r. r \<le> 2*D \<Longrightarrow> prefix_ball active r = A \<inter> ball r"
  shows "Side_Light (prefix_ball active x) (prefix_ball active y) (prefix_band active x w) =
    wide_side A w (Some (height, level x, outward, y-x))"
proof -
  have x: "x \<le> 2*D" "x-w \<le> 2*D" using radii by linarith+
  have peel: "prefix_band active x w = band w height (level x) A"
  proof -
    have "prefix_band active x w = A \<inter> band w height (level x) U"
      unfolding prefix_band_def eq[OF radii(3)] eq[OF x(2)] band_level[OF radii(3), symmetric]
      by auto
    then show ?thesis using A by (auto simp: band_def)
  qed
  note children = wide_ball_children[OF A radii(1,2)]
  show ?thesis using children unfolding eq[OF x(1)] eq[OF radii(2)] peel
    by (cases outward; simp; blast)
qed

end

context candidate_attempt
begin

abbreviation "wide_count \<equiv> wide_blocks L B.bG e"
abbreviation "wide_den \<equiv> 4*B.bG*wide_count"
abbreviation "wide_peel \<equiv> D div (4*wide_count)"

abbreviation "saved_visit ps a \<equiv> rreader.rwide_visit mass (rebased (6*D) ps)
   btab L (G.vol P) B.bG wide_count D wide_den wide_peel a (2^(2^e))"

lemma saved_reader:
  "rreader btab (G.vol P)"
  by unfold_locales (rule btab, use G.vol_mono[OF P(1) subset_refl] Tm in linarith)

lemma saved_visit:
  assumes ok: "records_ok out P s ps" and s: "s \<in> P" and A: "marked a \<subseteq> P"
    and cap: "4 * G.vol (oriented_ball E c P s out (7*D)) \<le> G.vol P"
  defines "z \<equiv> tval (saved_visit ps a)"
  shows "rabs (fst z) (snd z) = wide_side (marked a) wide_peel
    (settled_balls.selected_wide_cut E c P s out (4*D) mass L B.bG e D (marked a))"
proof -
  let ?A = "marked a" and ?act = "live_records a ps"
  let ?kept = "live_records a (rebased (6*D) ps)"
  let ?T = "G.vol P" and ?G = "B.bG" and ?rad = "wide_radius D wide_den"
  interpret S: settled_balls E c P s out "4*D" mass "ending_points out P s"
    by (rule Full.region_points(1)[OF P(1) s])
  interpret R: rreader mass "rebased (6*D) ps" btab L ?T ?G wide_count D wide_den wide_peel
    by (rule saved_reader)
  interpret F: rreader mass ?kept btab L ?T ?G wide_count D wide_den wide_peel
    by (rule saved_reader)
  let ?m = "\<lambda>r. G.vol (?A \<inter> S.ball r)"
  have sub: "set (map snd ps) \<subseteq> P" and wt: "vol_pts mass ps \<le> ?T"
    using ok unfolding records_ok_def by blast+
  have act: "?act = filter (\<lambda>p. snd p \<in> ?A) ps"
    unfolding live_records_def by (rule filter_cong[OF refl]) (use sub P(1) region in \<open>auto simp: marked_def\<close>)
  have ball: "prefix_ball ?act r = ?A \<inter> S.ball r" if r: "r \<le> 2*(4*D)" for r
    unfolding act by (subst records_after_filter(1)[OF ok, where A="?A"])
      (use r in simp, simp only: S.prefix_facts(1)[OF r])
  have agree: "prefix_weight mass ?act r = ?m r" if r: "r \<le> 7*D" for r
    unfolding act by (subst records_after_filter(2)[OF ok, where A="?A"])
      (use r in simp, subst S.prefix_facts(1), use r in simp, rule refl)
  have total: "vol_pts mass ?act \<le> ?T" by (rule order_trans[OF live_records_bounds(2) wt])
  have small: "4 * ?m (7*D) \<le> ?T"
    by (rule order_trans[OF mult_le_mono2[OF G.vol_mono[OF Int_lower2 _]] cap])
       (rule subset_trans[OF S.ball_sub P(1)])
  have pos: "0 < ?T" using G.vol_pos[OF P(1,2)] by simp
  note visit = F.rwide_select_original[where m="?m" and e=e, OF live_records_rebased total refl refl refl
    B.params_pos(6,1) pos _ small]
  let ?skip = "2^(2^e) * ?m (6*D) \<le> ?T"
  let ?read = "tval (F.rwide_select (2^(2^e)))"
  have zero: "(?read = RMore) = ?skip" by (rule visit(1)) (rule agree, assumption)
  have answer: "z = (?kept,?read)" unfolding z_def R.rwide_visit_value by simp
  show ?thesis
  proof (cases ?skip)
    case True
    then have stop: "?read = RMore" unfolding zero .
    have cut: "S.selected_wide_cut L ?G e D ?A = None"
      unfolding S.selected_wide_cut_def by (simp only: True[unfolded G.vol_def] if_True)
    show ?thesis unfolding cut answer stop by (simp add: rabs_def)
  next
    case False
    have hit: "?read \<noteq> RMore" unfolding zero by (rule False)
    obtain i where pick: "choose_wide L ?T ?G (\<lambda>j. ?m (?rad j)) e = Some i"
      and i: "?G \<le> i" "i+?G \<le> wide_den"
      and side: "rabs ?act ?read = Side_Light (prefix_ball ?act (?rad i))
           (prefix_ball ?act (?rad (Suc i))) (prefix_band ?act (?rad i) wide_peel)"
      using visit(2)[OF _ hit] agree by blast
    have last: "?rad wide_den = 7*D" using B.params_pos(1) by (simp add: wide_radius_def wide_blocks_def)
    have hi: "?rad (Suc i) \<le> 7*D"
      by (rule order_trans[OF wide_radius_mono last[THEN eq_refl]]) (use i B.params_pos(1) in arith)
    have low: "?rad i \<le> ?rad (Suc i)" by (rule wide_radius_mono) simp
    have range: "?rad (Suc i) \<le> 2*(4*D)" "?rad i + wide_peel \<le> 2*(4*D)"
      using hi low div_le_dividend[of D "4*wide_count"] by linarith+
    have cut: "S.selected_wide_cut L ?G e D ?A =
      Some (S.height,S.level (?rad i),out,?rad (Suc i) - ?rad i)"
      unfolding S.selected_wide_cut_def Let_def
      by (simp only: False[unfolded G.vol_def] if_False pick[unfolded G.vol_def] option.sel)
    have abs: "rabs ?kept = rabs ?act" by (rule ext) (simp only: live_records_rebased rabs_rebased)
    show ?thesis unfolding cut answer fst_conv snd_conv abs side
      by (rule S.wide_side_prefixes[OF A low range]) (rule ball, assumption)
  qed
qed

lemma saved_bounds:
  assumes ok: "records_ok out P s ps" and C: "bconst B"
    and large: "6 \<le> b" "e = deep_exponent b"
  shows "rreader.rconst mass (rebased (6*D) ps) (G.vol P) B.bG wide_count D wide_peel B"
    "8*(G.vol P+1) \<le> B" "G.vol P \<le> Tm"
proof -
  interpret R: rreader mass "rebased (6*D) ps" btab L "G.vol P" B.bG wide_count D wide_den wide_peel
    by (rule saved_reader)
  show t: "G.vol P \<le> Tm" using G.vol_mono[OF P(1) subset_refl] Tm by linarith
  have pos: "0 < G.vol P" using G.vol_pos[OF P(1,2)] by simp
  note num = wide_reader_bounds[OF C large(1) pos t, folded large(2)]
  show "8*(G.vol P+1) \<le> B" by (rule num(5))
  have size: "length ps \<le> G.vol P" "vol_pts mass ps \<le> G.vol P"
    using ok unfolding records_ok_def by blast+
  have small: "G.vol P \<le> B" by (rule order_trans[OF _ num(5)]) simp
  show "R.rconst B" unfolding R.rconst_def rebased_vol rebased_len
    by (intro conjI num(2-4) small order_trans[OF size(1) small] order_trans[OF size(2) small])
qed

lemma saved_retry_budget:
  "2 * attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (length cs) * real (125 * G.vol P + 153)) []
    \<le> real ((2::nat)^(2^e)) * (real ((2::nat)^(2^e))-1) * real (125 * G.vol P + 153)"
  using restart_scan_allowance[where k="2^(2^e)" and attempt=deep_attempt and cs="[]"
    and B="real (125 * G.vol P + 153)"] by simp

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.saved_visit candidate_attempt.saved_bounds
      candidate_attempt.saved_retry_budget})
  then () else error "Unexpected oracle in saved center correctness"
\<close>

end
