section \<open>Recovering the thin node from two full searches\<close>
theory Thin_Records
  imports Heavy_W "Mikan_Batch_Grids.Thin_Grid" "Mikan_Batch_Gridreader.Capped_Reader_W"
begin

hide_const (open) Correctness.cost

text \<open>For a single centre the records come directly from the ball
  search. For a set of centres the artificial source is removed first.
  The order of records at the same distance is immaterial.\<close>

context band_csr
begin

lemma thin_from_seed:
  assumes U: "U \<subseteq> V"
    and tr: "seed_trace n ua U read_mass limit D (set_ball U S out) G.vol bud ps"
    and full: "G.vol U \<le> bud"
  shows "thin_trace U S out (live_records ua ps)"
proof -
  have q: "G.vol (set_ball U S out i) \<le> bud" for i
    by (rule order_trans[OF G.vol_mono[OF seeded_balls.ball_sub U] full])
  show ?thesis using tr unfolding thin_trace_def seed_trace_def by (blast intro: q)
qed

lemma thin_from_local:
  fixes inc :: "int option"
  assumes U: "U \<subseteq> V" and s: "s \<in> U"
    and post: "bsearch.ball_post N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s (int (2*D)) bud ps inc"
    and lay: "\<forall>z. inc = Some z \<longrightarrow> bud < bsearch.layer_volume N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s z"
    and sub: "set (map snd ps) \<subseteq> U" and full: "G.vol U \<le> bud"
  shows "thin_trace U {s} out ps"
proof -
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF U s])
  have d: "distinct (map snd ps)" using post unfolding Q.Q.ball_post_def by blast
  have none: "Q.cutoff bud = None" by (rule Q.budget_at_cap) (use full in \<open>simp add: G.vol_def\<close>)
  have agree: "\<forall>R\<ge>0. inc_le inc R \<longleftrightarrow> inc_le (Q.cutoff bud) R"
    using Q.Q.inc_agree[OF post lay Q.budget_post(2) Q.cutoff_layer] by blast
  show ?thesis unfolding thin_trace_def
  proof (intro conjI d sub allI impI)
    fix i assume i: "i \<le> 2*D"
    have ok: "\<not>inc_le inc (int i)" using agree none by (simp add: inc_le_def)
    show "prefix_ball ps i = set_ball U {s} out i"
      using Q.completed_prefix[OF post i ok] by (simp add: prefix_ball_def seeded_balls.ball_def)
  qed
qed

lemma thin_weights:
  assumes trace: "thin_trace U S out ps" and r: "j \<le> 2*D"
  shows "prefix_weight mass ps j = G.vol (set_ball U S out j)"
proof -
  have d: "distinct (map snd ps)" and ids: "prefix_ball ps j = set_ball U S out j"
    using trace r unfolding thin_trace_def by blast+
  show ?thesis unfolding prefix_weight_def G.vol_def
    by (rule complete_prefix_count(2)[OF d ids[unfolded prefix_ball_def]])
qed

end

context thin_grid
begin

text \<open>The two passes in @{const gpick} search blocks and then the
  middle half of the chosen block. Each failed test advances the cursor
  by at least one record. The time bound therefore depends on the trace
  length, even when there are many more shells than vertices.\<close>

abbreviation "record_pick T ps \<equiv> gpick mass ps D width blocks B.hS T"

lemma shell_grid: "hvr D B.hS = B.hvrad" by (rule ext) (simp add: hvr_def B.hvrad_def)

lemma record_pick_spec: "tval (record_pick T ps) = thin_pick T (\<lambda>i. prefix_weight mass ps (B.hvrad i))" "ttime (record_pick T ps) \<le> 92 * length ps + 110"
proof -
  let ?r1 = "\<lambda>i. B.hvrad (4*width*i)"
  have m1: "?r1 i \<le> ?r1 (Suc i)" for i by (rule B.hvrad_mono) simp
  have m2: "B.hvrad i \<le> B.hvrad (Suc i)" for i by (rule B.hvrad_mono) simp
  obtain p0 s0 where c0: "tval (adv mass ps (B.hvrad 0) (0, 0)) = (p0, s0)" by (metis prod.exhaust)
  have ps0: "p0 = cnt ps (?r1 0)" "s0 = prefix_weight mass ps (?r1 0)" using adv0(1)[of mass ps "B.hvrad 0"] c0 by simp_all
  have t0: "ttime (adv mass ps (B.hvrad 0) (0, 0)) \<le> 6 * length ps + 3"
    using adv0(2)[of mass ps "B.hvrad 0"] cnt_le[of ps "B.hvrad 0"] by linarith
  note G1 = gpass_spec[where \<rho> = ?r1 and a = 0 and e = blocks and \<theta> = "T div blocks", OF m1 le0 ps0]
  let ?f1 = "List.find (\<lambda>i. prefix_weight mass ps (?r1 (Suc i)) - prefix_weight mass ps (?r1 i) \<le> T div blocks) [0..<blocks]"
  let ?g1 = "gpass mass ps ?r1 (T div blocks) blocks (0, p0, s0, None)"
  have "tval (record_pick T ps) = thin_pick T (\<lambda>i. prefix_weight mass ps (B.hvrad i)) \<and> ttime (record_pick T ps) \<le> 92 * length ps + 110"
  proof (cases ?f1)
    case None
    have v: "tval (record_pick T ps) = 0" and t: "ttime (record_pick T ps) = ttime (adv mass ps (B.hvrad 0) (0, 0)) + ttime ?g1 + 3"
      using G1(1) None by (simp_all add: gpick_def gab_def shell_grid c0)
    have "thin_pick T (\<lambda>i. prefix_weight mass ps (B.hvrad i)) = 0" using None by (simp add: thin_pick_def)
    then show ?thesis using v t t0 G1(2) by simp
  next
    case (Some k0)
    have k0: "k0 < blocks" using Some by (auto simp: find_Some_iff)
    obtain p1 s1 where c1: "tval (adv mass ps (B.hvrad (4*width*k0+width)) (0, 0)) = (p1, s1)" by (metis prod.exhaust)
    have ps1: "p1 = cnt ps (B.hvrad (4*width*k0+width))" "s1 = prefix_weight mass ps (B.hvrad (4*width*k0+width))"
      using adv0(1)[of mass ps "B.hvrad (4*width*k0+width)"] c1 by simp_all
    have t1: "ttime (adv mass ps (B.hvrad (4*width*k0+width)) (0, 0)) \<le> 6 * length ps + 3"
      using adv0(2)[of mass ps "B.hvrad (4*width*k0+width)"] cnt_le[of ps "B.hvrad (4*width*k0+width)"] by linarith
    have ae: "4*width*k0+width \<le> 4*width*k0+3*width" by simp
    note G2 = gpass_spec[where \<rho> = B.hvrad and \<theta> = "T div blocks div (2*width)", OF m2 ae ps1]
    let ?g2 = "gpass mass ps B.hvrad (T div blocks div (2*width)) (4*width*k0+3*width) (4*width*k0+width, p1, s1, None)"
    let ?f2 = "List.find (\<lambda>i. prefix_weight mass ps (B.hvrad (Suc i)) - prefix_weight mass ps (B.hvrad i)
        \<le> T div blocks div (2*width)) [4*width*k0+width..<4*width*k0+3*width]"
    have v: "tval (record_pick T ps) = (case ?f2 of None \<Rightarrow> 0 | Some j \<Rightarrow> j)"
      and t: "ttime (record_pick T ps) = ttime (adv mass ps (B.hvrad 0) (0, 0)) + ttime ?g1 +
         (ttime (adv mass ps (B.hvrad (4*width*k0+width)) (0, 0)) + ttime ?g2 + 7)"
      using G1(1) G2(1) Some by (simp_all add: gpick_def gab_def shell_grid c0 c1)
    have "thin_pick T (\<lambda>i. prefix_weight mass ps (B.hvrad i)) = (case ?f2 of None \<Rightarrow> 0 | Some j \<Rightarrow> j)"
      using Some by (simp add: thin_pick_def)
    then show ?thesis using v t t0 t1 G1(2) G2(2) by simp
  qed
  then show "tval (record_pick T ps) = thin_pick T (\<lambda>i. prefix_weight mass ps (B.hvrad i))" "ttime (record_pick T ps) \<le> 92 * length ps + 110" by blast+
qed

lemma thin_pick_on_prefix:
  assumes same: "\<And>j. j \<le> B.hS \<Longrightarrow> u j = v j"
  shows "thin_pick T u = thin_pick T v"
proof -
  have f1: "List.find (\<lambda>k. u (4*width*Suc k) - u (4*width*k) \<le> T div blocks) [0..<blocks] =
      List.find (\<lambda>k. v (4*width*Suc k) - v (4*width*k) \<le> T div blocks) [0..<blocks]"
  proof (rule find_cong[OF refl])
    fix k assume "k \<in> set [0..<blocks]"
    then have k: "k < blocks" by simp
    have top: "4*width*Suc k \<le> B.hS" unfolding length by (rule mult_le_mono2) (use k in simp)
    have low: "4*width*k \<le> B.hS" using top by simp
    show "(u (4*width*Suc k) - u (4*width*k) \<le> T div blocks) = (v (4*width*Suc k) - v (4*width*k) \<le> T div blocks)"
      using same[OF top] same[OF low] by simp
  qed
  show ?thesis
  proof (cases "List.find (\<lambda>k. v (4*width*Suc k) - v (4*width*k) \<le> T div blocks) [0..<blocks]")
    case None then show ?thesis using f1 by (simp add: thin_pick_def)
  next
    case (Some k)
    have k: "k < blocks" using Some by (auto simp: find_Some_iff)
    have top: "4*width*Suc k \<le> B.hS" unfolding length by (rule mult_le_mono2) (use k in simp)
    have f2: "List.find (\<lambda>j. u (Suc j) - u j \<le> T div blocks div (2*width)) [4*width*k+width..<4*width*k+3*width] =
        List.find (\<lambda>j. v (Suc j) - v j \<le> T div blocks div (2*width)) [4*width*k+width..<4*width*k+3*width]"
    proof (rule find_cong[OF refl])
      fix j assume "j \<in> set [4*width*k+width..<4*width*k+3*width]"
      then have j: "Suc j \<le> B.hS" "j \<le> B.hS" using top by simp_all
      show "(u (Suc j) - u j \<le> T div blocks div (2*width)) = (v (Suc j) - v j \<le> T div blocks div (2*width))"
        using same[OF j(1)] same[OF j(2)] by simp
    qed
    show ?thesis using f1 f2 Some by (simp add: thin_pick_def)
  qed
qed

lemma record_index:
  assumes tr: "thin_trace U S out ps"
  shows "tval (record_pick (G.vol U) ps) = thin_index U S out"
  unfolding record_pick_spec(1) thin_index_def
  by (rule thin_pick_on_prefix, rule thin_weights[OF tr B.hvrad_le], assumption)

lemma thin_limits:
  assumes U: "U \<subseteq> V"
  shows "inner_rad U S out \<le> 2*D" "outer_rad U S out \<le> 2*D" "inner_rad U S out+peel \<le> 2*D"
proof -
  interpret A: seeded_balls E c U S out D .
  let ?s = "\<lambda>j. G.vol (A.ball (B.hvrad j))"
  have mono: "?s j \<le> ?s (Suc j)" for j
    by (rule G.vol_mono[OF A.ball_mono[OF B.hvrad_mono]]) (use A.ball_sub U in auto)
  have top: "?s B.hS \<le> G.vol U" by (rule G.vol_mono[OF A.ball_sub U])
  obtain k where k: "k < blocks" "thin_index U S out < 4*width*k+3*width"
    using thin_pick_found[OF top mono] unfolding thin_index_def by blast
  have "4*width*Suc k \<le> B.hS" unfolding length by (rule mult_le_mono2) (use k in simp)
  then have cap: "thin_index U S out + width \<le> B.hS" using k(2) by simp
  show "inner_rad U S out \<le> 2*D" "outer_rad U S out \<le> 2*D" by (rule B.hvrad_le, use cap wp in arith)+
  show "inner_rad U S out+peel \<le> 2*D" by (rule order_trans[OF peel_step B.hvrad_le[OF cap]])
qed

text \<open>The record search chooses a cut using the heavy block count.
  A local division can require a smaller band around this cut. All
  records needed by the smaller band already occur before the cap.
  The division supplies the final round limits for this layout.\<close>

definition thin_at where
  "thin_at radius P S = deep_band_node P (thin_plan P S) B.ht radius (128*B.hS) (512*blocks)"

lemma thin_at_end: "thin_at peel P S = thin_node P S"
  by (simp only: thin_at_def thin_node_def)

context fixes radius :: nat assumes narrow: "radius \<le> peel"
begin

lemma thin_slices:
  assumes U: "U \<subseteq> V" and trace: "thin_trace U S out ps"
  shows "prefix_ball ps (inner_rad U S out) = inner_ball U S out"
    "prefix_ball ps (outer_rad U S out) = outer_ball U S out"
    "prefix_band ps (inner_rad U S out) radius = band radius (set_height U S out) (threshold_at U S out) U"
proof -
  interpret Q: seeded_balls E c U S out D .
  have ball: "prefix_ball ps j = Q.ball j" if "j \<le> 2*D" for j using trace that unfolding thin_trace_def by blast
  note r = thin_limits[where S=S and out=out, OF U]
  show "prefix_ball ps (inner_rad U S out) = inner_ball U S out" by (rule ball[OF r(1)])
  show "prefix_ball ps (outer_rad U S out) = outer_ball U S out" by (rule ball[OF r(2)])
  have hi: "inner_rad U S out + radius \<le> 2*D" using narrow r(3) by arith
  have lo: "inner_rad U S out - radius \<le> 2*D" using r(1) by arith
  show "prefix_band ps (inner_rad U S out) radius = band radius (set_height U S out) (threshold_at U S out) U"
    unfolding prefix_band_def ball[OF hi] ball[OF lo] by (rule Q.band_level[OF hi])
qed

lemma thin_pieces:
  assumes U: "U \<subseteq> V"
  shows "tagged_pieces radius (deep_exact U (thin_plan U S)) =
      [(Some 0,inner_ball U S True - inner_ball U S False),
       (None,inner_ball U S True \<inter> band radius (set_height U S False) (threshold_at U S False) U),
       (Some 1,inner_ball U S True \<inter> inner_ball U S False),
       (None,band radius (set_height U S True) (threshold_at U S True) U),
       (Some 2,U - inner_ball U S True)]"
proof -
  interpret O: seeded_balls E c U S True D .
  interpret I: seeded_balls E c U S False D .
  let ?O = "inner_ball U S True" and ?I = "inner_ball U S False"
  let ?op = "threshold_at U S True" and ?ip = "threshold_at U S False"
  have oc: "{v\<in>U. O.height v \<le> ?op} = ?O" "{v\<in>U. ?op < O.height v} = U-?O"
    using O.core_level[OF thin_limits(1)[where S=S and out=True, OF U]] by simp_all
  have sub: "?O \<subseteq> U" by (rule O.ball_sub)
  have ic: "{v\<in>?O. I.height v \<le> ?ip} = ?O - ?I" "{v\<in>?O. ?ip < I.height v} = ?O \<inter> ?I"
    using I.core_level[OF thin_limits(1)[where S=S and out=False, OF U]] sub by auto
  have first: "(?O - ?I) \<union> (?O \<inter> ?I) = ?O" by blast
  have last: "?O \<union> (U - ?O) = U" using sub by blast
  have band: "band radius I.height ?ip ?O = ?O \<inter> band radius I.height ?ip U"
    using sub unfolding band_def by auto
  show ?thesis unfolding thin_plan_def deep_exact.simps oc ic
    by (simp add: first last band Un_absorb1[OF sub] Un_absorb2[OF sub])
qed

abbreviation "thin_pos ps pa \<equiv> posw ps (length ps) pa"
abbreviation "low_cursor ps i \<equiv> if radius \<le> B.hvrad i then cnt ps (B.hvrad i - radius) else 0"

lemma position_sets:
  assumes U: "U \<subseteq> V" and tr: "thin_trace U S out ps"
    and z: "length pa = N" "\<forall>v<N. pa!v = 0"
  defines "i \<equiv> thin_index U S out"
  shows "\<And>v. v \<in> U \<Longrightarrow> inpos (thin_pos ps pa) (cnt ps (B.hvrad i)) v \<longleftrightarrow> v \<in> inner_ball U S out"
    "\<And>v. v \<in> U \<Longrightarrow> inpos (thin_pos ps pa) (cnt ps (B.hvrad (Suc i))) v \<longleftrightarrow> v \<in> outer_ball U S out"
    "\<And>v. v \<in> U \<Longrightarrow> (inpos (thin_pos ps pa) (cnt ps (B.hvrad i + radius)) v \<and>
       \<not>inpos (thin_pos ps pa) (low_cursor ps i) v) \<longleftrightarrow> v \<in> band radius (set_height U S out) (threshold_at U S out) U"
    "posc ps (length ps) (thin_pos ps pa) = pa"
proof -
  have dis: "distinct (map snd ps)" and sub: "set (map snd ps) \<subseteq> U" using tr unfolding thin_trace_def by blast+
  have n: "\<forall>v\<in>set (map snd ps). v < length pa" and zeros: "\<forall>v<length pa. pa!v=0"
    using z U region sub by (force, simp)
  note clear = posc_clears[OF dis n zeros]
  show "posc ps (length ps) (thin_pos ps pa) = pa" by (rule nth_equalityI) (use clear zeros in auto)
  fix v assume v: "v \<in> U"
  have fit: "v < length pa" using v U region z(1) by auto
  have at: "inpos (thin_pos ps pa) (cnt ps r) v \<longleftrightarrow> v \<in> prefix_ball ps r" for r
    by (simp add: posw_full(2)[OF dis n zeros fit] prefix_ball_cnt)
  note slices = thin_slices[OF U tr]
  show "inpos (thin_pos ps pa) (cnt ps (B.hvrad i)) v \<longleftrightarrow> v \<in> inner_ball U S out"
    "inpos (thin_pos ps pa) (cnt ps (B.hvrad (Suc i))) v \<longleftrightarrow> v \<in> outer_ball U S out"
    unfolding i_def at slices by simp_all
  have empty: "\<not>inpos (thin_pos ps pa) 0 v" by (auto simp: inpos_def)
  show "(inpos (thin_pos ps pa) (cnt ps (B.hvrad i + radius)) v \<and>
       \<not>inpos (thin_pos ps pa) (low_cursor ps i) v) \<longleftrightarrow> v \<in> band radius (set_height U S out) (threshold_at U S out) U"
    unfolding i_def slices(3)[symmetric] by (simp add: at empty prefix_band_def)
qed

text \<open>The same seven filters produce the three recursive requests
  and the five ordered pieces. The third child and the final piece use
  the same predicate. Clearing the position arrays restores the input.\<close>

abbreviation "record_node Ps T ps qs pa qa \<equiv> ghsets mass Ps D d width blocks B.hS radius T ps qs pa qa"

theorem record_node_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and big: "\<And>ori. G.vol P \<le> 8 * G.vol (set_ball P S ori D)"
    and tr: "thin_trace P S True ps" "thin_trace P S False qs"
    and pa: "length pa = N" "\<forall>v<N. pa!v = 0" and qa: "length qa = N" "\<forall>v<N. qa!v = 0"
  defines "x \<equiv> record_node Ps (G.vol P) ps qs pa qa"
  shows "nabs (fst (tval x)) = thin_at radius P S" "nsorted (fst (tval x))"
    "snd (tval x) = (pa,qa)"
    "ttime x \<le> 68 * length Ps + 124 * length ps + 124 * length qs + 280"
proof -
  let ?iv = "thin_index P S True" and ?jv = "thin_index P S False"
  let ?oc = "inner_ball P S True" and ?op = "outer_ball P S True"
  let ?ic = "inner_ball P S False" and ?ip = "outer_ball P S False"
  let ?bp = "band radius (set_height P S True) (threshold_at P S True) P"
  let ?bq = "band radius (set_height P S False) (threshold_at P S False) P"
  let ?pa1 = "thin_pos ps pa" and ?qa1 = "thin_pos qs qa"
  let ?nl = "low_cursor ps ?iv" and ?ml = "low_cursor qs ?jv"
  note A = position_sets[OF P tr(1) pa] and B = position_sets[OF P tr(2) qa]
  note m_oc = A(1) and m_op = A(2) and m_bp = A(3)
  note m_ic = B(1) and m_ip = B(2) and m_bq = B(3)
  have ss: "?oc \<subseteq> P" "?op \<subseteq> P" "?ic \<subseteq> P" "?ip \<subseteq> P" "?bp \<subseteq> P"
    by (rule seeded_balls.ball_sub)+ (auto simp: band_def)
  have fs: "set (filter f Ps) = {v \<in> P. f v}" for f using Ps(2) by auto
  let ?k1 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad (Suc ?iv))) v \<and> \<not> inpos ?qa1 (cnt qs (B.hvrad ?jv)) v) Ps"
  let ?k2 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad (Suc ?iv))) v \<and> inpos ?qa1 (cnt qs (B.hvrad (Suc ?jv))) v) Ps"
  let ?k3 = "filter (\<lambda>v. \<not> inpos ?pa1 (cnt ps (B.hvrad ?iv)) v) Ps"
  let ?o1 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad ?iv)) v \<and> \<not> inpos ?qa1 (cnt qs (B.hvrad ?jv)) v) Ps"
  let ?o2 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad ?iv)) v \<and> inpos ?qa1 (cnt qs (B.hvrad ?jv + radius)) v \<and> \<not> inpos ?qa1 ?ml v) Ps"
  let ?o3 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad ?iv)) v \<and> inpos ?qa1 (cnt qs (B.hvrad ?jv)) v) Ps"
  let ?o4 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad ?iv + radius)) v \<and> \<not> inpos ?pa1 ?nl v) Ps"
  have e1: "set ?k1 = ?op - ?ic" unfolding fs using m_op m_ic ss by blast
  have e2: "set ?k2 = ?op \<inter> ?ip" unfolding fs using m_op m_ip ss by blast
  have e3: "set ?k3 = P - ?oc" unfolding fs using m_oc by blast
  have e4: "set ?o1 = ?oc - ?ic" unfolding fs using m_oc m_ic ss by blast
  have e5: "set ?o2 = ?oc \<inter> ?bq" unfolding fs using m_oc m_bq ss by blast
  have e6: "set ?o3 = ?oc \<inter> ?ic" unfolding fs using m_oc m_ic ss by blast
  have e7: "set ?o4 = ?bp" unfolding fs using m_bp ss by blast
  have cnt0: "\<And>qq rr. fst (tval (adv mass qq rr (0, 0))) = cnt qq rr" using adv0(1) by simp
  have low: "(if radius \<le> B.hvrad i then fst (tval (adv mass zz (B.hvrad i - radius) (0, 0))) else 0) =
        low_cursor zz i" for zz i by (simp add: cnt0)
  note pk = record_index[OF tr(1)] record_index[OF tr(2)]
  have nat0: "((x::nat) = 0 \<or> 0 < x) = True" "(0 < x \<or> (x::nat) = 0) = True" for x by auto
  have v: "tval x = (RNode Ps [(?k1, d), (?k2, d div 2), (?k3, d)] B.ht (128*B.hS)
        [(Some 0, ?o1), (None, ?o2), (Some 1, ?o3), (None, ?o4), (Some 2, ?k3)] radius (512*blocks),
      posc ps (length ps) ?pa1, posc qs (length qs) ?qa1)"
    unfolding x_def ghsets_def by (simp add: pk shell_grid cnt0 low hpred_def inpos_def nat0 split del: if_split)
  have node: "thin_at radius P S = Band_Node P [(?op - ?ic, d), (?op \<inter> ?ip, d div 2), (P - ?oc, d)] B.ht (128*B.hS)
      [(Some 0, ?oc - ?ic), (None, ?oc \<inter> ?bq), (Some 1, ?oc \<inter> ?ic), (None, ?bp), (Some 2, P - ?oc)] radius (512*blocks)"
    unfolding thin_at_def deep_band_node_def thin_plan_children(2)[OF P big] thin_pieces[OF P] by (rule refl)
  show "nabs (fst (tval x)) = thin_at radius P S"
    unfolding v node nabs_def by (simp only: fst_conv rnode.case list.map case_prod_conv e1 e2 e3 e4 e5 e6 e7 Ps(2))
  show "nsorted (fst (tval x))" unfolding v using Ps(1) by (simp add: nsorted_def sorted_wrt_filter)
  show "snd (tval x) = (pa,qa)" unfolding v using A(4) B(4) by simp
  have ta: "ttime (adv mass qq rr (0, 0)) \<le> 6 * length qq + 3" for qq rr
    using adv0(2)[of mass qq rr] cnt_le[of qq rr] by linarith
  have tp: "ttime (record_pick (G.vol P) qq) \<le> 92 * length qq + 110" for qq by (rule record_pick_spec(2))
  have t: "ttime x = ttime (record_pick (G.vol P) ps) + ttime (record_pick (G.vol P) qs) + (4 * length ps + 1) + (4 * length qs + 1) +
      ttime (adv mass ps (B.hvrad ?iv) (0, 0)) + ttime (adv mass ps (B.hvrad (Suc ?iv)) (0, 0)) +
      ttime (adv mass ps (B.hvrad ?iv + radius) (0, 0)) + ttime (adv mass ps (B.hvrad ?iv - radius) (0, 0)) +
      ttime (adv mass qs (B.hvrad ?jv) (0, 0)) + ttime (adv mass qs (B.hvrad (Suc ?jv)) (0, 0)) +
      ttime (adv mass qs (B.hvrad ?jv + radius) (0, 0)) + ttime (adv mass qs (B.hvrad ?jv - radius) (0, 0)) +
      8 + (8 * length Ps + 1) * 6 + (12 * length Ps + 1) + (4 * length ps + 1) + (4 * length qs + 1) + 11"
    unfolding x_def ghsets_def by (simp add: pk shell_grid)
  have e6: "(8 * length Ps + 1) * 6 = 48 * length Ps + 6" by simp
  show "ttime x \<le> 68 * length Ps + 124 * length ps + 124 * length qs + 280"
    using t tp[of ps] tp[of qs] ta[of ps "B.hvrad ?iv"] ta[of ps "B.hvrad (Suc ?iv)"] ta[of ps "B.hvrad ?iv + radius"]
      ta[of ps "B.hvrad ?iv - radius"] ta[of qs "B.hvrad ?jv"] ta[of qs "B.hvrad (Suc ?jv)"] ta[of qs "B.hvrad ?jv + radius"]
      ta[of qs "B.hvrad ?jv - radius"] e6 by linarith
qed

end
end

end
