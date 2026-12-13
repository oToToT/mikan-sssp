section \<open>The local heavy split in a residual division\<close>
theory Local_Grid_W
  imports "Mikan_Deep_LLVM.Deep_Branch_W"
begin

text \<open>Only two of the five outer rows depend on the width. At each
  endpoint a prefix of the trace is represented by a cut-off in the
  position array. If the lower endpoint is negative we subtract the
  empty prefix, even when the trace contains zero-distance vertices.\<close>

context band_ram
begin

abbreviation "grid_pick T ps \<equiv> gpick mass ps D B.bG B.bH B.hS T"
abbreviation "narrow_rows Ps T ps qs pa qa \<equiv>
  ghsets_at B.bN mass Ps D d B.bG B.bH B.hS T ps qs pa qa"

lemma narrow_positions:
  fixes ps' :: "helem list" and i r0 lo :: nat and pos :: "nat list"
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and width: "B.lw \<le> B.hw"
    and agree: "\<And>rr. rr \<le> 2*D \<Longrightarrow> prefix_ball ps rr = prefix_ball (points out P s) rr \<and>
        prefix_weight mass ps rr = prefix_weight mass (points out P s) rr"
    and d1: "distinct (map snd ps)" "\<forall>x \<in> set (map snd ps). x < N"
    and pa: "zeroed pa"
  defines "ps' \<equiv> points out P s"
    and "i \<equiv> B.heavy_pick (G.vol P) ps'"
    and "r0 \<equiv> B.hvrad i"
    and "pos \<equiv> posw ps (length ps) pa"
    and "lo \<equiv> if B.lw \<le> r0 then cnt ps (r0 - B.lw) else 0"
  shows "tval (grid_pick (G.vol P) ps) = i"
    "prefix_ball ps' r0 \<subseteq> P" "prefix_band ps' r0 B.lw \<subseteq> P"
    "\<And>v. v \<in> P \<Longrightarrow> inpos pos (cnt ps r0) v \<longleftrightarrow> v \<in> prefix_ball ps' r0"
    "\<And>v. v \<in> P \<Longrightarrow> (inpos pos (cnt ps (r0 + B.lw)) v \<and> \<not> inpos pos lo v)
        \<longleftrightarrow> v \<in> prefix_band ps' r0 B.lw"
proof -
  show "tval (grid_pick (G.vol P) ps) = i"
    unfolding rpick_gpick(1)[symmetric] rpick_spec(1) i_def ps'_def
    by (rule B.heavy_pick_cong) (use agree B.hvrad_le in blast)
  have endpt: "B.hvrad (i+B.bG) \<le> 2*D" by (rule B.hvrad_le) (simp only: i_def B.heavy_pick_range)
  have rad: "r0 \<le> 2*D" "r0 + B.lw \<le> 2*D" "r0 - B.lw \<le> 2*D"
    using width endpt B.hvrad_band[of i] unfolding r0_def by linarith+
  show "prefix_ball ps' r0 \<subseteq> P" "prefix_band ps' r0 B.lw \<subseteq> P"
    unfolding ps'_def prefix_band_def using points_ball[OF P s rad(1)] points_ball[OF P s rad(2)] by blast+
  have pa0: "length pa = N" "\<forall>v<length pa. pa ! v = 0" using pa by (simp_all add: zeroed_def)
  have dz: "\<forall>x \<in> set (map snd ps). x < length pa" using d1 pa0 by simp
  have view: "inpos pos (cnt ps a) v \<longleftrightarrow> v \<in> prefix_ball ps' a"
    if "v \<in> P" "a \<le> 2*D" for v a
  proof -
    have v: "v < length pa" using that P region pa0 by auto
    show ?thesis unfolding pos_def ps'_def posw_full(2)[OF d1(1) dz pa0(2) v]
      using agree[OF that(2)] prefix_ball_cnt[of ps a] by simp
  qed
  show "inpos pos (cnt ps r0) v \<longleftrightarrow> v \<in> prefix_ball ps' r0" if "v \<in> P" for v
    by (rule view[OF that rad(1)])
  have zero: "\<not> inpos pos 0 v" for v by (simp add: inpos_def nat0_or)
  show "(inpos pos (cnt ps (r0 + B.lw)) v \<and> \<not> inpos pos lo v)
        \<longleftrightarrow> v \<in> prefix_band ps' r0 B.lw" if "v \<in> P" for v
    using view[OF that rad(2)] view[OF that rad(3)] zero[of v]
    by (simp add: lo_def prefix_band_def)
qed

text \<open>The local walk reads just the child pairs and the sets of the outer
  rows. It assigns the final tags after splicing, so it need not preserve
  the band metadata of a temporary node.\<close>

definition heavy_rows where
  "heavy_rows P s nd \<longleftrightarrow> nsorted nd \<and>
    node_kids (nabs nd) = node_kids (B.band_heavy_node P s) \<and>
    map snd (node_outer (nabs nd)) = B.heavy_pieces_at P (points True P s) (points False P s) B.lw"

lemma narrow_rows_correct:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and width: "B.lw \<le> B.hw"
    and ag1: "\<And>r. r \<le> 2*D \<Longrightarrow> prefix_ball ps r = prefix_ball (points True P s) r \<and>
        prefix_weight mass ps r = prefix_weight mass (points True P s) r"
    and ag2: "\<And>r. r \<le> 2*D \<Longrightarrow> prefix_ball qs r = prefix_ball (points False P s) r \<and>
        prefix_weight mass qs r = prefix_weight mass (points False P s) r"
    and d1: "distinct (map snd ps)" "\<forall>x \<in> set (map snd ps). x < N"
    and d2: "distinct (map snd qs)" "\<forall>x \<in> set (map snd qs). x < N"
    and pa: "zeroed pa" and qa: "zeroed qa"
  defines "x \<equiv> narrow_rows Ps (G.vol P) ps qs pa qa"
  shows "heavy_rows P s (fst (tval x))"
proof -
  let ?T = "G.vol P"
  let ?p = "points True P s" and ?q = "points False P s"
  let ?i = "B.hvrad (B.heavy_pick ?T ?p)" and ?j = "B.hvrad (B.heavy_pick ?T ?q)"
  let ?a = "posw ps (length ps) pa" and ?b = "posw qs (length qs) qa"
  let ?lo = "\<lambda>ts r. if B.lw \<le> r then cnt ts (r - B.lw) else 0"
  note A = narrow_positions[OF P s width ag1 d1 pa]
  note B = narrow_positions[OF P s width ag2 d2 qa]
  have a0: "length pa = N" "\<forall>v<N. pa ! v = 0" using pa by (simp_all add: zeroed_def)
  have b0: "length qa = N" "\<forall>v<N. qa ! v = 0" using qa by (simp_all add: zeroed_def)
  note old = rhsets_spec(1)[OF P s Ps refl ag1 ag2 d1 d2 a0 b0]
  have same: "node_kids (nabs (fst (tval x))) = node_kids (B.band_heavy_node P s)"
    apply (rule trans[OF _ arg_cong[OF old, of node_kids]])
    unfolding rhsets_ghsets(1) x_def
    by (simp only: ghsets_def ghsets_at_def tick_simps prod.case fst_conv snd_conv nabs_def rnode.case band_node.sel)
  have fs: "set (filter f Ps) = {v \<in> P. f v}" for f using Ps(2) by auto
  have rows:
    "set (filter (\<lambda>v. inpos ?a (cnt ps ?i) v \<and> \<not> inpos ?b (cnt qs ?j) v) Ps) =
        prefix_ball ?p ?i - prefix_ball ?q ?j"
    "set (filter (\<lambda>v. inpos ?a (cnt ps ?i) v \<and> inpos ?b (cnt qs (?j + B.lw)) v \<and> \<not> inpos ?b (?lo qs ?j) v) Ps) =
        prefix_ball ?p ?i \<inter> prefix_band ?q ?j B.lw"
    "set (filter (\<lambda>v. inpos ?a (cnt ps ?i) v \<and> inpos ?b (cnt qs ?j) v) Ps) =
        prefix_ball ?p ?i \<inter> prefix_ball ?q ?j"
    "set (filter (\<lambda>v. inpos ?a (cnt ps (?i + B.lw)) v \<and> \<not> inpos ?a (?lo ps ?i) v) Ps) = prefix_band ?p ?i B.lw"
    "set (filter (\<lambda>v. \<not> inpos ?a (cnt ps ?i) v) Ps) = P - prefix_ball ?p ?i"
    unfolding fs using A(2-5) B(4,5) by blast+
  have outer: "map snd (node_outer (nabs (fst (tval x)))) = B.heavy_pieces_at P ?p ?q B.lw"
    unfolding x_def ghsets_at_def using rows
    by (simp add: A(1) B(1) hv_flat B.lw_def[symmetric] B.heavy_pieces_at_def
          hpred_def nabs_def adv0(1) inpos_def Let_def nat0_or conj_assoc cong: if_cong split del: if_split)
  have sorted: "nsorted (fst (tval x))"
    unfolding x_def ghsets_at_def using Ps(1) by (simp add: nsorted_def sorted_wrt_filter)
  show ?thesis unfolding heavy_rows_def by (intro conjI sorted same outer)
qed

text \<open>Each changed scan reads at most the length of its own trace.
  The ordinary routine already writes and clears one position for every
  trace entry. Three copies of its budget therefore cover the new scans.
  No monotonicity of the scan cost in the width is required.\<close>

lemma narrow_rows_time:
  "ttime (narrow_rows Ps T ps qs pa qa) \<le> 3 * ttime (rhsets Ps T ps qs pa qa)"
proof -
  let ?i = "B.hvrad (tval (grid_pick T ps))" and ?j = "B.hvrad (tval (grid_pick T qs))"
  have scan: "ttime (adv mass ts a (0,0)) \<le> 6 * length ts + 3" for ts a
    using adv0(2)[of mass ts a] cnt_le[of ts a] by linarith
  have "ttime (narrow_rows Ps T ps qs pa qa) \<le>
      3 * ttime (ghsets mass Ps D d B.bG B.bH B.hS T ps qs pa qa)"
    unfolding ghsets_at_def ghsets_def
    apply (simp only: tick_simps prod.case hv_flat B.lw_def[symmetric] rposw_eq rposc_eq distrib_left)
    using scan[of ps "?i + B.lw"] scan[of ps "?i - B.lw"]
      scan[of qs "?j + B.lw"] scan[of qs "?j - B.lw"] by linarith
  also have "\<dots> \<le> 3 * ttime (rhsets Ps T ps qs pa qa)" by (rule mult_le_mono2[OF rhsets_ghsets(2)])
  finally show ?thesis .
qed

lemma narrow_rows_scratch:
  "snd (tval (narrow_rows Ps T ps qs pa qa)) = snd (tval (rhsets Ps T ps qs pa qa))"
  by (simp only: rhsets_ghsets(1) ghsets_at_def ghsets_def tick_simps prod.case snd_conv)

abbreviation "narrow_split Ps s ua pa qa ws \<equiv> gheavy_at B.bN Ps s ua pa qa ws"

lemma narrow_split_cost:
  "ttime (narrow_split Ps s ua pa qa ws) \<le> 3 * ttime (rheavy Ps s ua pa qa ws)"
  "snd (tval (narrow_split Ps s ua pa qa ws)) = snd (tval (rheavy Ps s ua pa qa ws))"
proof -
  show "ttime (narrow_split Ps s ua pa qa ws) \<le> 3 * ttime (rheavy Ps s ua pa qa ws)"
    apply (cases ws rule: prod_cases4)
    apply (simp only: rheavy_def gheavy_at_def tick_simps prod.case distrib_left)
    by (intro add_mono narrow_rows_time; simp)
  show "snd (tval (narrow_split Ps s ua pa qa ws)) = snd (tval (rheavy Ps s ua pa qa ws))"
    by (cases ws rule: prod_cases4)
       (simp only: rheavy_def gheavy_at_def tick_simps prod.case snd_conv narrow_rows_scratch)
qed

lemma narrow_split_rows:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ua: "cleared ua" and pa: "zeroed pa" and qa: "zeroed qa" and ws: "ws_ok ws"
    and width: "B.lw \<le> B.hw"
  shows "heavy_rows P s (fst (tval (narrow_split Ps s ua pa qa ws)))"
proof -
  obtain lab seen q t where e: "ws = (lab, seen, q, t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t" "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}"
    "fst q = 0" using ws e by (simp_all add: ws_ok_def)
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = G.vol P" using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  let ?T = "G.vol P"
  let ?ua1 = "fold (\<lambda>v a. a[v := True]) Ps ua"
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" using ua by (simp_all add: cleared_def)
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  note M1 = fold_mark[OF u0(1) PsN, of True]
  have m1: "marked ?ua1 = P" using M1 u0(2) PN Ps(2) by (auto simp: marked_def)
  note A = full_search[where out = True, OF P s m1 refl w0]
  let ?r1 = "tval (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D)) t r ltb
       ?T lab seen q)"
  have mk: "\<forall>v<N. fst (snd ?r1) ! v < Suc t" using A(7) by (simp add: le_imp_less_Suc)
  note B = full_search[where out = False, OF P s m1 refl A(5,6) mk A(8,9,10)]
  let ?r2 = "tval (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D))
       (Suc t) r ltb ?T (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1))))"
  note result = narrow_rows_correct[OF P s Ps width A(1) B(1) A(2,3) B(2,3) pa qa]
  show ?thesis unfolding gheavy_at_def e by (simp only: tick_simps prod.case TT fst_conv, rule result)
qed

lemmas narrow_split_llvm = llvm_costed_refinement[OF
  wheavy_at_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wheavy_at_full_simr[where den=B.bN, unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.narrow_split_llvm band_ram.narrow_split_rows band_ram.narrow_split_cost})
  then () else error "Oracle in residual heavy split"
\<close>

end
