section \<open>Reading the two retained traces on the original vertex set\<close>
theory Batch_Trace
  imports Batch_Replay "Mikan_Deep_RAM.Deep_Visit"
begin

lemma live_prefix:
  assumes order: "sorted (map fst ps)" and verts: "set (map snd ps) \<subseteq> {..<N}"
    and mark: "U = {v. v<N \<and> ua!v}"
  shows "prefix_ball (live_records ua ps) r = U \<inter> prefix_ball ps r"
proof -
  have h: "sorted (map fst (live_records ua ps))" unfolding live_records_def by (rule sorted_filter[OF order])
  have le: "v < N" if "(d,v) \<in> set ps" for d v using that verts by force
  show ?thesis unfolding prefix_ball_def set_map sorted_upto[OF h] sorted_upto[OF order]
    unfolding live_records_def mark
    by (auto dest: le)
qed

context batch_probe
begin

lemma trace_data:
  fixes b :: nat
  assumes state: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
  defines "ps \<equiv> fst (snd (tval (probe b (lab,seen,q,t))))"
  shows "distinct (map snd ps)" "sorted (map fst ps)" "set (map snd ps) \<subseteq> {..<N}"
    "length ps \<le> limit b" "vol_pts reader_mass ps \<le> limit b"
    "distinct (map snd (live_records ua ps))" "sorted (map fst (live_records ua ps))"
    "set (map snd (live_records ua ps)) \<subseteq> U"
    "\<And>j. j \<le> 2*D \<Longrightarrow> volume (A.ball j) \<le> b \<Longrightarrow> prefix_ball (live_records ua ps) j = A.ball j"
proof -
  obtain la se qq xs stop_at where run: "tval (raw b lab seen q) = (la,se,qq,xs,stop_at)"
    by (cases "tval (raw b lab seen q)") auto
  have eq: "ps = xs" unfolding ps_def rbatch_probe_def marked tick_simps prod.case run fst_conv snd_conv by (rule refl)
  note post = R.rsearch_spec(1)[where b="limit b", OF state, unfolded run fst_conv snd_conv, folded eq]
  note p = settled_bound[OF post]
  show dist: "distinct (map snd ps)" and sort: "sorted (map fst ps)" using post unfolding Q.ball_post_def by blast+
  show "set (map snd ps) \<subseteq> {..<N}" "length ps \<le> limit b" "vol_pts reader_mass ps \<le> limit b" by (rule p)+
  show "distinct (map snd (live_records ua ps))" unfolding live_records_def by (rule distinct_map_filter[OF dist])
  show "sorted (map fst (live_records ua ps))" unfolding live_records_def by (rule sorted_filter[OF sort])
  show "set (map snd (live_records ua ps)) \<subseteq> U" using p(3) unfolding live_records_def mark by auto
  show "prefix_ball (live_records ua ps) j = A.ball j" if "j \<le> 2*D" "volume (A.ball j) \<le> b" for j
  proof -
    have e: "prefix_ball ps j = Set.insert src_id (A.ball j)"
      unfolding ps_def by (rule probe_spec(4)[OF state that])
    show ?thesis unfolding live_prefix[OF sort p(3) mark] e using fresh A.ball_sub[of j] by blast
  qed
qed

end


definition seed_trace where
  "seed_trace N ua U read_mass limit D balls vol (b::nat) ps \<longleftrightarrow>
    distinct (map snd ps) \<and> sorted (map fst ps) \<and> set (map snd ps) \<subseteq> {..<N} \<and>
    length ps \<le> limit \<and> vol_pts read_mass ps \<le> limit \<and>
    distinct (map snd (live_records ua ps)) \<and> sorted (map fst (live_records ua ps)) \<and>
    set (map snd (live_records ua ps)) \<subseteq> U \<and>
    (\<forall>j\<le>2*D. vol (balls j) \<le> b \<longrightarrow> prefix_ball (live_records ua ps) j = balls j)"

context batch_pair
begin

abbreviation "visits out \<equiv> seeded_balls.ball E c U seeds out"
abbreviation "cert b out \<equiv> seed_trace N ua U reader_mass (mass!src_id+b) D (visits out) (sum ((!) mass)) b"
abbreviation "kept out ws \<equiv> if out then fst (tval (saved ws)) else fst (snd (tval (saved ws)))"
abbreviation "visible out ws \<equiv> live_records ua (snd (kept out ws))"

lemma first_trace:
  assumes ok: "pair_ok ws"
  shows "cert b True (fst (snd (tval (A.probe b ws))))"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have W: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "K.rq_inv q" "K.recs (fst (snd q)) = {#}" "fst q = 0" using ok by (simp_all add: pair_ok_def ws)
  show ?thesis unfolding seed_trace_def ws
    by (intro conjI A.trace_data(1-8)[where b=b, OF W] allI impI) (rule A.trace_data(9)[OF W], assumption+)
qed

lemma second_trace:
  assumes ok: "pair_ok ws"
  shows "cert b False (fst (snd (tval (B.probe b ws))))"
proof -
  obtain lab seen q t where ws: "ws = (lab,seen,q,t)" by (cases ws)
  have W: "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t"
    "K.rq_inv q" "K.recs (fst (snd q)) = {#}" "fst q = 0" using ok by (simp_all add: pair_ok_def ws)
  show ?thesis unfolding seed_trace_def ws
    by (intro conjI B.trace_data(1-8)[where b=b, OF W] allI impI) (rule B.trace_data(9)[OF W], assumption+)
qed

lemma saved_trace:
  assumes ok: "pair_ok ws"
  shows "cert (retry_mass ws) out (snd (kept out ws))"
proof -
  note h = loop_spec(5)[OF ok]
  show ?thesis unfolding rreplay_def tick_simps fst_conv snd_conv
    apply (cases out rule: bool.exhaust)
    subgoal by (simp only: if_True snd_conv first_trace[OF h])
    subgoal by (simp only: if_False snd_conv second_trace[OF first_probe(2)[OF h]])
    done
qed

lemma saved_radius:
  assumes ok: "pair_ok ws" and r: "j \<le> 2*D" and b: "sum ((!) mass) (visits out j) \<le> retry_mass ws"
  shows "prefix_ball (visible out ws) j = visits out j"
  using saved_trace[OF ok, where out=out] r b unfolding seed_trace_def by blast

lemma heavy_radii:
  assumes ok: "pair_ok ws" and heavy: "win = None" and r: "j \<le> 2*D"
  shows "prefix_ball (visible out ws) j = visits out j"
proof -
  interpret H: seeded_balls E c U seeds out D .
  show ?thesis by (rule saved_radius[OF ok r], simp only: heavy simp_thms if_True)
    (rule sum_mono2[OF O.fin H.ball_sub], simp)
qed

end

context seed_grid
begin

lemma light_index:
  assumes light: "choice = Light_Cut k i"
  shows "G \<le> i" "i+G \<le> rank_index"
proof -
  note p = picked[unfolded light]
  obtain j where h: "block_of (Light_Cut k i) = j"
    and heavy: "M < 4 * sizes (4*G*Suc j) \<longrightarrow> Light_Cut k i = Heavy_Block j"
    and cut: "\<not> M < 4 * sizes (4*G*Suc j) \<longrightarrow>
      (\<exists>l. List.find (band_cut_test L M G sizes) [4*G*j+G..<4*G*j+3*G] = Some l \<and>
      Light_Cut k i = Light_Cut j l)"
    by (rule batch_pick_parts[OF p]) blast
  have "List.find (band_cut_test L M G sizes) [4*G*j+G..<4*G*j+3*G] = Some i"
    using heavy cut by auto
  then have pos: "4*G*j+G \<le> i" "i < 4*G*j+3*G" by (auto simp: find_Some_iff)
  show "G \<le> i" "i+G \<le> rank_index" unfolding light block_end_def h mult_Suc_right using pos by arith+
qed

lemma end_cap: "radius rank_index \<le> D" by (rule grid_cap[OF batch_end_le[OF picked]])

lemma through_end:
  assumes j: "j \<le> radius rank_index" and b: "end_mass \<le> b"
  shows "sum m (A.ball j) \<le> b"
  using b unfolding comp_def
  by (rule order_trans[rotated]) (rule sum_mono2[OF finite_subset[OF A.ball_sub fin] A.ball_mono[OF j[unfolded comp_def]]], simp)

end

lemma light_selected:
  assumes w: "selected x p y q = Some out"
  shows "(if out then p else q) = needed x p y q"
    "light_block (if out then x else y)"
  using w unfolding selected_def needed_def by (cases "light_block x"; cases "light_block y"; auto simp: min_def split: if_splits)+

context batch_pair
begin

abbreviation "choice_of out \<equiv> if out then O.choice else I.choice"
abbreviation "end_of out \<equiv> if out then O.end_mass else I.end_mass"
abbreviation "reach out \<equiv> O.radius (block_end G (choice_of out))"

lemma light_report:
  assumes ok: "pair_ok ws" and chosen: "win = Some out"
  shows "fst (kept out ws) = Some (choice_of out,charge)" "light_block (choice_of out)"
proof -
  note yes = light_selected[OF chosen]
  note p = replay_spec[OF loop_spec(5)[OF ok] retry_limits(1)[OF ok]]
  have eq: "fst (kept out ws) = (if end_of out \<le> retry_mass ws then Some (choice_of out,end_of out) else None)"
    by (cases out) (simp_all only: if_True if_False p(1,2))
  show "fst (kept out ws) = Some (choice_of out,charge)" unfolding eq yes(1) if_P[OF retry_limits(2)[OF ok]] by (rule refl)
  show "light_block (choice_of out)" by (rule yes(2))
qed

lemma light_radius:
  assumes ok: "pair_ok ws" and chosen: "win = Some out" and r: "j \<le> reach out"
  shows "prefix_ball (visible out ws) j = visits out j"
proof -
  have cap: "reach out \<le> D" by (cases out) (simp_all only: if_True if_False I.end_cap O.end_cap)
  have top: "j \<le> 2*D" using r cap by arith
  have le: "end_of out \<le> retry_mass ws" unfolding light_selected(1)[OF chosen] by (rule retry_limits(2)[OF ok])
  show ?thesis
  proof (rule saved_radius[OF ok top])
    show "sum ((!) mass) (visits out j) \<le> retry_mass ws"
      using r le by (cases out rule: bool.exhaust) (simp_all only: if_True if_False O.through_end I.through_end)
  qed
qed

lemma light_cut:
  assumes chosen: "win = Some out" and choice: "choice_of out = Light_Cut l i"
  shows "full = Some (seeded_balls.as_cut E c U seeds out D (O.radius i) (O.radius (Suc i)))"
proof -
  obtain z where f: "full = Some z" and s: "side out = Some (z,charge)" using winner unfolding chosen option.case by blast
  have eq: "side out = Some (seeded_balls.as_cut E c U seeds out D (O.radius i) (O.radius (Suc i)),end_of out)"
    using choice by (cases out) (simp_all only: if_False if_True I.decision O.decision band_choice.case)
  show ?thesis using f s eq by (metis option.inject prod.inject)
qed

end

definition batch_slices :: "helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rside" where
  "batch_slices ps r q g = RLight (cnt ps r) (cnt ps q) (cnt ps (r-g)) (cnt ps (r+g))"

lemma slice_sets:
  assumes g: "g \<le> r"
  shows "rabs ps (batch_slices ps r q g) =
    Side_Light (prefix_ball ps r) (prefix_ball ps q) (prefix_band ps r g)"
  unfolding rabs_def batch_slices_def prefix_band_def if_P[OF g] prefix_ball_cnt by simp

context batch_pair
begin

abbreviation "peel_width \<equiv> D div (4*n)"

lemma light_grid:
  assumes z: "choice_of out = Light_Cut l i"
  shows "peel_width \<le> O.radius i" "O.radius i + peel_width \<le> reach out"
    "O.radius (Suc i) \<le> reach out" "reach out \<le> D"
proof -
  have both: "G \<le> i \<and> i+G \<le> block_end G (choice_of out) \<and> reach out \<le> D"
  proof (cases out rule: bool.exhaust)
    case True
    have c: "O.choice = Light_Cut l i" using z True by simp
    show ?thesis
      by (simp_all only: True if_True O.light_index[OF c] O.end_cap simp_thms)
  next
    case False
    have c: "I.choice = Light_Cut l i" using z False by simp
    show ?thesis
      by (simp_all only: False if_False I.light_index[OF c] I.end_cap simp_thms)
  qed
  have bounds: "G \<le> i" "i+G \<le> block_end G (choice_of out)" "reach out \<le> D" using both by blast+
  have den: "4*G*n = (4*n)*G" by (simp add: mult_ac)
  have width: "D*G div (4*G*n) = peel_width" unfolding den using O.G by simp
  show "peel_width \<le> O.radius i" using grid_mono[OF bounds(1), of D "4*G*n"] unfolding grid_def width .
  show "O.radius i + peel_width \<le> reach out"
    using order_trans[OF grid_step[of D "4*G*n" i G] grid_mono[OF bounds(2)]] unfolding width .
  show "O.radius (Suc i) \<le> reach out" by (rule grid_mono) (use bounds(2) O.G in arith)
  show "reach out \<le> D" by fact
qed

theorem light_slices:
  assumes ok: "pair_ok ws" and chosen: "win = Some out" and c: "choice_of out = Light_Cut l i"
    and cut: "full = Some z"
  defines "ps \<equiv> visible out ws"
  shows "rabs ps (batch_slices ps (O.radius i) (O.radius (Suc i)) peel_width) =
    Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U peel_width z)"
proof -
  interpret H: seeded_balls E c U seeds out D .
  let ?r = "O.radius i" and ?q = "O.radius (Suc i)"
  have eq: "z = H.as_cut ?r ?q" using cut light_cut[OF chosen c] by simp
  note a = light_grid[OF c]
  have le: "?r \<le> ?q" by (rule grid_mono) simp
  have top: "?q \<le> 2*D" "?r+peel_width \<le> 2*D" using a(2-4) by arith+
  have core: "prefix_ball ps ?r = H.ball ?r" and pad: "prefix_ball ps ?q = H.ball ?q"
    unfolding ps_def by (rule light_radius[OF ok chosen]; use a(2,3) in arith)+
  have peel: "prefix_band ps ?r peel_width = band peel_width H.height (H.level ?r) U"
    unfolding prefix_band_def H.band_level[OF top(2), symmetric] ps_def if_P[OF a(1)]
    by (intro arg_cong2[where f="(-)"] light_radius[OF ok chosen] a(2)) (use a(2) in arith)
  note split = H.wide_ball_children[OF subset_refl le top(1)]
  show ?thesis unfolding slice_sets[OF a(1)] pad peel core eq H.as_cut_def after_wide_cut.simps
      batch_pad.simps batch_band.simps split
    using split H.ball_sub[of ?r] H.ball_sub[of ?q] by (cases out rule: bool.exhaust; auto)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_pair.heavy_radii batch_pair.light_report batch_pair.light_slices})
  then () else error "Unexpected oracle in the extraction of the wide cut"
\<close>
end
