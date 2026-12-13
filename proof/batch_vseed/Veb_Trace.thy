section \<open>Connecting the ball search to the two readers\<close>
theory Veb_Trace
  imports "Mikan_Batch_Vball.Veb_Search" "Mikan_Nested_Reader.Nested_Rank_W"
    "Mikan_Batch_LLVM.Batch_Trace"
begin

context vsearch
begin

lemma vspost_data:
  assumes result: "vspost b (lab,seen,q,pts,stop,ik)"
  shows "ball_post b (map hrec pts) (vsstop stop ik)"
    "\<forall>K. vsstop stop ik = Some K \<longrightarrow> b < layer_volume K"
    "length lab=N" "length seen=N" "\<forall>v<N. seen!v < Suc t" "Q q {#} 0"
    "length pts \<le> b" "vol_pts mass (map hrec pts) \<le> b"
    "set (map snd (map hrec pts)) \<subseteq> {..<N}"
    "distinct (map snd (map hrec pts))" "sorted (map fst (map hrec pts))"
proof -
  note x = result[unfolded vspost_def prod.case]
  show post: "ball_post b (map hrec pts) (vsstop stop ik)" using x by blast
  show "\<forall>K. vsstop stop ik = Some K \<longrightarrow> b < layer_volume K" using x by auto
  show "length lab=N" "length seen=N" "\<forall>v<N. seen!v < Suc t" "Q q {#} 0" using x by auto
  have "length (map hrec pts) \<le> b" by (rule ball_post_length[OF post]) (use degrees in fastforce)
  then show "length pts \<le> b" by simp
  show "vol_pts mass (map hrec pts) \<le> b"
    "distinct (map snd (map hrec pts))" "sorted (map fst (map hrec pts))"
    using post unfolding ball_post_def vol_pts_def by blast+
  have bound: "set (map snd ps) \<subseteq> {..<N}" if "ball_post b ps i" for ps i
    using that unfolding ball_post_def by auto
  show "set (map snd (map hrec pts)) \<subseteq> {..<N}" by (rule bound[OF post])
qed

end

text \<open>As in Read_RAM, only the prefixes strictly below the first
  incomplete layer are observable. The capped local rule can read the
  whole answer, including the peel, within its selected block.\<close>

context band_csr
begin

lemma cap_read_same_decided:
  assumes S: "same_below ps1 inc1 ps2 inc2" and nm: "cap_read T ps1 inc1 \<noteq> Side_More"
  shows "cap_read T ps2 inc2 = cap_read T ps1 inc1"
proof -
  let ?f = "\<lambda>i. prefix_weight mass ps1 (cap_rad i)" and ?g = "\<lambda>i. prefix_weight mass ps2 (cap_rad i)"
  have incs: "inc_le inc1 R \<longleftrightarrow> inc_le inc2 R" if "0 \<le> R" for R using S that by (simp add: same_below_def)
  have pre: "prefix_ball ps1 r = prefix_ball ps2 r \<and> prefix_weight mass ps1 r = prefix_weight mass ps2 r"
    if "r \<le> 2*D" "\<not> inc_le inc1 (int r)" for r using S that unfolding same_below_def by blast
  obtain y where gy: "local_pick L T Gr.G0 ?f Gr.N0 = Some y"
    and oky: "\<not> inc_le inc1 (int (cap_rad (block_end Gr.G0 y)))"
    using nm by (auto simp: cap_read_def split: option.splits if_splits)
  have ye: "block_end Gr.G0 y \<le> cap_shells"
  proof -
    have "block_of y < Gr.N0" by (rule choose_band_parts[OF gy]) simp
    then show ?thesis unfolding block_end_def by (intro mult_le_mono2) simp
  qed
  have below: "prefix_ball ps1 r = prefix_ball ps2 r \<and> prefix_weight mass ps1 r = prefix_weight mass ps2 r"
    if r: "r \<le> cap_rad (block_end Gr.G0 y)" for r
  proof -
    have r2: "r \<le> 2*D" using r cap_rad_le[OF ye] by linarith
    have "\<not> inc_le inc1 (int r)" using oky inc_le_mono[of inc1 "int r" "int (cap_rad (block_end Gr.G0 y))"] r by auto
    then show ?thesis by (rule pre[OF r2])
  qed
  have same: "?g j = ?f j" if "j \<le> 4*Gr.G0*Suc (block_of y)" for j
    using below[OF grid_mono[where D=D and k=cap_shells, OF that[folded block_end_def]]] by simp
  have gz: "local_pick L T Gr.G0 ?g Gr.N0 = Some y" by (rule choose_band_local[OF gy same])
  have ok2: "\<not> inc_le inc2 (int (cap_rad (block_end Gr.G0 y)))" using oky incs[of "int (cap_rad (block_end Gr.G0 y))"] by simp
  show ?thesis
  proof (cases y)
    case (Heavy_Block k) then show ?thesis using gy gz oky ok2 by (simp add: cap_read_def)
  next
    case (Light_Cut k i)
    note ki = local_pick_light[OF gy[unfolded Light_Cut]]
    have e: "block_end Gr.G0 y = 4*Gr.G0*Suc k" by (simp add: block_end_def block_of_def Light_Cut)
    have i1: "i \<le> block_end Gr.G0 y" "Suc i \<le> block_end Gr.G0 y" "i + Gr.G0 \<le> block_end Gr.G0 y" using ki(4) e by simp_all
    have b1: "prefix_ball ps1 (cap_rad i) = prefix_ball ps2 (cap_rad i)"
      using below[OF grid_mono[where D=D and k=cap_shells, OF i1(1)]] by blast
    have b2: "prefix_ball ps1 (cap_rad (Suc i)) = prefix_ball ps2 (cap_rad (Suc i))"
      using below[OF grid_mono[where D=D and k=cap_shells, OF i1(2)]] by blast
    have w: "cap_rad i + cap_peel \<le> cap_rad (block_end Gr.G0 y)" using grid_step[of D cap_shells i Gr.G0] grid_mono[where D=D and k=cap_shells, OF i1(3)] by linarith
    have b3: "prefix_ball ps1 (cap_rad i + cap_peel) = prefix_ball ps2 (cap_rad i + cap_peel)" using below[OF w] by blast
    have b4: "prefix_ball ps1 (cap_rad i - cap_peel) = prefix_ball ps2 (cap_rad i - cap_peel)" using below w by simp
    have bnd: "prefix_band ps1 (cap_rad i) cap_peel = prefix_band ps2 (cap_rad i) cap_peel"
      unfolding prefix_band_def using b3 b4 by simp
    show ?thesis using gy gz oky ok2 b1 b2 bnd by (simp add: cap_read_def Light_Cut)
  qed
qed

lemma cap_read_same:
  assumes "same_below ps1 inc1 ps2 inc2"
  shows "cap_read T ps1 inc1 = cap_read T ps2 inc2"
proof (cases "cap_read T ps1 inc1 = Side_More")
  case True
  show ?thesis
  proof (rule ccontr)
    assume ne: "cap_read T ps1 inc1 \<noteq> cap_read T ps2 inc2"
    then have "cap_read T ps2 inc2 \<noteq> Side_More" using True by simp
    then have "cap_read T ps1 inc1 = cap_read T ps2 inc2"
      by (rule cap_read_same_decided[OF same_below_sym[OF assms]])
    then show False using ne by simp
  qed
next
  case False then show ?thesis using cap_read_same_decided[OF assms False] by simp
qed

theorem cap_read_any:
  fixes inc :: "int option"
  assumes UV: "U \<subseteq> V" and s: "s \<in> U"
    and post: "bsearch.ball_post N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s (int (2*D)) bud ps inc"
    and lay: "\<forall>z. inc = Some z \<longrightarrow> bud < bsearch.layer_volume N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s z"
  shows "cap_read T ps inc = cap_read T (qrec out U s bud) (qcut out U s bud)"
proof -
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF UV s])
  let ?qs = "qrec out U s bud" and ?cut = "qcut out U s bud"
  have postq: "Q.Q.ball_post bud ?qs ?cut" by (rule Q.budget_post(2))
  have layq: "\<forall>z. ?cut = Some z \<longrightarrow> bud < Q.Q.layer_volume z" by (rule Q.cutoff_layer)
  have incs: "\<forall>R\<ge>0. inc_le inc R \<longleftrightarrow> inc_le ?cut R"
    using Q.Q.inc_agree[OF post lay postq layq] by blast
  have dis1: "distinct (map snd ps)" using post unfolding Q.Q.ball_post_def by blast
  have dis2: "distinct (map snd ?qs)" using postq unfolding Q.Q.ball_post_def by blast
  have pre: "prefix_ball ps r = prefix_ball ?qs r \<and> prefix_weight mass ps r = prefix_weight mass ?qs r"
    if r: "r \<le> 2*D" and ok: "\<not> inc_le inc (int r)" for r
  proof -
    have ok2: "\<not> inc_le ?cut (int r)" using ok incs by simp
    have p1: "set (map snd (upto (int r) ps)) = oriented_ball E c U s out r" by (rule Q.completed_prefix[OF post r ok])
    have p2: "set (map snd (upto (int r) ?qs)) = oriented_ball E c U s out r" by (rule Q.completed_prefix[OF postq r ok2])
    show ?thesis unfolding prefix_ball_def prefix_weight_def
      using p1 p2 complete_prefix_count(2)[OF dis1 p1, of mass] complete_prefix_count(2)[OF dis2 p2, of mass] by simp
  qed
  have "same_below ps inc ?qs ?cut" unfolding same_below_def using incs pre by blast
  then show ?thesis by (rule cap_read_same)
qed

end

text \<open>The seeded scan uses the extra source defined in Batch_CSR.
  Its mass is present in the queue budget and absent from all block
  tests. The seed_trace contract also removes that source from the
  visible vertices.\<close>

locale vswide =
  batch_source N st to eid cst U mass src_id D t E c seeds out +
  Gr: separate_grids bitsize
  for N st to eid cst U mass src_id D t E c seeds out bitsize +
  fixes M :: nat and ua :: "bool list" and reader_mass bt :: "nat list"
  assumes Mpos: "0 < M"
    and lo: "M < sum ((!) mass) seeds * 2^(2^Suc (nested_exponent bitsize))"
    and mark: "U = {v. v<N \<and> ua!v}"
    and read: "reader_mass!src_id = 0" "\<And>v. v \<in> U \<Longrightarrow> reader_mass!v = mass!v"
    and table: "\<And>i. i \<le> M \<Longrightarrow> bt!i = bits i"
begin

abbreviation "limit b \<equiv> mass!src_id + b"
abbreviation "den \<equiv> 4*Gr.Go*Gr.J2"
abbreviation "radius i \<equiv> grid D den i"
abbreviation "rank_weight i \<equiv> volume (A.ball (radius i))"
abbreviation "pick \<equiv> nested_pick Gr.L M Gr.Go Gr.Gi rank_weight (\<lambda>z. M < 4*z) Gr.J2"
abbreviation "choice \<equiv> the pick"
abbreviation "finish_at \<equiv> block_end Gr.Go choice"
abbreviation "end_mass \<equiv> rank_weight finish_at"
abbreviation "decision b \<equiv> if end_mass \<le> b then Some (choice,end_mass) else None"
abbreviation "cert b \<equiv> seed_trace N ua U reader_mass (limit b) D A.ball (sum ((!) mass)) b"

lemma seed_low: "volume seeds \<le> rank_weight i"
  by (rule sum_mono2[OF finite_ball A.seed_in[OF seeds]]) simp

lemma start: "M < rank_weight 0 * 2^(2^Suc Gr.en)" by (rule less_le_trans[OF lo mult_le_mono1[OF seed_low]])

lemma picked: "pick = Some choice"
proof -
  have mono: "rank_weight i \<le> rank_weight (Suc i)" for i
    by (rule sum_mono2[OF finite_ball A.ball_mono[OF grid_mono]]) simp_all
  have p: "0 < rank_weight 0" using start by (cases "rank_weight 0") auto
  have h: "M < 4*z" if "M \<le> 2*z" for z using that Mpos by arith
  obtain z where "pick = Some z" using nested_pick_total[where s=rank_weight and L=Gr.L and heavy="\<lambda>z. M < 4*z",
    OF _ _ _ Gr.nested_widths(2) p mono less_imp_le[OF start] order_refl h] by auto
  then show ?thesis by simp
qed

lemma mass_bounds: "volume seeds \<le> end_mass" "end_mass \<le> volume U"
  by (rule seed_low, rule sum_mono2[OF finite_subset[OF region] A.ball_sub], simp_all)

lemma direction:
  "A.nested_direction (sum ((!) mass)) M Gr.L Gr.Go Gr.Gi Gr.J2 = (case choice of Heavy_Block k \<Rightarrow> None
    | Light_Cut k i \<Rightarrow> Some (A.as_cut (radius i) (radius (Suc i)), end_mass))"
proof -
  obtain z where z: "pick = Some z" using picked by blast
  show ?thesis unfolding A.nested_direction_def Let_def comp_def
    by (cases z) (simp_all only: z option.case option.sel band_choice.case block_end_def block_of_def)
qed

lemma ranked:
  assumes post: "Q.ball_post (limit b) ps stop_at"
    and stop: "\<forall>K. stop_at = Some K \<longrightarrow> limit b < Q.layer_volume K"
  shows "rreader.nested_rank reader_mass ps Gr.L M Gr.Go Gr.J2 D den Gr.Gi stop_at = decision b"
proof -
  have r: "radius i \<le> 2*D" if "i \<le> den" for i using grid_cap[OF that, of D] by arith
  have agree: "prefix_weight reader_mass ps (radius i) = rank_weight i"
    if "i \<le> den" "\<not> inc_le stop_at (int (radius i))" for i
    by (rule read_complete(2)[OF post r[OF that(1)] that(2) read])
  interpret R: rreader reader_mass ps bt Gr.L M Gr.Go Gr.J2 D den 0
    by unfold_locales (rule table)
  have inner: "Gr.Gi \<le> Gr.Go" by (rule power_increasing) simp_all
  have eq: "R.wt i = rank_weight i" if "i \<le> den" "\<not> inc_le stop_at (int (R.rad i))" for i
    using agree[OF that(1)] that(2) unfolding grid_def by simp
  note rank = R.nested_rank_prefix[OF inner eq picked]
  have fits: "\<not>inc_le stop_at (int (radius finish_at)) \<longleftrightarrow> end_mass \<le> b"
    by (rule complete_iff_budget[OF post stop r[OF nested_end_le[OF picked]]])
  show ?thesis by (subst rank) (use fits in \<open>auto simp only: grid_def split: if_splits\<close>)
qed

lemma trace:
  assumes post: "Q.ball_post (limit b) ps stop_at"
    and stop: "\<forall>K. stop_at = Some K \<longrightarrow> limit b < Q.layer_volume K"
  shows "cert b ps"
proof -
  have dist: "distinct (map snd ps)" and sort: "sorted (map fst ps)" using post unfolding Q.ball_post_def by blast+
  have facts: "x < N" "Q.\<delta> x = enat (nat d)" if "(d,x) \<in> set ps" for d x
    using post that unfolding Q.ball_post_def by auto
  have sub: "set (map snd ps) \<subseteq> {..<N}" using facts(1) by auto
  have le: "reader_mass!x \<le> mass!x" if dx: "(d,x) \<in> set ps" for d x
  proof -
    obtain p where p: "is_arc_walk Q.A src_id p x" using Q.\<delta>_attained[OF facts(2)[OF dx]] by blast
    have "x = src_id \<or> x \<in> U" using source_front[OF p] A.ball_sub[of "nat (arc_clock p)"] by blast
    then show ?thesis using read by auto
  qed
  have "vol_pts reader_mass ps \<le> vol_pts mass ps"
    unfolding vol_pts_def by (rule sum_list_mono) (use le in auto)
  also have "\<dots> \<le> limit b" using post unfolding Q.ball_post_def vol_pts_def by blast
  finally have vol: "vol_pts reader_mass ps \<le> limit b" .
  show ?thesis unfolding seed_trace_def
  proof (intro conjI dist sort sub vol allI impI)
    show "length ps \<le> limit b" by (rule Q.ball_post_length[OF post]) (use degrees in fastforce)
    show "distinct (map snd (live_records ua ps))" unfolding live_records_def by (rule distinct_map_filter[OF dist])
    show "sorted (map fst (live_records ua ps))" unfolding live_records_def by (rule sorted_filter[OF sort])
    show "set (map snd (live_records ua ps)) \<subseteq> U" using sub unfolding live_records_def mark by auto
  next
    fix j assume r: "j \<le> 2*D" and cheap: "volume (A.ball j) \<le> b"
    have ok: "\<not> inc_le stop_at (int j)" by (rule complete_iff_budget[OF post stop r, THEN iffD2, OF cheap])
    have e: "prefix_ball ps j = Set.insert src_id (A.ball j)" by (rule read_complete(1)[OF post r ok read])
    show "prefix_ball (live_records ua ps) j = A.ball j" unfolding live_prefix[OF sort sub mark] e
      using fresh A.ball_sub[of j] by blast
  qed
qed

lemma wide_charge:
  "a \<le> b \<Longrightarrow> Gr.Go \<le> 8*b \<Longrightarrow> 60*a + 74*Gr.Go + 71 \<le> 652*(b+1)" for a b :: nat
proof -
  assume a: "a \<le> b" and g: "Gr.Go \<le> 8*b"
  have "60*a + 74*Gr.Go + 71 \<le> 60*b + 74*(8*b) + 652"
    by (intro add_le_mono mult_le_mono2 a g) simp
  also have "\<dots> = 652*(b+1)"
    by (simp only: distrib_left mult_1_right mult.assoc[symmetric] distrib_right[symmetric]; simp)
  finally show ?thesis .
qed

lemma wide_spec:
  assumes cert: "cert b (map hrec pts)"
    and post: "Q.ball_post (limit b) (map hrec pts) (if stop then Some (int ik) else None)"
    and cut: "\<forall>K. (if stop then Some (int ik) else None) = Some K \<longrightarrow> limit b < Q.layer_volume K"
    and len: "length reader_mass = N" "M < length bt"
    and bounds: "limit b \<le> B" "2*M+1 \<le> B" "4*Gr.Go*Suc Gr.J2 \<le> B" "D*(4*Gr.Go*Suc Gr.J2) \<le> B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "48*Gr.L < max_snat LENGTH('l)"
    and seed_budget: "Gr.Go \<le> 8*b"
  shows "wnested_rank TYPE('l) reader_mass pts bt Gr.L M (2*M+1) Gr.Go Gr.J2 D den stop ik
    \<le> SPECT (emb (\<lambda>x. decision b = batch_rank_abs x) (lift_acost ((652*(limit b+1)) *m Kcapped)))"
proof -
  interpret R: rreader reader_mass "map hrec pts" bt Gr.L M Gr.Go Gr.J2 D den 0
    by unfold_locales (rule table)
  have records: "length (map hrec pts) \<le> limit b" "vol_pts reader_mass (map hrec pts) \<le> limit b"
    "set (map snd (map hrec pts)) \<subseteq> {..<N}" using cert unfolding seed_trace_def by blast+
  have v: "\<forall>x\<in>set pts. snd x < length reader_mass" using records(3) len(1) by (auto simp: hrec_def)
  have blocks: "Gr.J2 \<le> B"
  proof -
    have "1 * Suc Gr.J2 \<le> 4*Gr.Go*Suc Gr.J2" by (rule mult_le_mono1) simp
    then have "1 * Suc Gr.J2 \<le> B" by (rule order_trans[OF _ bounds(3)])
    then show ?thesis by simp
  qed
  have mb: "M \<le> B" using bounds(2) by arith
  have cb: "R.rconst B" unfolding R.rconst_def add_0_right
    by (intro conjI order_trans[OF records(1) bounds(1)] order_trans[OF records(2) bounds(1)] blocks bounds mb)
  interpret P: cap_word_reader reader_mass "map hrec pts" bt Gr.L M Gr.Go Gr.J2 D den 0 "TYPE('l)" pts B
    by unfold_locales (rule table refl v cb len(2) fit(1), assumption? | use fit(2) in arith)+
  have g: "0 < Gr.Gi" "Gr.Gi \<le> Gr.Go" "Gr.L div Gr.Go = Gr.Gi"
  proof -
    show "0 < Gr.Gi" by simp
    show "Gr.Gi \<le> Gr.Go" by (rule power_increasing) simp_all
    have "Gr.L div Gr.Go = Gr.Gi*Gr.Go div Gr.Go" by (simp only: Gr.nested_widths(4))
    also have "\<dots> = Gr.Gi"
    proof -
      have cancel: "a*c div c = a" if "0 < c" for a c :: nat using that by simp
      show ?thesis by (rule cancel) simp
    qed
    finally show "Gr.L div Gr.Go = Gr.Gi" .
  qed
  note spec = P.nested_rank_spec[OF bounds(2) fit(2) g, where stop=stop and ik=ik]
  have shells: "Gr.Go \<le> 8*limit b" using seed_budget by arith
  show ?thesis by (rule spec_postK[OF spec_moreK[OF spec wide_charge[OF records(1) shells]]])
    (simp only: ranked[OF post cut] eq_commute)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vsearch.vspost_data band_csr.cap_read_any
          vswide.direction vswide.mass_bounds vswide.trace vswide.wide_spec})
  then () else error "Unexpected oracle in the capped trace interface"
\<close>

end
