section \<open>Restoring scratch memory and pricing the recursive schedules\<close>
theory Call_Time
  imports "Mikan_Prepare_Call.Prepare_Call_W"
begin
hide_const (open) Correctness.cost

context nested_word_ram
begin

abbreviation "small_ready X cutoff p \<equiv>
    (\<lambda>(x,data). sized_node (scheduled_vertices X) (small_node X) x \<and> region_data cutoff p data)"
abbreviation "large_ready X cutoff p \<equiv>
    (\<lambda>(args,data). complete_shape X args \<and> region_data cutoff p data)"

lemma data_ready:
  "split_memory p W \<Longrightarrow> batch_free p U \<Longrightarrow>
    region_data cutoff p (scale_data cutoff,local_input,batch_input,W,U)"
  unfolding region_data_def by blast

theorem small_call_bound:
  assumes X: "X\<subseteq>V" and inv: "call_inv E c X d" and fit: "B < max_snat LENGTH('l)"
    and mem: "region_data cutoff p data" and cap: "p+small_prepare X \<le> B"
  shows "wsmall_call TYPE('l) parameter_data (scheduled_vertices X) (length (scheduled_vertices X))
    (G.vol X) data \<le> SPECT (emb (small_ready X cutoff (p+small_prepare X))
       (lift_acost (small_prepare X *m Kdrive_node)))"
proof -
  let ?p = "p+small_prepare X"
  obtain W U where eq: "data=(scale_data cutoff,local_input,batch_input,W,U)"
    and W: "split_memory p W" and U: "batch_free p U" using mem unfolding region_data_def by blast
  have m: "build_memory X 1 p (seek_cfg (G.vol X) 2,W)" using W by (simp add: walk_memory_def)
  have f: "8 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)" using wide_room by arith
  note run = spec_weaken[OF build_division[OF X inv subset_refl fit m cap]
       costmult_mono_right[OF drive_parts(4)]]
  have fin: "(case z of (nd,cfg,W') \<Rightarrow> doN {
       A \<leftarrow> wout_seek TYPE('l) cfg;
       RETURN (nd,scale_data cutoff,A,batch_input,W',U) }) \<le>
      SPECT (emb (small_ready X cutoff ?p) (lift_acost (0 *m Kdrive_node)))"
    if h: "sized_node (scheduled_vertices X) (small_node X) (fst z) \<and> build_memory X 1 ?p (snd z)" for z
  proof -
    obtain nd cfg W' where z: "z=(nd,cfg,W')" by (cases z)
    have ok: "sized_node (scheduled_vertices X) (small_node X) nd" "cfg=seek_cfg (G.vol X) (2^1)"
        "split_memory ?p W'" using h[unfolded z walk_memory_def prod.sel] by blast+
    have free: "batch_free ?p U" by (rule batch_later[OF _ U]) simp
    show ?thesis unfolding z prod.case ok(2) seek_inputs(2) nres_bind_left_identity
      by (rule spec_retK, unfold prod.case, rule conjI[OF ok(1) data_ready[OF ok(3) free]])
  qed
  have dep: "(8::nat) = run_depth 1" by simp
  show ?thesis unfolding wsmall_call_def eq prod.case seek_inputs(1) nres_bind_left_identity flat_build_def
    apply (rule spec_assertK[OF f])
    apply (subst listed_region(3)[OF X], subst dep)
    apply (rule spec_bindK[OF run, where b=0, unfolded add_0_right])
    by (rule fin, assumption)
qed

theorem large_call_bound:
  assumes X: "X\<subseteq>V" and inv: "call_inv E c X d" and on: "enabled X"
    and fit: "B < max_snat LENGTH('l)"
    and mem: "region_data cutoff p data" and cap: "p+large_prepare X \<le> B"
  shows "wlarge_call TYPE('l) parameter_data (scheduled_vertices X) (length (scheduled_vertices X))
    (G.vol X) data \<le> SPECT (emb (large_ready X cutoff (p+large_prepare X))
       (lift_acost (large_prepare X *m Kdrive_node)))"
proof -
  let ?p = "p+drive_time X" and ?q = "p+large_prepare X"
  obtain W U where eq: "data=(scale_data cutoff,local_input,batch_input,W,U)"
    and W: "split_memory p W" and U: "batch_free p U" using mem unfolding region_data_def by blast
  have m: "build_memory X Gr.tn p (seek_cfg (G.vol X) (2^Gr.tn),W)"
    using W by (simp add: walk_memory_def)
  have cap': "?p\<le>B" using cap by arith
  have step: "?p \<le> ?q" by arith
  note limits = spec_weaken[OF stopping_limits[OF X on] costmult_mono_right[OF drive_parts(5)]]
  note run = drive_node_bound[OF X inv on fit cap' m U]
  have fin: "(\<lambda>(args,(cfg,W'),U'). doN {
       A \<leftarrow> wout_seek TYPE('l) cfg;
       F \<leftarrow> wout_drive TYPE('l) (drive_cfg X);
       RETURN (args,scale_data cutoff,A,F,W',U') }) z \<le>
      SPECT (emb (large_ready X cutoff ?q) (lift_acost (0 *m Kdrive_node)))"
    if h: "after_drive X p z" for z
  proof -
    obtain args cfg W' U' where z: "z=(args,(cfg,W'),U')" by (cases z) auto
    have ok: "complete_shape X args" "cfg=seek_cfg (G.vol X) (2^Gr.tn)"
        "split_memory ?p W'" "batch_free ?p U'" using h[unfolded z walk_memory_def prod.case prod.sel] by blast+
    have ready: "region_data cutoff ?q (scale_data cutoff,local_input,batch_input,W',U')"
      by (rule data_ready, rule split_memory_mono[OF ok(3) step], rule batch_later[OF step], rule ok(4))
    show ?thesis unfolding z prod.case ok(2) seek_inputs(2) drive_inputs(2) nres_bind_left_identity
      by (rule spec_retK, unfold prod.case, rule conjI, rule ok(1), rule ready)
  qed
  show ?thesis unfolding wlarge_call_def eq prod.case
    apply (rule spec_bindK[OF limits], hypsubst)
    apply (simp only: prod.case seek_inputs(1) drive_inputs(1) nres_bind_left_identity)
    apply (rule spec_bindK[OF run, where b=0, unfolded add_0_right])
    by (rule fin, assumption)
qed

lemmas small_call_llvm = llvm_costed_refinement[OF
  wsmall_call_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] small_call_bound]
lemmas large_call_llvm = llvm_costed_refinement[OF
  wlarge_call_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] large_call_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms small_call_llvm large_call_llvm})
  then () else error "Oracle while preparing a recursive call"
\<close>

end

context nested_word_ram
begin

abbreviation "recursive_requests X \<equiv>
  if enabled X then grid_requests X Gr.en else node_kids (small_node X)"
abbreviation "shape_result X S \<equiv> if enabled X then deep_answer X S else short_answer X S"
abbreviation "short_cost X \<equiv> small_prepare X + 70000*short_units X"
abbreviation "long_cost X \<equiv> large_prepare X + 70000*(inner_units X + wide_units X)"
abbreviation "prepare_price X \<equiv> if enabled X then long_cost X else short_cost X"
abbreviation "split_price X \<equiv> prepare_price X + 500 * G.vol X"
abbreviation "correction_units X \<equiv> (if enabled X then grid_merges X Gr.en + Gr.tn * G.vol X
    else merge_bill G.vol (small_node X) + Gr.tn * G.vol X)"
abbreviation "call_work X price \<equiv> prepare_price X + kid_time price (recursive_requests X)"

text \<open>The multiplier pays for word-level operations and also leaves a bound on
  every row count needed by the merge routines. This second use lets us deduce
  the fit of their indices from a single bound on the root.\<close>

lemma short_charge:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "short_cost X + 500 * G.vol X + 64 * length (node_kids (small_node X)) \<le>
       1000000000 * (merge_bill G.vol (small_node X) + Gr.tn * G.vol X)"
proof -
  note slots = schedule_ordinary[OF X inv M]
  have t: "G.vol X \<le> Gr.tn * G.vol X" using mult_le_mono1[of 1 Gr.tn "G.vol X"] by simp
  have calc: "a + 70000*u + 500*v + 64*k \<le> 1000000000 * (s + w)"
    if "u \<le> s + 17*v" "k \<le> 5*v" "a \<le> 18003000 * w" "v\<le>w" for a u v k s w :: nat
    using that by (simp only: distrib_left; linarith)
  show ?thesis by (rule calc[OF slots small_prepare_limit[OF M, unfolded mult.assoc] t])
qed

lemma long_charge:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and on: "enabled X"
  shows "long_cost X + 500 * G.vol X + 64 * length (grid_requests X Gr.en) \<le>
       1000000000 * (grid_merges X Gr.en + Gr.tn * G.vol X)"
proof -
  have M: "0 < G.vol X" using on by (rule less_le_trans[rotated], simp)
  have t: "G.vol X \<le> Gr.tn * G.vol X" using mult_le_mono1[of 1 Gr.tn "G.vol X"] by simp
  note slots = schedule_grid[OF X inv M]
  have calc: "2+a + 70000*u + 500*v + 64*k \<le> 1000000000 * (s + w)"
    if "u \<le> 2*s + 32*v" "k \<le> 7*v" "a \<le> 80000577 * w" "v\<le>w" "0<v" for a u v k s w :: nat
    using that by (simp only: distrib_left; linarith)
  show ?thesis by (rule calc[OF slots drive_limits(4)[OF X inv on] t M])
qed

lemma split_charge_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
  shows "split_price X + 64 * length (recursive_requests X) \<le> 1000000000 * correction_units X"
  proof (cases "enabled X")
  case True show ?thesis unfolding if_P[OF True] by (rule long_charge[OF X inv True])
next
  case False show ?thesis unfolding if_not_P[OF False] by (rule short_charge[OF X inv M])
qed

lemma short_funded:
  assumes off: "\<not>enabled X" and cap: "p + call_work X price \<le> B"
    and graph: "2 * (mag cst + 5*N + 4) \<le> B"
  shows "p + small_prepare X \<le> B"
    "p + small_prepare X + basic_time price X \<le> B"
    "main_room B (short_units X)"
    "small_prepare X + basic_time price X \<le> call_work X price"
  by (insert cap graph; unfold if_not_P[OF off] distrib_left; linarith)+

lemma large_funded:
  assumes on: "enabled X" and cap: "p + call_work X price \<le> B"
    and graph: "2 * (mag cst + 5*N + 4) \<le> B"
  shows "p + large_prepare X \<le> B"
    "p + large_prepare X + shape_time price X \<le> B"
    "main_room B (inner_units X)" "main_room B (wide_units X)"
    "large_prepare X + shape_time price X \<le> call_work X price"
  by (insert cap graph; unfold if_P[OF on] shape_time_sum distrib_left; linarith)+

end

end
