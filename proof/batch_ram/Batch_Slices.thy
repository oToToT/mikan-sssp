section \<open>Extracting a light cut with four scans\<close>
theory Batch_Slices
  imports Batch_Trace
begin

text \<open>The rank already supplies the index of the winning shell.
  Read the four boundaries directly instead of looking for a block
  again. Each scan starts at zero, so ties at the boundary are included
  even if a shell or the peel has zero width.\<close>

definition tbatch_slices :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rside tick" where
  "tbatch_slices mass ps D den i g = do {
     r \<leftarrow> step 1 (D*i div den);
     j \<leftarrow> step 1 (i+1);
     q \<leftarrow> step 1 (D*j div den);
     lo \<leftarrow> step 1 (r-g);
     hi \<leftarrow> step 1 (r+g);
     a \<leftarrow> adv mass ps r (0,0);
     d \<leftarrow> adv mass ps q (0,0);
     l \<leftarrow> adv mass ps lo (0,0);
     h \<leftarrow> adv mass ps hi (0,0);
     tret (RLight (fst a) (fst d) (fst l) (fst h)) }"

lemma tbatch_slices_val:
  "tval (tbatch_slices mass ps D den i g) = batch_slices ps (grid D den i) (grid D den (Suc i)) g"
  by (simp add: tbatch_slices_def batch_slices_def grid_def adv0(1))

lemma tbatch_slices_time:
  "ttime (tbatch_slices mass ps D den i g) \<le> 24*length ps+17"
proof -
  have h: "ttime (adv mass ps r (0,0)) \<le> 6*length ps+3" for r
    by (rule order_trans[OF adv0(2)]) (intro add_le_mono mult_le_mono2 cnt_le order_refl)
  show ?thesis unfolding tbatch_slices_def tick_simps
    using h[of "D*i div den"] h[of "D*(i+1) div den"] h[of "D*i div den-g"] h[of "D*i div den+g"] by arith
qed

definition tbatch_live where
  "tbatch_live ua mass ps D den i g = do {
     kept \<leftarrow> twide_filter ua ps;
     z \<leftarrow> tbatch_slices mass kept D den i g;
     tret (kept,z) }"

lemma tbatch_live_val:
  "tval (tbatch_live ua mass ps D den i g) =
    (live_records ua ps,batch_slices (live_records ua ps) (grid D den i) (grid D den (Suc i)) g)"
  by (simp only: tbatch_live_def twide_filter_eq tick_simps tbatch_slices_val)

lemma tbatch_live_time:
  "ttime (tbatch_live ua mass ps D den i g) \<le> 27*length ps+19"
  using tbatch_slices_time[of mass "live_records ua ps" D den i g] live_records_bounds(1)[of ua ps]
  unfolding tbatch_live_def twide_filter_eq tick_simps by arith

context batch_pair
begin

abbreviation "materialize out ws i \<equiv>
  tbatch_live ua reader_mass (snd (kept out ws)) D (4*G*n) i peel_width"

theorem materialize_spec:
  assumes state: "pair_ok ws" and chosen: "win = Some out" and idx: "choice_of out = Light_Cut l i"
    and cut: "full = Some z"
  defines "v \<equiv> tval (materialize out ws i)"
  shows "rabs (fst v) (snd v) =
    Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U peel_width z)"
    "ttime (materialize out ws i) \<le> 27*(4*retry_mass ws)+19"
proof -
  show "rabs (fst v) (snd v) =
    Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U peel_width z)"
    unfolding v_def tbatch_live_val fst_conv snd_conv by (rule light_slices[OF state chosen idx cut])
  have len: "length (snd (kept out ws)) \<le> mass!src_id + retry_mass ws"
    using saved_trace[OF state, where out=out] unfolding seed_trace_def by blast
  have h: "length (snd (kept out ws)) \<le> 4*retry_mass ws"
    using len debit[OF retry_limits(1)[OF state]] by arith
  show "ttime (materialize out ws i) \<le> 27*(4*retry_mass ws)+19"
    by (rule order_trans[OF tbatch_live_time]) (intro add_le_mono mult_le_mono2 h order_refl)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name tbatch_live};
  val _ = if null (Thm_Deps.all_oracles @{thms batch_pair.materialize_spec tbatch_live_time})
    then () else error "Unexpected oracle in the four scans";
\<close>


context batch_pair
begin

lemma shell_index:
  assumes c: "choice_of out = Light_Cut l i"
  shows "i+1 \<le> 4*G*n"
proof -
  have lim: "block_end G (choice_of out) \<le> 4*G*n"
    by (cases out) (simp_all only: if_False if_True batch_end_le[OF O.picked] batch_end_le[OF I.picked])
  have mid: "i+G \<le> block_end G (choice_of out)"
  proof (cases out rule: bool.exhaust)
    case True
    have z: "O.choice = Light_Cut l i" using c True by simp
    show ?thesis unfolding True if_True by (rule O.light_index(2)[OF z])
  next
    case False
    have z: "I.choice = Light_Cut l i" using c False by simp
    show ?thesis unfolding False if_False by (rule I.light_index(2)[OF z])
  qed
  show ?thesis using lim mid O.G by arith
qed

lemma materialize_fits:
  assumes st: "pair_ok ws" and idx: "choice_of out = Light_Cut l i" and fit: "loop_fits (stamp ws) X"
  shows "i+1 \<le> X" "D*(i+1) \<le> X" "peel_width \<le> D*i div (4*G*n)" "D*i div (4*G*n)+peel_width \<le> X"
    "length (snd (kept out ws)) \<le> X" "vol_pts reader_mass (snd (kept out ws)) \<le> X"
    "set (map snd (snd (kept out ws))) \<subseteq> {..<N}"
proof -
  have lim: "A.scan_fits (stamp ws) (retry_mass ws) X"
    by (rule round_fits(1)[OF fit _ retry_limits(3)[OF st]]) simp
  have g: "4*G*Suc n \<le> X" "D * (4*G*Suc n) \<le> X" using lim unfolding A.scan_fits_def by blast+
  have index: "i+1 \<le> 4*G*Suc n" by (rule order_trans[OF shell_index[OF idx] mult_le_mono2]) simp
  show "i+1 \<le> X" "D*(i+1) \<le> X" by (rule order_trans[OF index g(1)], rule order_trans[OF mult_le_mono2[OF index] g(2)])
  note h = light_grid[OF idx]
  show "peel_width \<le> D*i div (4*G*n)" by (rule h(1)[unfolded grid_def])
  show "D*i div (4*G*n)+peel_width \<le> X" using h(2,4) A.scan_limits(6)[OF lim] unfolding grid_def by arith
  note data = saved_trace[OF st, where out=out, unfolded seed_trace_def]
  show "length (snd (kept out ws)) \<le> X" "vol_pts reader_mass (snd (kept out ws)) \<le> X"
    "set (map snd (snd (kept out ws))) \<subseteq> {..<N}" using data A.scan_limits(2)[OF lim] by (blast intro: order_trans)+
qed

end
end
