section \<open>The retry loop at an internal call of the correction\<close>
theory Deep_Loop_W
  imports Deep_Launch_Bill "Mikan_Deep.Deep_Correction_Bill"
begin

text \<open>The bound below uses the stored CSR arrays and the same queue
  and bit table as the band recursion. A factor of four in the range
  bound suffices for both search radii. The allowance is defined on
  the mathematical call tree. Its value is never stored in a word.\<close>

context word_rows
begin

definition loop_limit where
  "loop_limit Q X = (loop_factor Q * region_mass X * bandL) div (bandb * deep_tau)"

lemma loop_limit_paid:
  assumes step: "children s \<noteq> []"
  shows "real (loop_limit Q (piece s)) \<le> deep_loop_work (loop_factor Q) s"
proof -
  have pos: "0 < real bandb * real deep_tau" by (simp add: band_bits_def)
  have t: "loop_limit Q (piece s) * (bandb * deep_tau) \<le>
     loop_factor Q * region_mass (piece s) * bandL"
    unfolding loop_limit_def by (rule div_times_less_eq_dividend)
  show ?thesis
    unfolding deep_loop_work_def if_not_P[OF step] pos_le_divide_eq[OF pos]
    using of_nat_mono[OF t, where 'a=real] by (simp only: of_nat_mult)
qed

end

locale deep_word_call = band_word_ram +
  fixes X :: "nat set" and delta :: nat
  assumes dom: "X \<subseteq> V" "X \<noteq> {}" "call_inv edges c X delta"
    and diam: "2 \<le> delta" "delta \<le> 4*card X" and active: "deep_enabled X"
begin

lemma dmax: "delta \<le> 4*N"
proof -
  have "card X \<le> N" using card_mono[OF _ dom(1)] by simp
  then show ?thesis using diam(2) by linarith
qed

sublocale A: candidate_attempt V ms bL N st to eid cl edges c "delta div 32" delta
    "\<lambda>_ h. h" bb r k w lt btab Tm X "deep_exponent bb"
proof -
  interpret C: candidate_ram V ms bL N st to eid cl edges c "delta div 32" delta
    "\<lambda>_ h. h" bb r k w lt btab Tm by (rule candidate_at[OF diam(1) dmax])
  show "candidate_attempt V ms bL N st to eid cl edges c (delta div 32) delta
    (\<lambda>_ h. h) bb r k w lt btab Tm X"
    by (rule candidate_attempt.intro[OF C.candidate_ram_axioms],
        rule deep_attempt_context.intro[OF C.band_csr_axioms],
        rule deep_attempt_context_axioms.intro[OF dom refl])
qed

lemma enabled: "6 \<le> bb" "((2::nat)^bb)^4 \<le> A.G.vol X"
  using active unfolding deep_enabled_def A.G.vol_def pf by simp_all

lemma shape: "deep_shape_at c X delta = A.assemble_shape (the A.launch_result)"
  unfolding deep_shape_at_def pf A.constructed_shape_def by (rule refl)

lemma ticks_fit:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)"
  shows "A.launch_ticks \<le> loop_limit Q X"
proof -
  have a: "A.SH \<le> Q * Suc (floor_sqrt bL)" using SQ unfolding pf by simp
  have p: "0 < real bb * real ((2::nat)^deep_exponent bb)" using enabled(1) by simp
  note t = A.launch_scale_rate[OF a enabled(1) refl enabled(2), unfolded pos_le_divide_eq[OF p]]
  have "A.launch_ticks * (bb * 2^deep_exponent bb) \<le> loop_factor Q * A.G.vol X * bL"
    using t by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
  then have step: "(A.launch_ticks * (bb * 2^deep_exponent bb)) div (bb * 2^deep_exponent bb) \<le>
    (loop_factor Q * A.G.vol X * bL) div (bb * 2^deep_exponent bb)"
    by (rule div_le_mono)
  have pos: "0 < bb" using enabled(1) by simp
  show ?thesis using step unfolding loop_limit_def pf A.G.vol_def by (simp add: pos)
qed

theorem wloop_bound:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and a: "length a = N" "A.marked a = X"
    and ml: "length ms = N" and C: "BC B" and bt: "Tm < length btab"
    and fit: "(4*B+8)*(4*B+8)*(4*B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and W: "A.rws_ok W" "A.wmag (4*B) (A.xws W)" and R: "A.locate_state (A.locate_cfg,wm) W"
    and bud: "A.ep (A.xws W) + loop_limit Q X \<le> 4*B"
  shows "wlaunch TYPE('l) A.locate_sizes Ps (length Ps) a (A.locate_cfg,wm) \<le>
    SPECT (emb (A.drive_answer A.launch_result Ps a (4*B) (A.ep (A.xws W) + A.launch_ticks))
       (lift_acost (loop_limit Q X *m Klaunch)))"
proof -
  note const = candidate_constants[OF diam(1) dmax C]
  note room = order_trans[OF add_left_mono[OF ticks_fit[OF SQ]] bud]
  show ?thesis by (rule spec_moreK[OF A.wlaunch_bound[OF ps a ml const enabled(1) refl
      enabled(2) bt fit W R room] ticks_fit[OF SQ]])
qed

lemmas wloop_llvm =
  llvm_costed_refinement[OF wlaunch_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wloop_bound]

theorem loop_credits:
  assumes step: "children s \<noteq> []" and at: "piece s = X"
  shows "real (Sum_any (the_acost (loop_limit Q X *m Klaunch))) \<le>
    deep_loop_work (loop_factor Q) s * real (Sum_any (the_acost Klaunch))"
  by (subst sum_credits_mult, subst of_nat_mult, rule mult_right_mono[OF loop_limit_paid[OF step, unfolded at]]) simp

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms deep_word_call.wloop_llvm deep_word_call.shape
      deep_word_call.loop_credits})
  then () else error "Unexpected oracle for a retry loop in the correction"
\<close>

end
