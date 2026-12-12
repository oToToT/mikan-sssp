section \<open>The abstract wide cut and its instruction allowance\<close>
theory Deep_Saved_W
  imports Deep_Visit_W Deep_Wide_Grid_W
begin

context candidate_attempt
begin

text \<open>The machine receives the saved array in translated coordinates.
  The list ps is a witness to its initial search, and is never needed at
  run time. The instruction allowance includes constructing the live
  array, even when the mass test causes an immediate return.\<close>

lemma wsaved_visit:
  assumes ok: "records_ok out P s ps" and s: "s \<in> P" and A: "marked a \<subseteq> P"
    and cap: "4 * G.vol (oriented_ball E c P s out (7*D)) \<le> G.vol P"
    and input: "rebased (6*D) ps = map hrec pts" "length mass = N" "length a = N"
    and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and bt: "Tm < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
  shows "wwide_visit TYPE('l) mass pts btab L (G.vol P) B.bG wide_count D wide_den wide_peel a (2^(2^e))
    \<le> SPECT (emb (\<lambda>x. tval (saved_visit ps a) = (map hrec (fst x), zab (snd x)) \<and>
      rabs (map hrec (fst x)) (zab (snd x)) = wide_side (marked a) wide_peel
        (settled_balls.selected_wide_cut E c P s out (4*D) mass L B.bG e D (marked a)))
       (lift_acost ((125 * length ps + 153) *m Kwide_visit)))"
proof -
  interpret R: rreader mass "rebased (6*D) ps" btab L "G.vol P" B.bG wide_count D wide_den wide_peel
    by (rule saved_reader)
  note bounds = saved_bounds[OF ok C large]
  have sub: "set (map snd ps) \<subseteq> P" using ok unfolding records_ok_def by blast
  have names: "map snd ps = map snd pts"
    using arg_cong[OF input(1), of "map snd"] by (simp only: rebased_snd cutab_hrec)
  have v: "\<forall>x\<in>set pts. snd x < length mass" "\<forall>x\<in>set pts. snd x < length a"
    using sub[unfolded names] P(1) region by (auto simp: input(2,3))
  have tab: "G.vol P < length btab" by (rule le_less_trans[OF bounds(3) bt])
  have fuel: "0 < (2::nat)^(2^e)" by simp
  have fL: "24*L < max_snat LENGTH('l)"
    by (rule le_less_trans[OF wide_levels_bound[OF C]]) (use cube_fit(1)[OF fit] in linarith)
  note visit = R.wwide_visit_bound[OF input(1) v bounds(1) tab fit bounds(2) fL fuel,
    unfolded simb_def rebased_len]
  show ?thesis
    apply (rule spec_postK[OF visit])
    subgoal for x using saved_visit[OF ok s A cap] by (simp only: fst_conv snd_conv; simp)
    done
qed

lemmas wsaved_visit_llvm =
  llvm_costed_refinement[OF wwide_visit_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wsaved_visit]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wsaved_visit_llvm})
  then () else error "Unexpected oracle in the LLVM visit to a stored center"
\<close>

end
