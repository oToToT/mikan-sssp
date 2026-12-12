section \<open>Choosing a wide cut by scanning a stored list\<close>
theory Deep_Reader
  imports "Mikan_RAM.Reader_Mag" "Mikan_Deep.Deep_Wide" Deep_Audit
begin

context rreader
begin

text \<open>The list has already been restricted to surviving vertices and its
  distances translated by the offset of the wide grid. Its mass is at
  most T. Setting the early exit to T + 1 leaves just the block test.
  Both the deficit lookup and the shell test still use T.\<close>

definition rwide_read :: "rside tick" where
  "rwide_read = do {
     top \<leftarrow> step 1 (T + 1);
     H \<leftarrow> step 1 (8 * top);
     rread H None }"

lemma wide_choice:
  assumes total: "vol_pts mass ps \<le> T" and count: "n = wide_blocks L G e"
  shows "guarded_read (8*(T+1)) None =
    (case choose_wide L T G wt e of
       None \<Rightarrow> Side_More
     | Some i \<Rightarrow> Side_Light (prefix_ball ps (rad i)) (prefix_ball ps (rad (Suc i)))
                        (prefix_band ps (rad i) w))"
proof -
  have no: "\<not> (8*(T+1)+7) div 8 \<le> wt j" for j
    using wt_le[of j] total by presburger
  let ?test = "dy_block L T G wt"
  let ?cut = "\<lambda>k. List.find (band_cut_test L T G wt) [4*G*k+G..<4*G*k+3*G]"
  have first: "guarded_choice (8*(T+1)) = Option.bind (List.find ?test [0..<n])
      (\<lambda>k. map_option (Light_Cut k) (?cut k))"
    unfolding guarded_choice_def by (simp only: no HOL.simp_thms if_False)
  show ?thesis
    unfolding guarded_read_def first choose_wide_def count[symmetric]
    by (cases "List.find ?test [0..<n]") (auto simp: inc_le_def split: option.splits)
qed

theorem rwide_read_spec:
  assumes total: "vol_pts mass ps \<le> T" and count: "n = wide_blocks L G e"
  shows "rabs ps (tval rwide_read) =
    (case choose_wide L T G wt e of
       None \<Rightarrow> Side_More
     | Some i \<Rightarrow> Side_Light (prefix_ball ps (rad i)) (prefix_ball ps (rad (Suc i)))
                        (prefix_band ps (rad i) w))"
  unfolding rwide_read_def tick_simps rread_guarded(1) by (rule wide_choice[OF assms])

lemma rwide_read_time: "ttime rwide_read \<le> 116*q + 145"
  using rread_guarded(2)[where H="8*(T+1)" and inc=None]
  unfolding rwide_read_def tick_simps by linarith

lemma rwide_read_mag:
  assumes C: "rconst B" and H: "8*(T+1) \<le> B"
  shows "tmag rwide_read \<le> B" "mag (tval rwide_read) \<le> B"
  using rread_mag[where H="8*(T+1)" and inc=None, OF C] H
  unfolding rwide_read_def tick_simps tmag_simps mag_simps max.bounded_iff by auto

lemma rwide_read_hit:
  assumes total: "vol_pts mass ps \<le> T" and count: "n = wide_blocks L G e"
    and pos: "0 < L" "0 < G" "0 < T"
    and start: "T < 2^(2^e) * wt 0" and cap: "4 * wt (4*G*n) \<le> T"
  obtains i where "choose_wide L T G wt e = Some i" "G \<le> i" "i + G \<le> 4*G*n"
    "rabs ps (tval rwide_read) = Side_Light (prefix_ball ps (rad i))
       (prefix_ball ps (rad (Suc i))) (prefix_band ps (rad i) w)"
proof -
  have mono: "wt i \<le> wt (Suc i)" for i by (rule wt_mono) simp
  obtain k i where pick: "choose_wide L T G wt e = Some i"
    and k: "k < n" and range: "4*G*k+G \<le> i" "i < 4*G*k+3*G"
    using choose_wide_total[OF pos mono start cap[unfolded count]] count by blast
  have "4*G*Suc k \<le> 4*G*n" by (rule mult_le_mono2) (use k in simp)
  then have bounds: "G \<le> i" "i + G \<le> 4*G*n" using range unfolding mult_Suc_right by linarith+
  show ?thesis by (rule that[OF pick bounds]) (simp only: rwide_read_spec[OF total count] pick option.case)
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name rreader.rwide_read};
  val _ = if null (Thm_Deps.all_oracles @{thms rreader.rwide_read_spec rreader.rwide_read_time
      rreader.rwide_read_mag rreader.rwide_read_hit})
    then () else error "Unexpected oracle in the wide-cut reader";
\<close>

end
