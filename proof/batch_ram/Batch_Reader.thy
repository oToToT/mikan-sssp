section \<open>Reading a budgeted search from a surviving seed set\<close>
theory Batch_Reader
  imports Batch_Grid
begin

text \<open>The cap on growth is essential in the charging argument. On a
  wide search the seed mass already bounds the largest possible deficit.
  Consequently the ordinary block test implies the cap. This also holds
  on a truncated trace as soon as its zero layer is complete.\<close>

lemma batch_cap_free:
  fixes s :: "nat \<Rightarrow> nat"
  assumes budget: "2^e * G^2 \<le> L" and G: "0 < G"
    and mono: "\<And>i j. i \<le> j \<Longrightarrow> s i \<le> s j"
    and start: "T < s 0 * 2^(2^Suc e)"
  shows "capped_block L T G s k = dy_block L T G s k"
proof -
  let ?y = "s (4*G*Suc k)" and ?x = "s (4*G*k)"
  have ty: "T < ?y * 2^(2^Suc e)" by (rule less_le_trans[OF start mult_le_mono1[OF mono]]) simp
  have y: "0 < ?y" using ty by (cases ?y) simp_all
  have d: "bits (T div ?y) \<le> 2^Suc e"
    by (rule bits_le_of_less) (use ty y in \<open>simp add: div_less_iff_less_mult mult_ac\<close>)
  have small: "(2::nat)^e * G \<le> L"
    by (rule order_trans[OF mult_le_mono2 budget]) (use G in \<open>simp add: power2_eq_square\<close>)
  have scale: "deficit T ?y * G \<le> 2^Suc e * G"
    by (rule mult_le_mono1) (use d in \<open>simp add: deficit_def\<close>)
  also have "\<dots> \<le> 12*L" using small by (simp only: power_Suc mult.assoc; arith)
  finally have "?x * (deficit T ?y * G) div (12*L) \<le> ?x * (12*L) div (12*L)"
    by (intro div_le_mono mult_le_mono2)
  also have "\<dots> \<le> ?x" by (cases "L=0") simp_all
  finally show ?thesis unfolding capped_block_def dy_block_def by arith
qed

lemma batch_heavy_test:
  fixes T z :: nat
  shows "((2*T+1)+7) div 8 \<le> z \<longleftrightarrow> T < 4*z"
proof -
  have "((2*T+1)+7) div 8 \<le> z \<longleftrightarrow> ((2*T+1)+7) div 8 < Suc z" by (simp only: less_Suc_eq_le)
  also have "\<dots> \<longleftrightarrow> (2*T+1)+7 < Suc z * 8" by (rule div_less_iff_less_mult) simp
  also have "\<dots> \<longleftrightarrow> T < 4*z" by (simp only: mult_Suc; arith)
  finally show ?thesis .
qed

lemma batch_pick_parts:
  assumes ch: "capped_pick L T G s heavy n = Some z"
  obtains k where "List.find (\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block L T G s k) [0..<n] = Some k"
    "block_of z = k" "k < n"
    "heavy (s (4*G*Suc k)) \<longrightarrow> z = Heavy_Block k"
    "\<not> heavy (s (4*G*Suc k)) \<longrightarrow> (\<exists>i. List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i \<and>
       z = Light_Cut k i)"
proof -
  let ?p = "\<lambda>k. heavy (s (4*G*Suc k)) \<or> capped_block L T G s k"
  obtain k where fk: "List.find ?p [0..<n] = Some k"
    and rest: "(if heavy (s (4*G*Suc k)) then Some (Heavy_Block k)
      else map_option (Light_Cut k) (List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G])) = Some z"
    using ch unfolding capped_pick_def by (cases "List.find ?p [0..<n]") auto
  have kn: "k < n" using fk by (auto simp: find_Some_iff)
  have bk: "block_of z = k" using rest by (auto simp: block_of_def split: if_splits)
  show ?thesis by (rule that[OF fk bk kn]) (use rest in \<open>auto split: if_splits\<close>)
qed

lemma batch_pick_local:
  assumes ch: "capped_pick L T G s heavy n = Some z"
    and same: "\<And>j. j \<le> 4*G*Suc (block_of z) \<Longrightarrow> s' j = s j"
  shows "capped_pick L T G s' heavy n = Some z"
proof -
  let ?p = "\<lambda>s k. heavy (s (4*G*Suc k)) \<or> capped_block L T G s k"
  obtain k where fk: "List.find (?p s) [0..<n] = Some k" and bk: "block_of z = k" and "k < n"
    and hv: "heavy (s (4*G*Suc k)) \<longrightarrow> z = Heavy_Block k"
    and lt: "\<not> heavy (s (4*G*Suc k)) \<longrightarrow> (\<exists>i. List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i \<and>
       z = Light_Cut k i)"
    by (rule batch_pick_parts[OF ch])
  have eq: "s' j = s j" if "j \<le> 4*G*Suc k" for j using same that bk by simp
  have blk: "?p s' j = ?p s j" if "0 \<le> j" "j \<le> k" for j
  proof -
    have "4*G*Suc j \<le> 4*G*Suc k" "4*G*j \<le> 4*G*Suc k"
      using that(2) mult_le_mono2[of "Suc j" "Suc k" "4*G"] mult_le_mono2[of j "Suc k" "4*G"] by simp_all
    then show ?thesis using eq by (simp add: capped_block_def dy_block_def)
  qed
  have fk': "List.find (?p s') [0..<n] = Some k" by (rule find_upt_local[OF fk blk])
  have top: "s' (4*G*Suc k) = s (4*G*Suc k)" by (rule eq) simp
  show ?thesis
  proof (cases "heavy (s (4*G*Suc k))")
    case True then show ?thesis using fk' top hv unfolding capped_pick_def by simp
  next
    case False
    obtain i where fi: "List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i" and z: "z = Light_Cut k i"
      using lt False by blast
    have i: "i < 4*G*k+3*G" using fi by (auto simp: find_Some_iff)
    have tst: "band_cut_test L T G s' j = band_cut_test L T G s j" if "4*G*k+G \<le> j" "j \<le> i" for j
    proof -
      have "j + G \<le> 4*G*Suc k" "Suc j \<le> 4*G*Suc k" "j - G \<le> 4*G*Suc k" "j \<le> 4*G*Suc k" using that i by auto
      then show ?thesis using eq by (simp add: band_cut_test_def dy_shell_def)
    qed
    have fi': "List.find (band_cut_test L T G s') [4*G*k+G..<4*G*k+3*G] = Some i" by (rule find_upt_local[OF fi tst])
    show ?thesis using fk' fi' False top z unfolding capped_pick_def by simp
  qed
qed

context rreader
begin

lemma batch_choice:
  assumes budget: "2^e * G^2 \<le> L" and G: "0 < G" and start: "T < wt 0 * 2^(2^Suc e)"
  shows "tval (rchoose (2*T+1)) = capped_pick L T G wt (\<lambda>z. T < 4*z) n"
  unfolding rchoose_spec(1) guarded_choice_def capped_pick_def
  by (simp only: batch_heavy_test batch_cap_free[where s="\<lambda>j. wt j", OF budget G wt_mono start])

end


text \<open>The two directions may both return a light cut. Keep the mass
  at the end of the chosen block so that the tie is decided exactly as
  in first_light. One further pass of the cursor suffices.\<close>

context rreader
begin

definition tbatch_rank :: "nat \<Rightarrow> int option \<Rightarrow> (band_choice \<times> nat) option tick" where
  "tbatch_rank H stop_at = do {
     ch \<leftarrow> rchoose H;
     (case ch of None \<Rightarrow> tret None
      | Some z \<Rightarrow> do {
          r \<leftarrow> step 6 (D * (4*G*Suc (block_of z)) div S);
          cut \<leftarrow> step 3 (inc_le stop_at (int r));
          a \<leftarrow> adv mass ps r (0,0);
          tret (if cut then None else Some (z,snd a)) }) }"

lemma tbatch_rank_value:
  "tval (tbatch_rank H stop_at) =
    (case tval (rchoose H) of None \<Rightarrow> None | Some z \<Rightarrow>
       if inc_le stop_at (int (rad (block_end G z))) then None else Some (z,wt (block_end G z)))"
  by (cases "tval (rchoose H)") (simp_all add: tbatch_rank_def block_end_def adv0)

lemma tbatch_rank_time: "ttime (tbatch_rank H stop_at) \<le> 98*q + 120"
proof -
  have a: "ttime (adv mass ps r (0,0)) \<le> 6*q + 3" for r
    using adv0(2)[of mass ps r] cnt_le[of ps r] by linarith
  show ?thesis
  proof (cases "tval (rchoose H)")
    case None then show ?thesis using rchoose_spec(2)[of H] by (simp add: tbatch_rank_def)
  next
    case (Some z)
    show ?thesis using rchoose_spec(2)[of H] a[of "rad (4*G*Suc (block_of z))"]
      by (simp only: tbatch_rank_def tick_simps Some option.case; arith)
  qed
qed

lemma tbatch_rank_mag:
  assumes C: "rconst B"
  shows "tmag (tbatch_rank H stop_at) \<le> B"
proof -
  have cb: "q \<le> B" "vol_pts mass ps \<le> B" "n \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B"
    using C by (simp_all add: rconst_def)
  note rc = rchoose_mag[OF C, where H=H]
  show ?thesis
  proof (cases "tval (rchoose H)")
    case None then show ?thesis using rc(1) by (simp add: tbatch_rank_def)
  next
    case (Some z)
    let ?j = "4*G*Suc (block_of z)"
    have bound: "block_of z < n" "\<And>k i. z = Light_Cut k i \<Longrightarrow> i < 4*G*k + 3*G" using rc(2) Some by blast+
    have index: "?j \<le> 4*G*Suc n" using bound(1) by simp
    have zm: "mag z \<le> B"
    proof (cases z)
      case (Heavy_Block k)
      then show ?thesis using bound(1) cb(3) by (simp add: block_of_def)
    next
      case (Light_Cut k i)
      have limit: "4*G*k + 4*G \<le> B" using order_trans[OF index cb(4)]
        by (simp only: Light_Cut block_of_def band_choice.case mult_Suc_right)
      show ?thesis using bound(1) limit cb(3) bound(2)[OF Light_Cut]
        by (simp only: Light_Cut mag_band_choice.simps block_of_def band_choice.case max.bounded_iff; arith)
    qed
    have rm: "rad ?j \<le> B" using rad_mag[OF index] cb(5) by arith
    have wt: "wt ?j \<le> B" by (rule order_trans[OF wt_le cb(2)])
    show ?thesis unfolding tbatch_rank_def tmag_simps tick_simps Some option.case adv0(1) snd_conv
      using rc(1) rm adv0_mag[OF cb(1,2), of "rad ?j"] wt zm
      by (simp add: max.bounded_iff split: if_splits)
  qed
qed

end

ML_val \<open>
  val _ = Deep_Audit.check @{context} @{const_name rreader.tbatch_rank};
  val _ = if null (Thm_Deps.all_oracles @{thms batch_pick_local rreader.batch_choice
      rreader.tbatch_rank_mag rreader.tbatch_rank_time rreader.tbatch_rank_value})
    then () else error "Unexpected oracle in the batched reader";
\<close>

end
