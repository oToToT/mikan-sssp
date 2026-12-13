section \<open>Reading the block fixed by a partial search trace\<close>
theory Batch_Reader_W
  imports "Mikan_Batch_Gridwords.Separate_Grids_W" "Mikan_Batch_Grids.Capped_Local" "Mikan_RAM.Audit"
begin

hide_const (open) Correctness.cost

context rreader
begin

lemma batch_choice:
  assumes budget: "2^e * G \<le> L" and G: "0 < G" and start: "T < wt 0 * 2^(2^Suc e)"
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
  val _ = RAM_Audit.check @{context} @{const_name rreader.tbatch_rank};
  val _ = if null (Thm_Deps.all_oracles @{thms batch_pick_local rreader.batch_choice
      rreader.tbatch_rank_mag rreader.tbatch_rank_time rreader.tbatch_rank_value})
    then () else error "Unexpected oracle in the batched reader";
\<close>

lemma batch_end_le:
  assumes ch: "capped_pick L T G s heavy n = Some z"
  shows "block_end G z \<le> 4*G*n"
proof -
  have "block_of z < n" by (rule batch_pick_parts[OF ch]) simp
  then show ?thesis unfolding block_end_def by (rule mult_le_mono2[OF Suc_leI])
qed

context rreader
begin

text \<open>Only completed radii have to agree with the full search.
  We apply locality twice, once from a full answer to the trace,
  and once from a putative early answer back to the full search.\<close>

lemma tbatch_rank_prefix:
  fixes s :: "nat \<Rightarrow> nat"
  assumes budget: "2^e * G \<le> L" and G: "0 < G"
    and start: "T < s 0 * 2^(2^Suc e)"
    and same: "\<And>i. i \<le> 4*G*n \<Longrightarrow> \<not> inc_le stop_at (int (rad i)) \<Longrightarrow> wt i = s i"
    and ch: "capped_pick L T G s (\<lambda>z. T < 4*z) n = Some z"
  shows "tval (tbatch_rank (2*T+1) stop_at) =
    (if inc_le stop_at (int (rad (block_end G z))) then None else Some (z,s (block_end G z)))"
proof -
  let ?complete = "\<lambda>j. \<not> inc_le stop_at (int (rad j))"
  let ?read = "tval (rchoose (2*T+1))"
  have stable: "wt i = s i" if "j \<le> 4*G*n" "?complete j" "i \<le> j" for i j
  proof -
    have "?complete i" using inc_le_mono[of stop_at "int (rad i)" "int (rad j)"] rad_mono[OF that(3)] that(2) by (simp; blast)
    then show ?thesis by (rule same[OF order_trans[OF that(3,1)]])
  qed
  have read: "?read = capped_pick L T G wt (\<lambda>z. T < 4*z) n" if "?complete j" for j
  proof -
    have "wt 0 = s 0" by (rule stable[of 0 0]) (use that in \<open>auto simp: inc_le_def\<close>)
    then show ?thesis by (intro batch_choice[OF budget G]) (simp only: start)
  qed
  show ?thesis
  proof (cases "?complete (block_end G z)")
    case True
    note agree = stable[OF batch_end_le[OF ch] True]
    have found: "?read = Some z"
      unfolding read[OF True] by (rule batch_pick_local[OF ch]) (rule agree[unfolded block_end_def])
    show ?thesis unfolding tbatch_rank_value by (simp only: found option.case if_not_P[OF True] agree[OF order_refl])
  next
    case False
    have cut: "inc_le stop_at (int (rad (block_end G y)))" if r: "?read = Some y" for y
    proof (rule ccontr)
      assume complete: "?complete (block_end G y)"
      note h = r[unfolded read[OF complete]]
      have "capped_pick L T G s (\<lambda>z. T < 4*z) n = Some y"
        by (rule batch_pick_local[OF h]) (rule sym, rule stable[OF batch_end_le[OF h] complete, unfolded block_end_def])
      then have "y = z" using ch by simp
      then show False using False complete by simp
    qed
    show ?thesis unfolding tbatch_rank_value using False by (cases ?read) (simp_all add: cut)
  qed
qed

end

context separate_grids
begin

lemma wide_growth: "tau * G1 \<le> L"
proof -
  have "tau \<le> G1" using depth(1) by arith
  then have "tau * G1 \<le> G1 * G1" by (rule mult_le_mono1)
  then show ?thesis by (simp only: power2_eq_square[symmetric] balances)
qed

lemma wide_rank_spec:
  fixes s :: "nat \<Rightarrow> nat"
  assumes table: "\<And>t. t \<le> M \<Longrightarrow> bt!t = bits t"
    and start: "M < s 0 * 2^(2^Suc e)"
    and same: "\<And>i. i \<le> 4*G1*J1 \<Longrightarrow> \<not> inc_le stop_at (int (grid D (4*G1*J1) i)) \<Longrightarrow>
       prefix_weight mass ps (grid D (4*G1*J1) i) = s i"
    and ch: "capped_pick L M G1 s (\<lambda>z. M < 4*z) J1 = Some z"
  shows "tval (rreader.tbatch_rank mass ps bt L M G1 J1 D (4*G1*J1) (2*M+1) stop_at) =
    (if inc_le stop_at (int (grid D (4*G1*J1) (block_end G1 z))) then None else Some (z,s (block_end G1 z)))"
proof -
  interpret R: rreader mass ps bt L M G1 J1 D "4*G1*J1" "D div (4*J1)"
    by unfold_locales (rule table)
  show ?thesis unfolding grid_def
    by (rule R.tbatch_rank_prefix[OF wide_growth _ start same[unfolded grid_def] ch]) simp
qed

end

subsection \<open>Reading the end mass of a completed block in LLVM\<close>

type_synonym wbatch_answer = "bool \<times> bool \<times> nat \<times> nat \<times> nat"

abbreviation wbatch_answer_assn :: "'l::len2 itself \<Rightarrow> wbatch_answer \<Rightarrow> _ \<Rightarrow> assn" where
  "wbatch_answer_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

definition batch_rank_abs :: "wbatch_answer \<Rightarrow> (band_choice \<times> nat) option" where
  "batch_rank_abs x = (case x of (cut,heavy,k,i,s) \<Rightarrow>
      if cut then None else Some (if heavy then Heavy_Block k else Light_Cut k i,s))"

definition wbatch_rank :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> (wbatch_answer, ecost) nrest" where
  "wbatch_rank TY mass pts btab L tv H G n D S stop ik = doN {
     (found, heavy, k, i) \<leftarrow> wrchoose TY mass pts btab L tv H G n D S;
     MIf found (doN {
       ASSERT (4 < max_snat LENGTH('l) \<and> k + 1 < max_snat LENGTH('l) \<and> 4 * G < max_snat LENGTH('l)
         \<and> 4 * G * (k + 1) < max_snat LENGTH('l));
       k1 \<leftarrow> SPECc2 ''add'' (+) k 1;
       g4 \<leftarrow> SPECc2 ''mul'' (*) 4 G;
       bk \<leftarrow> SPECc2 ''mul'' (*) g4 k1;
       e \<leftarrow> wrad TY D S bk;
       le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) ik e;
       cut \<leftarrow> SPECc2 ''and'' (\<and>) stop le;
       (p,s) \<leftarrow> wadv TY mass pts e (0,0);
       RETURN (cut, heavy, k, i, s) })
     (RETURN (True, False, 0, 0, 0)) }"

sepref_register "wbatch_rank TYPE('l::len2)"

sepref_def wbatch_rank_impl is "uncurry11 (PR_CONST (wbatch_rank TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbatch_answer_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_rank_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

context rreader
begin

lemma wbatch_rank_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and HB: "H \<le> B" and fL: "24 * L < max_snat LENGTH('l)"
  shows "simr (\<lambda>x z. z = batch_rank_abs x) Kd (tbatch_rank H (if stop then Some (int ik) else None))
    (wbatch_rank TYPE('l) mass pts btab L T H G n D S stop ik)"
proof -
  let ?inc = "if stop then Some (int ik) else None"
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B" "n \<le> B"
    using C by (simp_all add: rconst_def)
  note F = fit_facts[OF fit]
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have A0: "wadv TYPE('l) mass pts r (0, 0) \<le> SPECT (emb (\<lambda>y. y = (cnt ps r, prefix_weight mass ps r))
      (lift_acost (ttime (adv mass ps r (0, 0)) *m Ka)))" for r
    using wadv0_simr[OF P V cB(1,2) BM, of r] adv0(1)[of mass ps r] by (simp add: simr_def)
  have RS: "D * a \<le> B \<Longrightarrow> wrad TYPE('l) D S a \<le> SPECT (emb (\<lambda>r. r = D * a div S) (lift_acost blk_rad))" for a
    by (rule wrad_spec) (use BM in simp)
  note bounds = rchoose_mag(2)[where H=H, OF C, rule_format]
  have CH: "wrchoose TYPE('l) mass pts btab L T H G n D S \<le> SPECT (emb (\<lambda>x. tval (rchoose H) = cab x) (lift_acost (ttime (rchoose H) *m Kc)))"
    using wrchoose_simr[OF P V C bt fit HB fL] unfolding simr_def .
  let ?tr = "ttime (rchoose H)"
  have KaKd: "Ka \<le> Kd" using Kp_Ka Kc_Kp Kd_Kc acost_le_trans_nat by blast
  have Kdb: "X \<le> Kp \<Longrightarrow> 1 \<le> m \<Longrightarrow> X \<le> m *m Kd" for X m
  proof -
    assume "X \<le> Kp" "1 \<le> m"
    have "Kp \<le> Kd" using Kc_Kp Kd_Kc by (rule acost_le_trans_nat)
    then have "X \<le> Kd" using \<open>X \<le> Kp\<close> acost_le_trans_nat by blast
    then show ?thesis using \<open>1 \<le> m\<close> by (rule le_nK)
  qed
  have hd: "?tr *m Kc + cost ''if'' 1 \<le> ?tr *m Kd" unfolding Kd_def by (rule pay_branch[OF rchoose_ge])
  show ?thesis unfolding simr_def wbatch_rank_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF CH])
    subgoal premises pc for x
    proof -
      obtain found heavy k i where x: "x = (found, heavy, k, i)" by (metis prod_cases4)
      have ch: "tval (rchoose H) = (if found then Some (if heavy then Heavy_Block k else Light_Cut k i) else None)"
        using pc by (simp add: x cab_def)
      let ?e = "D * (4 * G * (k + 1)) div S"
      have Cb9: "?tr *m Kc + cost ''if'' 1 + blk_b1 + Reader_W.blk_cut \<le> (?tr + 9) *m Kd"
      proof -
        have "?tr *m Kc + cost ''if'' 1 + blk_b1 + Reader_W.blk_cut \<le> ?tr *m Kd + 6 *m Kd + 3 *m Kd"
          by (intro acost_add_mono_nat hd Kdb Kp_blocks) simp_all
        also have "\<dots> = (?tr + 6 + 3) *m Kd" by (simp only: costmult_add_left)
        also have "\<dots> = (?tr + 9) *m Kd" by (simp only: add.assoc) simp
        finally show ?thesis .
      qed
      show ?thesis unfolding x prod.case
        apply (refine_vcg \<open>-\<close>)
        subgoal premises pf
        proof -
          let ?z = "if heavy then Heavy_Block k else Light_Cut k i"
          have cz: "tval (rchoose H) = Some ?z" using ch pf(1) by simp
          have "block_of ?z < n" using bounds[OF cz] by blast
          then have kn: "k < n" by (cases heavy) (simp_all add: block_of_def)
          have kX: "4*G*(k+1) \<le> 4*G*Suc n" using kn by simp
          have DkB: "D * (4*G*(k+1)) \<le> B" using mult_le_mono2[OF kX, of D] cB(4) by linarith
          let ?a = "ttime (adv mass ps ?e (0,0))"
          have result: "tval (tbatch_rank H ?inc) = batch_rank_abs (stop \<and> ik \<le> ?e,heavy,k,i,prefix_weight mass ps ?e)"
            "ttime (tbatch_rank H ?inc) = ?tr + 9 + ?a"
            using cz by (cases heavy; cases stop; simp add: tbatch_rank_def batch_rank_abs_def block_of_def
              inc_le_def adv0 del: mult_Suc_right)+
          have pay: "?tr *m Kc + cost ''if'' 1 + blk_b1 + Reader_W.blk_cut + ?a *m Ka \<le> ttime (tbatch_rank H ?inc) *m Kd"
            unfolding result(2) by (subst costmult_add_left, intro acost_add_mono_nat Cb9 costmult_mono_right KaKd)
          show ?thesis
            apply (rule gwp_use_spec[OF RS[OF DkB]])
            apply hypsubst
            apply (refine_vcg \<open>-\<close>)
            apply (rule gwp_use_spec[OF A0])
            apply hypsubst
            apply (simp only: prod.case)
            apply (refine_vcg \<open>-\<close>)
            apply (rule emb_leI)
            subgoal by (rule result(1))
            apply (rule order_trans[OF _ lift_acost_mono[OF pay]])
            unfolding blk_b1_def Reader_W.blk_cut_def lift_acost_propagate lift_acost_cost
            apply sc_solve
            by (simp add: sym_cost_simps lift_acost_zero)
        qed
        subgoal premises pa
        proof -
          have cz: "tval (rchoose H) = Some (if heavy then Heavy_Block k else Light_Cut k i)"
            using ch pa by simp
          have "block_of (if heavy then Heavy_Block k else Light_Cut k i) < n" using bounds[OF cz] by blast
          then have kn: "k < n" by (cases heavy) (simp_all add: block_of_def)
          have "4*G*(k+1) \<le> 4*G*Suc n" using kn by simp
          then have b4: "4*G*(k+1) < max_snat LENGTH('l)" using cB(3) BM by linarith
          have "4*G \<le> 4*G*(k+1)" by simp
          then have b3: "4*G < max_snat LENGTH('l)" using b4 by linarith
          have b2: "k + 1 < max_snat LENGTH('l)" using kn cB(6) BM by linarith
          have b1: "4 < max_snat LENGTH('l)" using F(4) by linarith
          show ?thesis using b1 b2 b3 b4 by blast
        qed
        subgoal premises pn
        proof -
          have rd: "tval (tbatch_rank H ?inc) = None" "ttime (tbatch_rank H ?inc) = ?tr" using ch pn by (simp_all add: tbatch_rank_def)
          have hn: "?tr *m Kc + cost ''if'' 1 \<le> ttime (tbatch_rank H ?inc) *m Kd" unfolding rd(2) by (rule hd)
          show ?thesis
            apply (rule emb_leI)
            subgoal using rd(1) by (simp add: batch_rank_abs_def)
            apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
            unfolding lift_acost_propagate lift_acost_cost
            apply sc_solve
            by (simp add: sym_cost_simps lift_acost_zero)
        qed
        done
    qed
    done
qed

corollary wbatch_rank_spec:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and HB: "H \<le> B" and fL: "24 * L < max_snat LENGTH('l)"
  shows "wbatch_rank TYPE('l) mass pts btab L T H G n D S stop ik
    \<le> SPECT (emb (\<lambda>x. tval (tbatch_rank H (if stop then Some (int ik) else None)) = batch_rank_abs x) (lift_acost ((98 * q + 120) *m Kd)))"
proof -
  let ?inc = "if stop then Some (int ik) else None"
  have T: "ttime (tbatch_rank H ?inc) *m Kd \<le> (98 * q + 120) *m Kd" using tbatch_rank_time[where H=H] by (rule costmult_mono_left)
  have W: "wbatch_rank TYPE('l) mass pts btab L T H G n D S stop ik
      \<le> SPECT (emb (\<lambda>x. tval (tbatch_rank H ?inc) = batch_rank_abs x) (lift_acost (ttime (tbatch_rank H ?inc) *m Kd)))"
    using wbatch_rank_simr[OF P V C bt fit HB fL] by (simp only: simr_def)
  show ?thesis by (rule spec_weaken[OF W T])
qed

lemmas wbatch_rank_llvm =
  llvm_costed_refinement[OF wbatch_rank_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbatch_rank_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms rreader.wbatch_rank_llvm rreader.tbatch_rank_prefix})
  then () else error "Unexpected oracle in the LLVM batched reader"
\<close>

end
