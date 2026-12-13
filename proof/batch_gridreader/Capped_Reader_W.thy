section \<open>A linear scan of the capped local grid on words\<close>
theory Capped_Reader_W
  imports "Mikan_Batch_LLVM.Batch_Reader_W" "Mikan_Batch_LLVM.Batch_Slices_W"
begin

text \<open>The early exit uses a second mass parameter H, so the local and
  wide grids can share the same capped scan. On the local grid H is T.
  On the wide grid it is twice T plus one. A rejected
  block must contain a new record. This pays for moving the block
  cursor even when many shells are empty.\<close>

context rreader
begin

abbreviation "cap_index k \<equiv> 4*G*k"
abbreviation "cap_heavy H k \<equiv> (H+7) div 8 \<le> wt (cap_index (Suc k))"
abbreviation "cap_accept H k \<equiv> cap_heavy H k \<or> capped_block L T G wt k"
abbreviation "cap_find H k \<equiv> List.find (\<lambda>j. cap_accept H j) [k..<n]"
abbreviation "cap_start k \<equiv> (k,ct (cap_index k),wt (cap_index k),False)"
abbreviation "cap_found k \<equiv> (k,ct (cap_index (Suc k)),wt (cap_index (Suc k)),True)"
abbreviation "cap_result H k \<equiv> (case cap_find H k of None \<Rightarrow> cap_start n | Some j \<Rightarrow> cap_found j)"

lemma cap_skip:
  assumes fail: "\<not> cap_accept H k"
  shows "ct (cap_index k) < ct (cap_index (Suc k))"
proof -
  have "wt (cap_index k) < wt (cap_index (Suc k))"
    using fail unfolding capped_block_def dy_block_def by arith
  then show ?thesis by (rule grow_ct) simp
qed

lemma cap_choice_rule:
  "local_pick L T G wt n = (case cap_find T 0 of None \<Rightarrow> None
     | Some k \<Rightarrow> if cap_heavy T k then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (dy_shell L T wt) [4*G*k+G..<4*G*k+3*G]))"
proof (cases "cap_find T 0")
  case None then show ?thesis by (simp add: capped_pick_def)
next
  case (Some k)
  have hit: "cap_accept T k" using Some by (auto simp: find_Some_iff)
  show ?thesis
  proof (cases "cap_heavy T k")
    case True
    then show ?thesis by (simp add: capped_pick_def Some True del: mult_Suc_right)
  next
    case False
    have dy: "dy_block L T G wt k" using hit False unfolding capped_block_def by blast
    have same: "List.find (band_cut_test L T G wt) [4*G*k+G..<4*G*k+3*G] =
        List.find (dy_shell L T wt) [4*G*k+G..<4*G*k+3*G]"
    proof (rule find_cong)
      fix i assume "i \<in> set [4*G*k+G..<4*G*k+3*G]"
      then have i: "4*G*k+G \<le> i" "i < 4*G*k+3*G" by simp_all
      show "band_cut_test L T G wt i = dy_shell L T wt i"
        by (rule light_block_cut[OF _ dy i]) (rule wt_mono)
    qed simp
    show ?thesis by (simp add: capped_pick_def Some same del: mult_Suc_right)
  qed
qed

end

text \<open>The shell search and extraction need no changes. For the block
  pass, test whether the increment exceeds the old mass. Subtracting
  with saturation avoids forming twice the old mass. A heavy block
  always terminates the scan, even if it fails the cap.\<close>

definition wcapped_hit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (bool,ecost) nrest" where
  "wcapped_hit TY T G L s y df = doN {
     ASSERT (8 < max_snat LENGTH('l) \<and> 12 < max_snat LENGTH('l) \<and> T + 7 < max_snat LENGTH('l)
       \<and> 12 * L < max_snat LENGTH('l) \<and> df * G < max_snat LENGTH('l) \<and> s * (df * G) < max_snat LENGTH('l));
     t7 \<leftarrow> SPECc2 ''add'' (+) T 7;
     t8 \<leftarrow> wdivz t7 8;
     heavy \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) t8 y;
     gain \<leftarrow> wsubz y s;
     cap \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) gain s;
     dg \<leftarrow> SPECc2 ''mul'' (*) df G;
     sdg \<leftarrow> SPECc2 ''mul'' (*) s dg;
     l12 \<leftarrow> SPECc2 ''mul'' (*) 12 L;
     rhs \<leftarrow> wdivz sdg l12;
     thin \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) gain rhs;
     ok \<leftarrow> SPECc2 ''and'' (\<and>) thin cap;
     SPECc2 ''or'' (\<or>) heavy ok }"

sepref_register "wcapped_hit TYPE('l::len2)"
sepref_def wcapped_hit_impl is "uncurry5 (PR_CONST (wcapped_hit TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wcapped_hit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kcapped :: "(char list,nat) acost" where
  "Kcapped = Kbatch_slice + cost ''mul'' 1 + cost ''icmp_sle'' 1 + cost ''and'' 1 + cost ''or'' 1
      + cost ''call'' 1 + blk_dz + blk_sz + (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)"

lemma wfR2_Kcapped: "wfR2 Kcapped"
  by (simp add: Kcapped_def wfR2_Kbatch_slice blk_dz_def blk_sz_def)

lemma capped_ops:
  "Kbatch_slice \<le> Kcapped" "cost ''mul'' 1 \<le> Kcapped" "cost ''icmp_sle'' 1 \<le> Kcapped"
  "cost ''and'' 1 \<le> Kcapped" "cost ''or'' 1 \<le> Kcapped" "cost ''call'' 1 \<le> Kcapped"
  "blk_dz \<le> Kcapped" "blk_sz \<le> Kcapped"
  "cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 \<le> Kcapped"
  unfolding Kcapped_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemmas cpass_le = acost_le_trans_nat[OF slice_parts(2) capped_ops(1)]
lemmas cpass_mul = specc2_K[OF capped_ops(2)]
lemmas cpass_cmp = specc2_K[OF capped_ops(3)]
lemmas cpass_and = specc2_K[OF capped_ops(4)]
lemmas cpass_or = specc2_K[OF capped_ops(5)]
lemmas cpass_add = specc2_K[OF acost_le_trans_nat[OF slice_parts(3) capped_ops(1)]]
lemmas cpass_div = spec_oneK[OF wdivz_spec capped_ops(7)]
lemmas cpass_sub = spec_oneK[OF wsubz_spec capped_ops(8)]
lemmas cpass_rad = spec_oneK[OF wrad_spec acost_le_trans_nat[OF Kp_blocks(9) cpass_le]]
lemmas cpass_tab = spec_oneK[OF wdtab_spec acost_le_trans_nat[OF Kp_blocks(4) cpass_le]]
lemmas cpass_if = mif_K[OF _ _ acost_le_trans_nat[OF Kp_blocks(14) cpass_le]]
lemmas cursor_le = acost_le_trans_nat[OF Kp_Ka cpass_le]

abbreviation "capped_spec P n \<equiv> SPECT (emb P (lift_acost (n *m Kcapped)))"
abbreviation "capped_word y n \<equiv> capped_spec (\<lambda>r. r=y) n"

definition wcapped_step :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wps \<Rightarrow> (wps,ecost) nrest" where
  "wcapped_step TY mass pts bt L T H G D S x = (case x of (k,p,s,hit) \<Rightarrow> doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> k+1 < max_snat LENGTH('l) \<and> 4*G < max_snat LENGTH('l)
       \<and> 4*G*(k+1) < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''add'' (+) k 1;
     g \<leftarrow> SPECc2 ''mul'' (*) 4 G;
     a \<leftarrow> SPECc2 ''mul'' (*) g j;
     r \<leftarrow> wrad TY D S a;
     (p',y) \<leftarrow> wadv TY mass pts r (p,s);
     df \<leftarrow> wdtab bt T y;
     h \<leftarrow> wcapped_hit TY H G L s y df;
     MIf h (RETURN (k,p',y,True)) (RETURN (j,p',y,False)) })"

definition wcapped_loop :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wps \<Rightarrow> (wps,ecost) nrest" where
  "wcapped_loop TY mass pts bt L T H G n D S x = monadic_WHILEIT (\<lambda>_. True)
     (wpcond n) (wcapped_step TY mass pts bt L T H G D S) x"

sepref_register "wcapped_step TYPE('l::len2)" "wcapped_loop TYPE('l::len2)"

sepref_def wcapped_step_impl is "uncurry9 (PR_CONST (wcapped_step TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wps_assn TYPE('l)"
  unfolding PR_CONST_def wcapped_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wcapped_loop_impl is "uncurry10 (PR_CONST (wcapped_loop TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wps_assn TYPE('l)"
  unfolding PR_CONST_def wcapped_loop_def by sepref_solver

locale cap_word_reader = rreader mass ps bt L T G n D S w
  for mass ps bt L T G n D S w +
  fixes TY :: "'l::len2 itself" and pts :: "(nat \<times> nat) list" and B :: nat
  assumes records: "ps = map hrec pts" and indices: "\<forall>x\<in>set pts. snd x < length mass"
    and bounds: "rconst B" and table: "T < length bt"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)" and fL: "24*L < max_snat LENGTH('l)"
begin

lemma sizes: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D*(4*G*Suc n)+w \<le> B"
  "T \<le> B" "n \<le> B" using bounds by (simp_all add: rconst_def)

lemmas fits = fit_facts[OF fit]
lemma bm: "B < max_snat LENGTH('l)" using fits(1) by arith
lemma plus: "T+7 < max_snat LENGTH('l)" using fits(1) sizes(5) by arith

lemma hit_spec:
  assumes H: "H+7 < max_snat LENGTH('l)"
  shows "wcapped_hit TYPE('l) H G L (wt (cap_index k)) (wt (cap_index (Suc k)))
    (dtab bt T (wt (cap_index (Suc k)))) \<le> capped_word (cap_accept H k) 12"
proof -
  let ?s = "wt (cap_index k)" and ?y = "wt (cap_index (Suc k))"
  let ?df = "dtab bt T ?y"
  have g: "G \<le> B" using sizes(3) unfolding mult_Suc_right by arith
  have s: "?s \<le> B" by (rule order_trans[OF wt_le sizes(2)])
  have d: "?df \<le> B" by (rule order_trans[OF dtab_le sizes(5)])
  have hit: "(?y-?s \<le> ?s) = (?y \<le> 2*?s)" by arith
  show ?thesis unfolding wcapped_hit_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use fits(4) H fL fits(2)[OF d g] fits(3)[OF s d g] in arith)
     apply (rule spec_bindK[OF cpass_add], hypsubst)
     apply (rule spec_bindK[OF cpass_div], hypsubst)
     apply (rule spec_bindK[OF cpass_cmp], hypsubst)
     apply (rule spec_bindK[OF cpass_sub], hypsubst)
     apply (rule spec_bindK[OF cpass_cmp], hypsubst)
     apply (rule spec_bindK[OF cpass_mul], hypsubst)+
     apply (rule spec_bindK[OF cpass_div], hypsubst)
     apply (rule spec_bindK[OF cpass_cmp], hypsubst)
     apply (rule spec_bindK[OF cpass_and], hypsubst)
     apply (rule spec_postK[OF cpass_or], simp only: deficit_tab capped_block_def dy_block_def hit)
    by simp
qed

lemma step_bounds:
  assumes k: "k < n"
  shows "k+1 < max_snat LENGTH('l)" "4*G < max_snat LENGTH('l)"
    "4*G*(k+1) < max_snat LENGTH('l)" "D*(4*G*(k+1)) < max_snat LENGTH('l)"
proof -
  have le: "4*G*(k+1) \<le> 4*G*Suc n" using k by simp
  show "k+1 < max_snat LENGTH('l)" "4*G < max_snat LENGTH('l)"
    "4*G*(k+1) < max_snat LENGTH('l)" "D*(4*G*(k+1)) < max_snat LENGTH('l)"
    using le mult_le_mono2[OF le, of D] k sizes(3,4,6) bm by (simp only: mult_Suc_right; arith)+
qed

abbreviation "position k \<equiv> ct (cap_index k)"

lemma capped_step:
  assumes H: "H+7 < max_snat LENGTH('l)" and k: "k < n"
  shows "wcapped_step TYPE('l) mass pts bt L T H G D S (cap_start k) \<le>
     capped_word (if cap_accept H k then cap_found k else cap_start (Suc k))
        (6 * (position (Suc k) - position k) + 21)"
proof -
  have pc: "position k \<le> position (Suc k)" by (rule ct_mono) simp
  note A = adv_spec[OF pc at_ct]
  note W = simr_mono[OF wadv_simr[OF records indices cnt_le at_ct sizes(1,2) bm] cursor_le]
  have adv: "wadv TYPE('l) mass pts (rad (cap_index (Suc k))) (position k,wt (cap_index k)) \<le>
      capped_word (position (Suc k),wt (cap_index (Suc k))) (6 * (position (Suc k) - position k) + 3)"
    by (rule spec_moreK[OF W[unfolded simr_def] A(2), unfolded A(1)])
  have ti: "T div wt (cap_index (Suc k)) < length bt" by (rule le_less_trans[OF div_le_dividend table])
  have eq: "k+1 = Suc k" by simp
  note b = step_bounds[OF k]
  show ?thesis unfolding wcapped_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_assertK, use b fits(4) in arith)
     apply (rule spec_bindK[OF cpass_add], hypsubst)
     apply (rule spec_bindK[OF cpass_mul], hypsubst)+
     apply (rule spec_bindK[OF cpass_rad[OF b(4)]], hypsubst, simp only: eq)
     apply (rule spec_bindK[OF adv], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF cpass_tab[OF ti]], hypsubst)
     apply (rule spec_bindK[OF hit_spec[OF H]], hypsubst)
     apply (rule cpass_if[where n=0])
      apply (rule spec_retK, simp only: if_True)
     apply (rule spec_retK, simp only: if_False)
    by arith
qed

lemma loop_unroll:
  assumes cont: "\<not>hit \<and> k<n \<Longrightarrow> bindT (wcapped_step TYPE('l) mass pts bt L T H G D S (k,p,s,hit)) (wcapped_loop TYPE('l) mass pts bt L T H G n D S) \<le> capped_word y t"
    and exit: "\<not>(\<not>hit \<and> k<n) \<Longrightarrow> (k,p,s,hit) = y"
  shows "wcapped_loop TYPE('l) mass pts bt L T H G n D S (k,p,s,hit) \<le> capped_word y (1+(1+(t+1)))"
proof -
  have call: "SPECT [() \<mapsto> cost ''call'' 1] \<le> capped_word () 1"
    by (rule spec_oneK[OF _ capped_ops(6)]) (simp add: lift_acost_cost one_enat_def SPECT_single_emb')
  note guard = spec_oneK[OF wpcond_spec[unfolded SPECT_single_emb'] capped_ops(9)]
  show ?thesis unfolding wcapped_loop_def
    apply (subst monadic_WHILEIT_unfold)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_assertK, simp)
    apply (rule spec_bindK[OF guard], hypsubst)
    apply (rule cpass_if)
     apply (rule cont[unfolded wcapped_loop_def], assumption)
    by (rule spec_retK, rule exit, assumption)
qed

lemma loop_final:
  assumes exit: "hit \<or> n \<le> k"
  shows "wcapped_loop TYPE('l) mass pts bt L T H G n D S (k,p,s,hit) \<le> capped_word (k,p,s,hit) 3"
  apply (rule spec_moreK)
   apply (rule loop_unroll[where t=0])
    apply (use exit in auto)
  done

lemma loop_bound:
  assumes H: "H+7 < max_snat LENGTH('l)" and k: "k \<le> n"
  shows "wcapped_loop TYPE('l) mass pts bt L T H G n D S (cap_start k) \<le> capped_word (cap_result H k) (30*(q - position k)+27)"
  using k
proof (induction "n-k" arbitrary: k rule: less_induct)
  case less
  show ?case
  proof (cases "k < n")
    case False
    have eq: "k=n" using False less.prems by arith
    have endpt: "cap_result H n = cap_start n" by simp
    show ?thesis unfolding eq endpt by (rule spec_moreK[OF loop_final]) simp_all
  next
    case k: True
    have find: "cap_find H k = (if cap_accept H k then Some k else cap_find H (Suc k))"
      by (subst upt_conv_Cons[OF k]) simp
    have pc: "position k \<le> position (Suc k)" by (rule ct_mono) simp
    have last: "position (Suc k) \<le> q" by (rule cnt_le)
    let ?u = "if cap_accept H k then cap_found k else cap_start (Suc k)"
    let ?t = "if cap_accept H k then 3 else 30*(q - position (Suc k))+27"
    have tail: "wcapped_loop TYPE('l) mass pts bt L T H G n D S ?u \<le> capped_word (cap_result H k) ?t"
    proof (cases "cap_accept H k")
      case True
      show ?thesis unfolding find if_P[OF True] option.case by (rule loop_final) simp
    next
      case False
      have dec: "n - Suc k < n - k" using k by arith
      show ?thesis unfolding find if_not_P[OF False] by (rule less.hyps[OF dec Suc_leI[OF k]])
    qed
    show ?thesis
      apply (rule spec_moreK)
       apply (rule loop_unroll)
        apply (rule spec_bindK[OF capped_step[OF H k]], hypsubst, rule tail)
       apply (use k in fastforce)
      using pc last cap_skip[of H k] by (split if_split; arith)
  qed
qed

lemma first_scan:
  "wadv TYPE('l) mass pts r (0,0) \<le> capped_word (cnt ps r,prefix_weight mass ps r) (6*q+3)"
proof -
  note C = simr_mono[OF wadv0_simr[OF records indices sizes(1,2) bm, where r=r] cursor_le]
  have t: "ttime (adv mass ps r (0,0)) \<le> 6*q+3" using adv0(2)[of mass ps r] cnt_le[of ps r] by arith
  show ?thesis using spec_moreK[OF C[unfolded simr_def] t] by (simp only: adv0(1))
qed

end

definition wcapped_shell :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wch,ecost) nrest" where
  "wcapped_shell TY mass pts bt L T G D S k = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 4*G < max_snat LENGTH('l)
       \<and> 4*G*k < max_snat LENGTH('l) \<and> 4*G*k+G < max_snat LENGTH('l) \<and> 3*G < max_snat LENGTH('l)
       \<and> 4*G*k+3*G < max_snat LENGTH('l));
     g4 \<leftarrow> SPECc2 ''mul'' (*) 4 G;
     m \<leftarrow> SPECc2 ''mul'' (*) g4 k;
     a \<leftarrow> SPECc2 ''add'' (+) m G;
     ra \<leftarrow> wrad TY D S a;
     (pa,sa) \<leftarrow> wadv TY mass pts ra (0,0);
     g3 \<leftarrow> SPECc2 ''mul'' (*) 3 G;
     e \<leftarrow> SPECc2 ''add'' (+) m g3;
     (i,p,s,hit) \<leftarrow> wspass TY mass pts bt L T D S e (a,pa,sa,False);
     RETURN (hit,False,k,i) }"

sepref_register "wcapped_shell TYPE('l::len2)"
sepref_def wcapped_shell_impl is "uncurry8 (PR_CONST (wcapped_shell TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wch_assn TYPE('l)"
  unfolding PR_CONST_def wcapped_shell_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context cap_word_reader
begin

abbreviation "cap_shell k \<equiv>
  map_option (Light_Cut k) (List.find (dy_shell L T wt) [4*G*k+G..<4*G*k+3*G])"

lemma shell_spec:
  assumes k: "k < n"
  shows "wcapped_shell TYPE('l) mass pts bt L T G D S k \<le>
    capped_spec (\<lambda>x. cab x = cap_shell k) (46*q+52)"
proof -
  let ?a = "4*G*k+G" and ?e = "4*G*k+3*G"
  let ?s = "(?a,ct ?a,wt ?a,False)"
  have ae: "?a \<le> ?e" by simp
  have e: "?e \<le> 4*G*Suc n" using mult_le_mono2[OF less_imp_le[OF k], of "4*G"]
    unfolding mult_Suc_right by arith
  have eb: "?e < max_snat LENGTH('l)" using e sizes(3) bm by arith
  have da: "D*?a < max_snat LENGTH('l)" using mult_le_mono2[OF order_trans[OF ae e], of D] sizes(4) bm by arith
  have init: "SI ?a ?e (sab ?s)" using ae by (simp add: sab_def SI_def cnt_le)
  note W = simr_mono[OF wspass_simr[OF records indices bounds table fit fL e init] cpass_le]
  have s: "sab ?s = (?a,ct ?a,wt ?a,None)" by (simp add: sab_def)
  note C = spec_moreK[OF W[unfolded simr_def s] spass_spec(2)[OF ae]]
  have pass: "wspass TYPE('l) mass pts bt L T D S ?e ?s \<le>
     capped_spec (\<lambda>y. snd (snd (snd (sab y))) = List.find (dy_shell L T wt) [?a..<?e]) (40*q+43)"
    by (rule spec_postK[OF C]) (use spass_spec(1)[OF ae] in metis)
  show ?thesis unfolding wcapped_shell_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use eb step_bounds(2)[OF k] fits(4) in arith)
     apply (rule spec_bindK[OF cpass_mul], hypsubst)+
     apply (rule spec_bindK[OF cpass_add], hypsubst)
     apply (rule spec_bindK[OF cpass_rad[OF da]], hypsubst)
     apply (rule spec_bindK[OF first_scan], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF cpass_mul], hypsubst)
     apply (rule spec_bindK[OF cpass_add], hypsubst)
     apply (rule spec_bindK[OF pass, where b=0])
     apply (simp only: case_prod_unfold)
     apply (rule spec_retK)
     apply (simp only: sab_def cab_def case_prod_unfold fst_conv snd_conv)
     apply (metis option.map if_True if_False)
    by arith
qed

end

definition wcapped_pick :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wps \<Rightarrow> (wch,ecost) nrest" where
  "wcapped_pick TY mass pts bt L T G D S x = (case x of (k,p,s,hit) \<Rightarrow>
    MIf hit (doN {
       ASSERT (8 < max_snat LENGTH('l) \<and> T+7 < max_snat LENGTH('l));
       h \<leftarrow> SPECc2 ''add'' (+) T 7;
       t \<leftarrow> wdivz h 8;
       heavy \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) t s;
       MIf heavy (RETURN (True,True,k,0)) (wcapped_shell TY mass pts bt L T G D S k) })
      (RETURN (False,False,0,0)))"

definition wcapped_choose :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wch,ecost) nrest" where
  "wcapped_choose TY mass pts bt L T G n D S = doN {
    (p,s) \<leftarrow> wadv TY mass pts 0 (0,0);
    result \<leftarrow> wcapped_loop TY mass pts bt L T T G n D S (0,p,s,False);
    wcapped_pick TY mass pts bt L T G D S result }"

sepref_register "wcapped_pick TYPE('l::len2)" "wcapped_choose TYPE('l::len2)"

sepref_def wcapped_pick_impl is "uncurry8 (PR_CONST (wcapped_pick TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wch_assn TYPE('l)"
  unfolding PR_CONST_def wcapped_pick_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wcapped_choose_impl is "uncurry8 (PR_CONST (wcapped_choose TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wch_assn TYPE('l)"
  unfolding PR_CONST_def wcapped_choose_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context cap_word_reader
begin

abbreviation "cap_answer \<equiv> local_pick L T G wt n"

lemma pick_spec:
  "wcapped_pick TYPE('l) mass pts bt L T G D S (cap_result T 0) \<le>
    capped_spec (\<lambda>x. cab x = cap_answer) (46*q+57)"
proof (cases "cap_find T 0")
  case None
  show ?thesis unfolding cap_choice_rule None option.case wcapped_pick_def prod.case
    apply (rule spec_moreK, rule cpass_if[where n=0])
      apply blast
     apply (rule spec_retK, simp add: cab_def)
    by arith
next
  case (Some k)
  have kn: "k < n" using Some by (auto simp: find_Some_iff)
  show ?thesis unfolding cap_choice_rule Some option.case wcapped_pick_def prod.case
    apply (rule spec_moreK, rule cpass_if)
      apply (rule spec_assertK, use fits(4) plus in arith)
      apply (rule spec_bindK[OF cpass_add], hypsubst)
      apply (rule spec_bindK[OF cpass_div], hypsubst)
      apply (rule spec_bindK[OF cpass_cmp], hypsubst)
      apply (rule cpass_if[where n="46*q+52"])
       apply (rule spec_retK, simp add: cab_def)
      apply (rule spec_postK[OF shell_spec[OF kn]], simp)
     apply blast
    by arith
qed

lemma choose_spec:
  "wcapped_choose TYPE('l) mass pts bt L T G n D S \<le>
    capped_spec (\<lambda>x. cab x = cap_answer) (82*q+87)"
proof -
  have start: "(0,cnt ps 0,prefix_weight mass ps 0,False) = cap_start 0" by simp
  show ?thesis unfolding wcapped_choose_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF first_scan], hypsubst, simp only: prod.case start)
     apply (rule spec_bindK[OF loop_bound[OF plus zero_le]], hypsubst)
     apply (rule pick_spec)
    by arith
qed

end

text \<open>A truncated trace can decide a cut only after the last
  radius of its block has been completed. The remaining four scans
  are needed only for light answers.\<close>

definition wcapped_emit :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat
    \<Rightarrow> grid_config \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wch \<Rightarrow> (wrs,ecost) nrest" where
  "wcapped_emit TY mass pts D cfg stop ik x =
    (case cfg of (G,n,S,w) \<Rightarrow> case x of (found,heavy,k,i) \<Rightarrow>
     MIf found (doN {
       ASSERT (4 < max_snat LENGTH('l) \<and> k+1 < max_snat LENGTH('l) \<and> 4*G < max_snat LENGTH('l)
         \<and> 4*G*(k+1) < max_snat LENGTH('l));
       j \<leftarrow> SPECc2 ''add'' (+) k 1;
       g \<leftarrow> SPECc2 ''mul'' (*) 4 G;
       a \<leftarrow> SPECc2 ''mul'' (*) g j;
       r \<leftarrow> wrad TY D S a;
       le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) ik r;
       cut \<leftarrow> SPECc2 ''and'' (\<and>) stop le;
       MIf cut (RETURN (False,False,0,0,0,0))
         (MIf heavy (RETURN (False,True,0,0,0,0)) (wbatch_slices TY mass pts D S i w)) })
       (RETURN (False,False,0,0,0,0)))"

definition wcap_read :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> (wrs,ecost) nrest" where
  "wcap_read TY mass pts bt L T D cfg stop ik = (case cfg of (G,n,S,w) \<Rightarrow> doN {
     answer \<leftarrow> wcapped_choose TY mass pts bt L T G n D S;
     wcapped_emit TY mass pts D (G,n,S,w) stop ik answer })"

sepref_register "wcapped_emit TYPE('l::len2)" "wcap_read TYPE('l::len2)"

sepref_def wcapped_emit_impl is "uncurry6 (PR_CONST (wcapped_emit TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wch_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wcapped_emit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wcap_read_impl is "uncurry8 (PR_CONST (wcap_read TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wcap_read_def by sepref_solver

context cap_word_reader
begin

definition cap_cursor where
  "cap_cursor stop_at = (case cap_answer of
      None \<Rightarrow> RMore
    | Some z \<Rightarrow> if inc_le stop_at (int (rad (block_end G z))) then RMore else
        (case z of Heavy_Block k \<Rightarrow> RHeavy
          | Light_Cut k i \<Rightarrow> batch_slices ps (rad i) (rad (Suc i)) w))"

lemma light_bounds:
  assumes chosen: "cap_answer = Some (Light_Cut k i)" and small: "w \<le> rad G"
  shows "i+1 \<le> B" "D*(i+1) \<le> B" "w \<le> rad i" "rad i + w \<le> B"
proof -
  note part = local_pick_light[OF chosen]
  have bk: "4*G*Suc k \<le> 4*G*Suc n" by (rule mult_le_mono2) (use part(2) in simp)
  have j: "i+1 \<le> 4*G*Suc n" using part(4) bk unfolding mult_Suc_right by arith
  show "i+1 \<le> B" "D*(i+1) \<le> B" using j sizes(3,4) mult_le_mono2[OF j, of D] by arith+
  show "w \<le> rad i" by (rule order_trans[OF small rad_mono]) (use part(3) in arith)
  show "rad i + w \<le> B" using rad_mag[where x=i] j sizes(4) by arith
qed

lemma slices:
  assumes chosen: "cap_answer = Some (Light_Cut k i)" and small: "w \<le> rad G"
  shows "wbatch_slices TYPE('l) mass pts D S i w \<le>
    capped_spec (\<lambda>x. zab x = batch_slices ps (rad i) (rad (Suc i)) w) (24*q+17)"
proof -
  note spec = simr_mono[OF wbatch_slices_simr[OF records indices sizes(1,2) bm light_bounds[OF chosen small]] capped_ops(1)]
  show ?thesis using spec_moreK[OF spec[unfolded simr_def] tbatch_slices_time]
    by (simp only: tbatch_slices_val grid_def)
qed

lemma emit_spec:
  fixes stop :: bool and ik :: nat
  assumes got: "cab x = cap_answer" and small: "w \<le> rad G"
  defines "stop_key \<equiv> if stop then Some (int ik) else None"
  shows "wcapped_emit TYPE('l) mass pts D (G,n,S,w) stop ik x \<le>
    capped_spec (\<lambda>y. zab y = cap_cursor stop_key) (24*q+26)"
proof -
  obtain f h k i where x: "x = (f,h,k,i)" by (cases x)
  let ?z = "if h then Heavy_Block k else Light_Cut k i"
  let ?cut = "stop \<and> ik \<le> rad (cap_index (Suc k))"
  show ?thesis
  proof (cases f)
    case False
    have ch: "cap_answer = None" using got by (simp add: x False cab_def)
    show ?thesis unfolding x False wcapped_emit_def prod.case
      apply (rule spec_moreK, rule cpass_if[where n=0])
        apply (use False in blast)
       apply (rule spec_retK, simp add: cap_cursor_def ch zab_def)
      by arith
  next
    case True
    have ch: "cap_answer = Some ?z" using got by (simp add: x True cab_def)
    have kn: "k < n"
    proof -
      have "block_of ?z < n" by (rule batch_pick_parts[OF ch]) simp
      then show ?thesis by (cases h) (simp_all add: block_of_def)
    qed
    have bk: "block_end G ?z = cap_index (Suc k)" by (cases h) (simp_all add: block_end_def block_of_def)
    have hit: "inc_le stop_key (int (rad (cap_index (Suc k)))) = ?cut"
      by (cases stop) (simp_all add: stop_key_def inc_le_def)
    have eq: "cap_cursor stop_key = (if ?cut then RMore else
          if h then RHeavy else batch_slices ps (rad i) (rad (Suc i)) w)"
      unfolding cap_cursor_def ch option.case bk hit by (cases h) simp_all
    have lt: "cap_answer = Some (Light_Cut k i)" if "\<not>h" using ch that by simp
    note b = step_bounds[OF kn]
    have j: "k+1 = Suc k" by simp
    show ?thesis unfolding x True wcapped_emit_def prod.case eq
      apply (rule spec_moreK, rule cpass_if)
        apply (rule spec_assertK, use b fits(4) in arith)
        apply (rule spec_bindK[OF cpass_add], hypsubst)
        apply (rule spec_bindK[OF cpass_mul], hypsubst)+
        apply (rule spec_bindK[OF cpass_rad[OF b(4)]], hypsubst, simp only: j)
        apply (rule spec_bindK[OF cpass_cmp], hypsubst)
        apply (rule spec_bindK[OF cpass_and], hypsubst)
        apply (rule cpass_if[where n="(24*q+17)+1"])
         apply (rule spec_retK, simp add: zab_def)
        apply (rule cpass_if)
         apply (rule spec_retK, simp add: zab_def)
        apply (rule spec_postK[OF slices[OF lt small]], assumption, simp)
        apply (use True in blast)
       apply (use True in blast)
      by arith
  qed
qed

theorem read_spec:
  assumes small: "w \<le> rad G"
  shows "wcap_read TYPE('l) mass pts bt L T D (G,n,S,w) stop ik \<le>
    capped_spec (\<lambda>y. zab y = cap_cursor (if stop then Some (int ik) else None)) (106*q+113)"
  unfolding wcap_read_def prod.case
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF choose_spec])
   apply (rule emit_spec[OF _ small], assumption)
  by arith

lemmas read_llvm =
  llvm_costed_refinement[OF wcap_read_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] read_spec]

end

context band_csr
begin

definition cap_offsets where
  "cap_offsets T ps stop_at = (case cap_choice T ps of
      None \<Rightarrow> RMore
    | Some z \<Rightarrow> if inc_le stop_at (int (cap_rad (block_end Gr.G0 z))) then RMore else
        (case z of Heavy_Block k \<Rightarrow> RHeavy
          | Light_Cut k i \<Rightarrow> batch_slices ps (cap_rad i) (cap_rad (Suc i)) cap_peel))"

lemma cap_offsets_read:
  "rabs ps (cap_offsets T ps stop_at) = cap_read T ps stop_at"
proof (cases "cap_choice T ps")
  case None then show ?thesis by (simp add: cap_offsets_def cap_read_def rabs_def)
next
  case (Some z)
  have complete: "rabs ps (case z of Heavy_Block k \<Rightarrow> RHeavy
        | Light_Cut k i \<Rightarrow> batch_slices ps (cap_rad i) (cap_rad (Suc i)) cap_peel) =
     (case z of Heavy_Block k \<Rightarrow> Side_Heavy | Light_Cut k i \<Rightarrow>
        Side_Light (prefix_ball ps (cap_rad i)) (prefix_ball ps (cap_rad (Suc i))) (prefix_band ps (cap_rad i) cap_peel))"
  proof (cases z)
    case (Heavy_Block k)
    then show ?thesis by (simp add: rabs_def)
  next
    case (Light_Cut k i)
    have g: "Gr.G0 \<le> i" using local_pick_light(3)[OF Some[unfolded Light_Cut]] by arith
    have low: "cap_peel \<le> cap_rad i" unfolding grid_def by (intro div_le_mono mult_le_mono2 g)
    show ?thesis unfolding Light_Cut band_choice.case by (rule slice_sets[OF low])
  qed
  show ?thesis unfolding cap_offsets_def cap_read_def Some option.case
    by (cases "inc_le stop_at (int (cap_rad (block_end Gr.G0 z)))")
       (simp add: rabs_def, simp only: if_False complete)
qed

theorem wcap_offsets_spec:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rreader.rconst mass ps T Gr.G0 Gr.N0 D cap_peel B"
    and bt: "T < length bt" "\<And>x. x \<le> T \<Longrightarrow> bt!x = bits x"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "24*L < max_snat LENGTH('l)"
  shows "wcap_read TYPE('l) mass pts bt L T D (grid_words D Gr.G0 Gr.N0) stop ik \<le>
    capped_spec (\<lambda>y. zab y = cap_offsets T ps (if stop then Some (int ik) else None)) (106*length ps+113)"
proof -
  interpret R: cap_word_reader mass ps bt L T Gr.G0 Gr.N0 D cap_shells cap_peel "TYPE('l)" pts B
    by unfold_locales (rule bt P V C fit, assumption?)+
  have g: "cap_peel \<le> R.rad Gr.G0" by simp
  have peel: "D div (4*Gr.N0) = cap_peel" by (simp add: mult_ac)
  show ?thesis unfolding peel cap_offsets_def grid_def
    by (rule R.read_spec[OF g, unfolded R.cap_cursor_def])
qed

theorem wcap_read_spec:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rreader.rconst mass ps T Gr.G0 Gr.N0 D cap_peel B"
    and bt: "T < length bt" "\<And>x. x \<le> T \<Longrightarrow> bt!x = bits x"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "24*L < max_snat LENGTH('l)"
  shows "wcap_read TYPE('l) mass pts bt L T D (grid_words D Gr.G0 Gr.N0) stop ik \<le>
    capped_spec (\<lambda>y. rabs ps (zab y) = cap_read T ps (if stop then Some (int ik) else None)) (106*length ps+113)"
  apply (rule spec_postK[OF wcap_offsets_spec[OF P V C bt fit]], assumption)
  subgoal premises p for x
    by (rule trans[OF arg_cong[where f="rabs ps", OF p] cap_offsets_read])
  done

lemmas wcap_read_llvm =
  llvm_costed_refinement[OF wcap_read_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wcap_read_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_csr.wcap_read_llvm band_csr.wcap_offsets_spec
      separate_grids.wide_rank_spec wfR2_Kcapped}) then () else error "Unexpected oracle in capped reader"
\<close>

end
