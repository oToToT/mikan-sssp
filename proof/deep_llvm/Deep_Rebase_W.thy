section \<open>Translating a search record array in place\<close>
theory Deep_Rebase_W
  imports "Mikan_Deep_RAM.Deep_Rebase" "Mikan_RAM_LLVM.Band_W"
begin

definition shift_record :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat \<times> nat" where
  "shift_record a x = (fst x - a, snd x)"

lemma shifted_records:
  "rebased a (map hrec xs) = map hrec (map (shift_record a) xs)"
  by (induction xs) (auto simp: rebased_def hrec_def shift_record_def nat_diff_distrib' split: prod.splits)

definition wrebase_step :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> ((nat \<times> nat) list,ecost) nrest" where
  "wrebase_step a i pts = doN {
     (k,v) \<leftarrow> mop_dnth pts i;
     d \<leftarrow> wsubz k a;
     mop_dset pts i (d,v) }"

definition wrebase :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    ((nat \<times> nat) list,ecost) nrest" where
  "wrebase TY a pts = doN {
     n \<leftarrow> mop_dlen pts;
     wfor TY 0 n (wrebase_step a) pts }"

sepref_register "wrebase TYPE('l::len2)"

sepref_def wrebase_impl is "uncurry (PR_CONST (wrebase TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wrebase_def wrebase_step_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Krebase_step :: "(char list,nat) acost" where
  "Krebase_step = mop_array_nth_cost + (blk_sz + mop_array_upd_cost)"

definition Krebase :: "(char list,nat) acost" where
  "Krebase = Krebase_step + for_it_cost + for_exit_cost"

lemma wfR2_Krebase_step: "wfR2 Krebase_step"
  by (simp add: Krebase_step_def blk_sz_def)

lemma wfR2_Krebase: "wfR2 Krebase"
  by (simp add: Krebase_def for_it_cost_def for_exit_cost_def wfR2_Krebase_step)

lemma wrebase_step_spec:
  assumes i: "i < length xs"
  shows "wrebase_step a i xs \<le> SPECT (emb (\<lambda>r. r = xs[i := shift_record a (xs!i)]) (lift_acost Krebase_step))"
proof -
  obtain k v where e: "xs ! i = (k,v)" by (cases "xs ! i")
  show ?thesis
    unfolding wrebase_step_def Krebase_step_def
    apply (rule spec_bind[OF dnth_spec[OF i]], hypsubst)
    apply (simp only: e prod.case shift_record_def fst_conv snd_conv)
    apply (rule spec_bind[OF wsubz_spec], hypsubst)
    unfolding mop_dset_def by (simp add: i)
qed

lemma rebase_update:
  fixes xs :: "'a list" and f :: "'a \<Rightarrow> 'a"
  assumes i: "i < length xs"
  defines "p \<equiv> map f (take i xs) @ drop i xs"
  shows "i < length p" "p[i := f (p!i)] = map f (take (Suc i) xs) @ drop (Suc i) xs"
proof -
  let ?l = "map f (take i xs)"
  have len: "length ?l = i" using i by simp
  have part: "p = ?l @ xs!i # drop (Suc i) xs"
    unfolding p_def by (simp only: Cons_nth_drop_Suc[OF i])
  show "i < length p" by (simp only: part length_append len, simp)
  have at_i: "p!i = xs!i" by (simp add: part nth_append len i)
  show "p[i := f (p!i)] = map f (take (Suc i) xs) @ drop (Suc i) xs"
    apply (subst at_i)
    unfolding part take_Suc_conv_app_nth[OF i]
    using list_update_length[of ?l "xs!i" "drop (Suc i) xs" "f (xs!i)"]
    by (simp only: len map_append list.map append_assoc append_Cons append_Nil)
qed

lemma wrebase_spec:
  assumes n: "length pts < max_snat LENGTH('l::len2)"
  shows "wrebase TYPE('l) a pts \<le>
     SPECT (emb (\<lambda>r. r = map (shift_record a) pts) (lift_acost ((7 * length pts + 1) *m Krebase)))"
proof -
  let ?f = "shift_record a"
  let ?I = "\<lambda>i xs. xs = map ?f (take i pts) @ drop i pts"
  have W: "wfor TYPE('l) 0 (length pts) (wrebase_step a) pts \<le>
      SPECT (emb (?I (length pts)) (lift_acost ((sum_list (map (\<lambda>_. 7) [0..<length pts]) + 1) *m Krebase)))"
  proof (rule wfor_nrule[OF zero_le n, where I = "?I" and C = "\<lambda>_. Krebase_step"])
    show "?I 0 pts" by simp
    show "wfR2 Krebase_step" by (rule wfR2_Krebase_step)
    show "Krebase_step + for_it_cost \<le> 7 *m Krebase"
      by (rule le_nK) (unfold Krebase_def, rule acost_le_add_nat, simp)
    show "for_exit_cost \<le> Krebase" unfolding Krebase_def by (rule acost_le_add_left)
  next
    fix i xs assume lo: "0 \<le> i" and i: "i < length pts" and eq: "?I i xs"
    note U = rebase_update[OF i, where f="?f", folded eq]
    show "wrebase_step a i xs \<le> SPECT (emb (?I (Suc i)) (lift_acost Krebase_step))"
      by (rule spec_postK[OF wrebase_step_spec[OF U(1)]]) (simp only: U(2))
  qed
  show ?thesis unfolding wrebase_def mop_dlen_bind
    using W by (simp add: sum_list_triv mult.commute)
qed

lemma wrebase_simr:
  assumes n: "length pts < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>x y. y = map hrec x) Krebase (trebase a (map hrec pts)) (wrebase TYPE('l) a pts)"
  unfolding simr_def trebase_eq tick_simps length_map shifted_records
  by (rule spec_postK[OF wrebase_spec[OF n]]) simp

lemmas wrebase_llvm =
  llvm_costed_refinement[OF wrebase_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wrebase_simr[unfolded simr_def]]

subsection \<open>Reusing the heavy split\<close>

definition wdeep_ending :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (wnode \<times> nat list \<times> nat list, ecost) nrest" where
  "wdeep_ending TY mass D d g h hs Ps np T pts qts pa qa = doN {
     ASSERT (6 < max_snat LENGTH('l) \<and> 6*D < max_snat LENGTH('l));
     a \<leftarrow> SPECc2 ''mul'' (*) 6 D;
     left \<leftarrow> wrebase TY a pts;
     right \<leftarrow> wrebase TY a qts;
     whsets TY mass D d g h hs Ps np T left right pa qa }"

sepref_register "wdeep_ending TYPE('l::len2)"

sepref_def wdeep_ending_impl is "uncurry12 (PR_CONST (wdeep_ending TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a array_assn (snat_assn' TYPE('l)) \<times>\<^sub>a array_assn (snat_assn' TYPE('l))"
  supply dyn_free[OF is_init_snat2, sepref_frame_free_rules]
  unfolding PR_CONST_def wdeep_ending_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kdeep_ending :: "(char list,nat) acost" where
  "Kdeep_ending = cost ''mul'' 1 + (Krebase + (Khs + cost ''if'' 1))"

lemma wfR2_Kdeep_ending: "wfR2 Kdeep_ending"
  by (simp add: Kdeep_ending_def wfR2_Krebase wfR2_Khs)

context band_ram
begin

lemma wdeep_ending_simr:
  assumes P: "ps = map hrec pts" "qs = map hrec qts"
    and V: "\<forall>x\<in>set pts. snd x < length mass" "\<forall>x\<in>set qts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "length qs \<le> B" "vol_pts mass qs \<le> B"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and pa: "\<forall>x\<in>set pts. snd x < length pa" and qa: "\<forall>x\<in>set qts. snd x < length qa"
    and np: "np = length Ps" "np \<le> B" and VP: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
  shows "simr (\<lambda>r v. v = hab Ps r \<and> wnode_full (fst r)) Kdeep_ending (rdeep_ending Ps T ps qs pa qa)
    (wdeep_ending TYPE('l) mass D d B.bG B.bH B.hS Ps np T pts qts pa qa)"
proof -
  let ?a = "6*D"
  let ?p = "rebased ?a ps" and ?q = "rebased ?a qs"
  let ?x = "map (shift_record ?a) pts" and ?y = "map (shift_record ?a) qts"
  let ?M = "max_snat LENGTH('l)"
  note CF = cube_fit[OF fit] and F = bconst_facts[OF C]
  have BM: "B < ?M" using CF(1) by linarith
  have pb: "length pts < ?M" "length qts < ?M" using B(1,3) BM unfolding P length_map by linarith+
  have f: "6 < ?M" "?a < ?M" "np + np + 1 < ?M"
    using D_upper F(4) CF(1,3) np(2) by linarith+
  have hs: "B.hS = 4 * B.bG * B.bH" by (simp add: B.hS_def)
  have g1: "1 \<le> B.bG" "1 \<le> B.bH" using B.params_pos by simp_all
  have hsB: "B.hS + B.hS \<le> B" "D \<le> B" using F(1,6) by linarith+
  have HF: "D * (B.hS + B.hS) < ?M" "B.hS + B.hS < ?M" "512 < ?M"
    "4 * B.bG < ?M" "128 * B.hS < ?M" "512 * B.bH < ?M"
  proof -
    show "D * (B.hS + B.hS) < ?M" by (rule CF(2)[OF hsB(2) hsB(1)])
    have "4 * B.bG * 1 \<le> 4 * B.bG * B.bH" using g1 by (intro mult_le_mono2) simp
    then have "4 * B.bG \<le> B.hS" using hs by simp
    then show "4 * B.bG < ?M" "B.hS + B.hS < ?M" using hsB BM by linarith+
    have "512 * 1 \<le> 512 * B.bH" using g1 by (intro mult_le_mono2) simp
    then show "512 < ?M" using F(8) BM by linarith
    show "128 * B.hS < ?M" "512 * B.bH < ?M" using F(6,8) BM by linarith+
  qed
  have eq: "?p = map hrec ?x" "?q = map hrec ?y" unfolding P shifted_records by (rule refl)+
  have v: "\<forall>z\<in>set ?x. snd z < length mass" "\<forall>z\<in>set ?y. snd z < length mass"
      "\<forall>z\<in>set ?x. snd z < length pa" "\<forall>z\<in>set ?y. snd z < length qa"
    using V pa qa by (simp_all add: shift_record_def)
  have b: "length ?p \<le> B" "vol_pts mass ?p \<le> B" "length ?q \<le> B" "vol_pts mass ?q \<le> B"
    using B by simp_all
  note W = whsets_full_simr[OF eq v(1,2) b BM HF hs g1 v(3,4) np(1) f(3) VP Khs_parts wfR2_Khs]
  have K: "cost ''mul'' 1 \<le> Kdeep_ending" "Krebase \<le> Kdeep_ending"
      "Khs + cost ''if'' 1 \<le> Kdeep_ending"
    unfolding Kdeep_ending_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  note H = simr_mono[OF simr_slower[OF W rhsets_ghsets(1) rhsets_ghsets(2)] K(3), unfolded simr_def]
  note A = spec_weaken[OF wrebase_spec[OF pb(1), where a="?a"] costmult_mono_right[OF K(2)]]
  note Q = spec_weaken[OF wrebase_spec[OF pb(2), where a="?a"] costmult_mono_right[OF K(2)]]
  have len: "length ps = length pts" "length qs = length qts" by (simp_all add: P)
  show ?thesis
    unfolding rdeep_ending_def wdeep_ending_def simr_def trebase_eq tick_simps len
    apply (rule spec_assertK[OF conjI[OF f(1,2)]])
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF Q], hypsubst)
    by (rule H)
qed

lemmas wdeep_ending_bound =
  simb_budget[OF wdeep_ending_simr[unfolded simr_simb] rdeep_ending_spec(7)]

lemmas wdeep_ending_bound_llvm =
  llvm_costed_refinement[OF wdeep_ending_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_ending_bound[unfolded simb_def]]

lemmas wdeep_ending_llvm =
  llvm_costed_refinement[OF wdeep_ending_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wdeep_ending_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wrebase_llvm wfR2_Krebase
      band_ram.wdeep_ending_llvm band_ram.wdeep_ending_bound_llvm wfR2_Kdeep_ending})
  then () else error "Unexpected oracle in the machine proof of a heavy ending"
\<close>

end
