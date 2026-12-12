section \<open>Filtering and reading a stored array in LLVM\<close>
theory Deep_Visit_W
  imports Deep_Select_W "Mikan_Deep_RAM.Deep_Visit" "Mikan_Word_Ops.Shape_W"
begin

abbreviation wlive where
  "wlive a pts \<equiv> filter (\<lambda>p. a ! snd p) pts"

definition wlive_step :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow>
    (nat \<times> nat) list \<Rightarrow> ((nat \<times> nat) list,ecost) nrest" where
  "wlive_step TY a pts i acc = doN {
     (k,v) \<leftarrow> mop_dnth pts i;
     live \<leftarrow> mop_array_nth a v;
     MIf live (doN {
       ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
       mop_dpush acc (k,v) }) (RETURN acc) }"

definition wwide_filter :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    ((nat \<times> nat) list,ecost) nrest" where
  "wwide_filter TY a pts = doN {
     n \<leftarrow> mop_dlen pts;
     acc \<leftarrow> mop_dempty (wpair_assn TY) TY;
     wfor TY 0 n (wlive_step TY a pts) acc }"

sepref_register "wlive_step TYPE('l::len2)" "wwide_filter TYPE('l::len2)"

sepref_def wlive_step_impl is "uncurry3 (PR_CONST (wlive_step TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (bkt_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wlive_step_def
  by sepref_solver

sepref_def wwide_filter_impl is "uncurry (PR_CONST (wwide_filter TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wwide_filter_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

text \<open>The filter has the same body cost as the vertex filter in
  the band solver. The dynamic array stores a pair in one cell.\<close>

lemma wlive_step_spec:
  assumes i: "i < length pts" and v: "snd (pts ! i) < length a"
    and f: "length acc + length acc + 1 < max_snat LENGTH('l::len2)"
  shows "wlive_step TYPE('l) a pts i acc \<le> SPECT (emb
    (\<lambda>r. r = (if a ! snd (pts ! i) then acc @ [pts ! i] else acc)) (lift_acost blk_bf))"
  unfolding wlive_step_def case_prod_beta mop_dnth_def mop_array_nth_def mop_list_get_def mop_dpush_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail),
      (unfold blk_bf_def dpush_acost_def Kdyn_def costmult_add_distrib
        costmult_cost lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
    | (use i v f in simp; fail))+
  done

definition Kwide_filter :: "(char list,nat) acost" where
  "Kwide_filter = blk_bf + for_it_cost + for_exit_cost + cost'_narray_new 0"

lemma wfR2_Kwide_filter: "wfR2 Kwide_filter"
  unfolding Kwide_filter_def for_it_cost_def for_exit_cost_def using wfR2_blk_bf by simp

lemma wwide_filter_spec:
  assumes V: "\<forall>x\<in>set pts. snd x < length a"
    and f: "length pts + length pts + 1 < max_snat LENGTH('l::len2)"
  shows "wwide_filter TYPE('l) a pts \<le> SPECT (emb
    (\<lambda>r. r = wlive a pts) (lift_acost ((3*length pts + 2) *m Kwide_filter)))"
proof -
  let ?I = "\<lambda>i acc. acc = wlive a (take i pts)"
  let ?n = "length pts"
  have fit: "?n < max_snat LENGTH('l)" using f by linarith
  have K: "blk_bf + for_it_cost \<le> Kwide_filter" "for_exit_cost \<le> Kwide_filter"
      "cost'_narray_new 0 \<le> Kwide_filter"
    unfolding Kwide_filter_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have W: "wfor TYPE('l) 0 ?n (wlive_step TYPE('l) a pts) [] \<le> SPECT
     (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<?n]) + 1) *m Kwide_filter)))"
  proof (rule wfor_nrule[OF zero_le fit, where I = "?I" and C = "\<lambda>_. blk_bf"])
    show "?I 0 []" by simp
    show "wfR2 blk_bf" by (rule wfR2_blk_bf)
    show "blk_bf + for_it_cost \<le> 1 *m Kwide_filter" "for_exit_cost \<le> Kwide_filter"
      using K by (simp_all add: costmult_one)
  next
    fix i acc assume lo: "0 \<le> i" and i: "i < ?n" and I: "?I i acc"
    have "length acc \<le> length (take i pts)" unfolding I by (rule length_filter_le)
    then have l: "length acc \<le> ?n" by simp
    have ff: "length acc + length acc + 1 < max_snat LENGTH('l)" using l f by linarith
    have v: "snd (pts ! i) < length a" using V i by simp
    have fe: "wlive a (take (Suc i) pts) = (if a ! snd (pts ! i) then acc @ [pts ! i] else acc)"
      using I i by (simp add: take_Suc_conv_app_nth)
    show "wlive_step TYPE('l) a pts i acc \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_bf))"
      unfolding fe by (rule wlive_step_spec[OF i v ff])
  qed
  have init: "mop_dempty (wpair_assn TYPE('l)) TYPE('l) \<le>
      SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kwide_filter)))"
    unfolding mop_dempty_def by (rule spec_oneK[OF _ K(3)]) simp
  show ?thesis unfolding wwide_filter_def mop_dlen_bind
    apply (rule spec_moreK[where a="1 + (?n + 1)"])
    apply (rule spec_bindK[OF init], hypsubst)
    using W by (simp add: sum_list_triv, arith)
qed

lemma live_records_hrec:
  "live_records a (map hrec pts) = map hrec (wlive a pts)"
  by (induction pts) (auto simp: live_records_def hrec_def split: prod.splits)

lemma wwide_filter_simr:
  assumes V: "\<forall>x\<in>set pts. snd x < length a"
    and f: "length pts + length pts + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>x y. x = wlive a pts \<and> y = map hrec x) Kwide_filter
     (twide_filter a (map hrec pts)) (wwide_filter TYPE('l) a pts)"
  unfolding simr_def twide_filter_eq tick_simps length_map live_records_hrec
  by (rule spec_postK[OF wwide_filter_spec[OF V f]]) simp

subsection \<open>One visit, including the copy\<close>

definition wwide_visit :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow>
    ((nat \<times> nat) list \<times> wrs,ecost) nrest" where
  "wwide_visit TY mass pts btab L T G n D S w a fuel = doN {
     kept \<leftarrow> wwide_filter TY a pts;
     z \<leftarrow> wwide_select TY mass kept btab L T G n D S w fuel;
     RETURN (kept,z) }"

sepref_register "wwide_visit TYPE('l::len2)"

sepref_def wwide_visit_impl is "uncurry11 (PR_CONST (wwide_visit TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bkt_assn TYPE('l) \<times>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wwide_visit_def
  by sepref_solver

definition Kwide_visit :: "(char list,nat) acost" where
  "Kwide_visit = Kwide_filter + Kwide_select"

lemma wfR2_Kwide_visit: "wfR2 Kwide_visit"
  unfolding Kwide_visit_def using wfR2_Kwide_filter wfR2_Kwide_select by simp

context rreader
begin

lemma wwide_visit_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and A: "\<forall>x\<in>set pts. snd x < length a"
    and C: "rconst B" and bt: "T < length btab"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and H: "8*(T+1) \<le> B" and fL: "24*L < max_snat LENGTH('l)" and fuel: "0 < fuel"
  shows "simr (\<lambda>x z. z = (map hrec (fst x), zab (snd x))) Kwide_visit (rwide_visit a fuel)
    (wwide_visit TYPE('l) mass pts btab L T G n D S w a fuel)"
proof -
  interpret R: rreader mass "live_records a ps" btab L T G n D S w by unfold_locales (rule btab)
  have K: "Kwide_filter \<le> Kwide_visit" "Kwide_select \<le> Kwide_visit"
    unfolding Kwide_visit_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have l: "length pts \<le> B" using C[unfolded rconst_def] by (simp add: P)
  have f: "length pts + length pts + 1 < max_snat LENGTH('l)" using l cube_fit(3)[OF fit] by linarith
  have p: "live_records a ps = map hrec (wlive a pts)" unfolding P by (rule live_records_hrec)
  have v: "\<forall>x\<in>set (wlive a pts). snd x < length mass" using V by auto
  have c: "R.rconst B" by (rule live_const[OF C])
  note F = simr_mono[OF wwide_filter_simr[OF A f] K(1), folded P]
  note Z = simr_mono[OF R.wwide_select_simr[OF p v c bt fit H fL fuel] K(2)]
  show ?thesis unfolding wwide_visit_def rwide_visit_def
    apply (rule simr_bind[OF F])
    apply (elim conjE, hypsubst)
    apply (simp only: twide_filter_eq tick_simps)
    apply (rule simr_bind[OF Z[unfolded p]])
    by (rule simr_ret) (simp only: p fst_conv snd_conv)
qed

lemmas wwide_visit_bound =
  simb_budget[OF wwide_visit_simr[unfolded simr_simb] rwide_visit_time]

lemmas wwide_visit_bound_llvm =
  llvm_costed_refinement[OF wwide_visit_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wwide_visit_bound[unfolded simb_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms rreader.wwide_visit_bound_llvm wfR2_Kwide_visit})
  then () else error "Unexpected oracle in the timed visit to a saved array"
\<close>

end
