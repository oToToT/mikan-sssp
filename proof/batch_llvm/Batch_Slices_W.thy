section \<open>Filtering records and locating the four boundaries\<close>
theory Batch_Slices_W
  imports Batch_Trace
begin

definition blk_bf :: "(char list, nat) acost" where
  "blk_bf = mop_array_nth_cost + mop_array_nth_cost + cost ''if'' 1 + dpush_acost"

lemma wfR2_blk_bf: "wfR2 blk_bf"
  unfolding blk_bf_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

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

definition wbatch_slices :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wrs,ecost) nrest" where
  "wbatch_slices TY mass pts D den i g = doN {
     r \<leftarrow> wrad TY D den i;
     ASSERT (i+1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''add'' (+) i 1;
     q \<leftarrow> wrad TY D den j;
     ASSERT (g \<le> r \<and> r+g < max_snat LENGTH('l));
     lo \<leftarrow> SPECc2 ''sub'' (-) r g;
     hi \<leftarrow> SPECc2 ''add'' (+) r g;
     (a,sa) \<leftarrow> wadv TY mass pts r (0,0);
     (d,sd) \<leftarrow> wadv TY mass pts q (0,0);
     (l,sl) \<leftarrow> wadv TY mass pts lo (0,0);
     (h,sh) \<leftarrow> wadv TY mass pts hi (0,0);
     RETURN (True,False,a,d,l,h) }"

definition wbatch_live :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ((nat \<times> nat) list \<times> wrs,ecost) nrest" where
  "wbatch_live TY ua mass pts D den i g = doN {
     kept \<leftarrow> wwide_filter TY ua pts;
     z \<leftarrow> wbatch_slices TY mass kept D den i g;
     RETURN (kept,z) }"

sepref_register "wbatch_slices TYPE('l::len2)" "wbatch_live TYPE('l::len2)"

sepref_def wbatch_slices_impl is "uncurry5 (PR_CONST (wbatch_slices TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_slices_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wbatch_live_impl is "uncurry6 (PR_CONST (wbatch_live TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bkt_assn TYPE('l) \<times>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_live_def by sepref_solver

definition Kbatch_slice :: "(char list,nat) acost" where
  "Kbatch_slice = Kwide_filter + Kp + cost ''add'' 1"

lemma wfR2_Kbatch_slice: "wfR2 Kbatch_slice"
  unfolding Kbatch_slice_def by (simp add: wfR2_Kwide_filter wfR2_Kp)

lemma slice_parts:
  "Kwide_filter \<le> Kbatch_slice" "Kp \<le> Kbatch_slice" "cost ''add'' 1 \<le> Kbatch_slice"
  unfolding Kbatch_slice_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wbatch_slices_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and m: "length ps \<le> B" "vol_pts mass ps \<le> B" and fit: "B < max_snat LENGTH('l::len2)"
    and grid: "i+1 \<le> B" "D*(i+1) \<le> B" "g \<le> D*i div den" "D*i div den+g \<le> B"
  shows "simr (\<lambda>x y. zab x = y) Kbatch_slice (tbatch_slices mass ps D den i g)
    (wbatch_slices TYPE('l) mass pts D den i g)"
proof -
  have a: "D*i < max_snat LENGTH('l)" using grid(2) fit by (simp only: distrib_left mult_1_right; arith)
  have b: "i+1 < max_snat LENGTH('l)" by (rule le_less_trans[OF grid(1) fit])
  have c: "D*(i+1) < max_snat LENGTH('l)" by (rule le_less_trans[OF grid(2) fit])
  have d: "D*i div den+g < max_snat LENGTH('l)" by (rule le_less_trans[OF grid(4) fit])
  note rad = acost_le_trans_nat[OF Kp_blocks(9) slice_parts(2)]
  note sub = acost_le_trans_nat[OF Kp_blocks(13) slice_parts(2)]
  note A = simr_mono[OF wadv0_simr[OF P V m fit] acost_le_trans_nat[OF Kp_Ka slice_parts(2)]]
  show ?thesis unfolding wbatch_slices_def simr_def tbatch_slices_def tick_simps case_prod_unfold
    apply (rule spec_bindK[OF spec_oneK[OF wrad_spec[OF a] rad]], hypsubst)
    apply (rule spec_assertK[OF b])
    apply (rule spec_bindK[OF specc2_K[OF slice_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF spec_oneK[OF wrad_spec[OF c] rad]], hypsubst)
    apply (rule spec_assertK[OF conjI[OF grid(3) d]])
    apply (rule spec_bindK[OF specc2_K[OF sub]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF slice_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF A[unfolded simr_def]], hypsubst)+
    by (rule spec_retK) (simp only: zab_def prod.case if_True)
qed

lemma wbatch_live_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and A: "\<forall>x\<in>set pts. snd x < length ua"
    and m: "length ps \<le> B" "vol_pts mass ps \<le> B" and fit: "2*B+4 < max_snat LENGTH('l::len2)"
    and grid: "i+1 \<le> B" "D*(i+1) \<le> B" "g \<le> D*i div den" "D*i div den+g \<le> B"
  shows "simr (\<lambda>x y. y = (map hrec (fst x),zab (snd x))) Kbatch_slice
    (tbatch_live ua mass ps D den i g) (wbatch_live TYPE('l) ua mass pts D den i g)"
proof -
  have bm: "B < max_snat LENGTH('l)" using fit by arith
  have f: "length pts + length pts + 1 < max_snat LENGTH('l)" using m(1) fit unfolding P length_map by arith
  have p: "live_records ua ps = map hrec (wlive ua pts)" unfolding P by (rule live_records_hrec)
  have v: "\<forall>x\<in>set (wlive ua pts). snd x < length mass" using V by auto
  have bounds: "length (live_records ua ps) \<le> B" "vol_pts mass (live_records ua ps) \<le> B"
    by (rule order_trans[OF live_records_bounds(1) m(1)], rule order_trans[OF live_records_bounds(2) m(2)])
  note F = simr_mono[OF wwide_filter_simr[OF A f] slice_parts(1), folded P]
  note Z = wbatch_slices_simr[OF p v bounds bm grid]
  show ?thesis unfolding wbatch_live_def tbatch_live_def
    apply (rule simr_bind[OF F])
    apply (elim conjE, hypsubst)
    apply (simp only: twide_filter_eq tick_simps)
    apply (rule simr_bind[OF Z[unfolded p]])
    by (rule simr_ret) (simp only: p fst_conv snd_conv)
qed

lemmas wbatch_live_llvm =
  llvm_costed_refinement[OF wbatch_live_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wbatch_live_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wbatch_live_llvm wfR2_Kbatch_slice})
  then () else error "Unexpected oracle in the live trace reader"
\<close>

end
