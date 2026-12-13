section \<open>From a retained LLVM trace to the four wide-cut cursors\<close>
theory Batch_Slices_W
  imports Batch_Replay_W "Mikan_Batch_RAM.Batch_Slices" "Mikan_Deep_LLVM.Deep_Visit_W"
begin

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
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_slices_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wbatch_live_impl is "uncurry6 (PR_CONST (wbatch_live TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a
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

context batch_pair
begin

theorem materialize_bound:
  assumes st: "pair_ok ws" and chosen: "win = Some out" and idx: "choice_of out = Light_Cut l i"
    and cut: "full = Some z" and len: "length ua = N" "length reader_mass = N"
    and P: "snd (kept out ws) = map hrec pts"
    and lim: "loop_fits (stamp ws) X" and fit: "2*X+4 < max_snat LENGTH('l::len2)"
  shows "wbatch_live TYPE('l) ua reader_mass pts D (4*G*n) i peel_width \<le>
    SPECT (emb (\<lambda>x. map hrec (fst x) = visible out ws \<and>
      rabs (map hrec (fst x)) (zab (snd x)) =
        Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U peel_width z))
       (lift_acost ((27*(4*retry_mass ws)+19) *m Kbatch_slice)))"
proof -
  note b = materialize_fits[OF st idx lim]
  have v: "\<forall>x\<in>set pts. snd x < length reader_mass" "\<forall>x\<in>set pts. snd x < length ua"
    using b(7) unfolding P len by (auto simp: hrec_def)
  note S = wbatch_live_simr[OF P v b(5,6) fit b(1-4)]
  note h = materialize_spec[OF st chosen idx cut]
  have val: "fst (tval (materialize out ws i)) = visible out ws"
    by (simp only: tbatch_live_val fst_conv)
  show ?thesis
    apply (rule spec_postK[OF spec_weaken[OF S[unfolded simr_def] costmult_mono_left[OF h(2)]]])
    subgoal premises p for x using val h(1) unfolding p fst_conv snd_conv by simp
    done
qed

lemmas wmaterialize_llvm =
  llvm_costed_refinement[OF wbatch_live_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] materialize_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_pair.wmaterialize_llvm wfR2_Kbatch_slice})
  then () else error "Unexpected oracle in the LLVM wide cut"
\<close>
end
