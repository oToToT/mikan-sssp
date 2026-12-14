section \<open>Filtering a retained trace once for both peels\<close>
theory Nested_Live_W
  imports Veb_Slices_W
begin

definition wnested_live :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ((nat \<times> nat) list \<times> wrs \<times> wrs,ecost) nrest" where
  "wnested_live TY ua mass pts D den i outer inner = doN {
     kept \<leftarrow> wwide_filter TY ua pts;
     a \<leftarrow> wbatch_slices TY mass kept D den i outer;
     b \<leftarrow> wbatch_slices TY mass kept D den i inner;
     RETURN (kept,a,b) }"

sepref_register "wnested_live TYPE('l::len2)"
sepref_def wnested_live_impl is "uncurry7 (PR_CONST (wnested_live TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a
    bkt_assn TYPE('l) \<times>\<^sub>a wrs_assn TYPE('l) \<times>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wnested_live_def by sepref_solver

abbreviation "live_pair ua ps D den i go gi r \<equiv> (let q = live_records ua ps in
    map hrec (fst r) = q \<and>
    zab (fst (snd r)) = batch_slices q (grid D den i) (grid D den (Suc i)) go \<and>
    zab (snd (snd r)) = batch_slices q (grid D den i) (grid D den (Suc i)) gi)"

lemma wnested_live_spec:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and A: "\<forall>x\<in>set pts. snd x < length ua"
    and m: "length ps \<le> B" "vol_pts mass ps \<le> B" and fit: "2*B+4 < max_snat LENGTH('l::len2)"
    and grid: "i+1 \<le> B" "D*(i+1) \<le> B" "go \<le> D*i div den" "D*i div den+go \<le> B" "gi \<le> go"
  shows "wnested_live TYPE('l) ua mass pts D den i go gi \<le>
    SPECT (emb (live_pair ua ps D den i go gi) (lift_acost ((51*length ps+36) *m Kbatch_slice)))"
proof -
  have bm: "B < max_snat LENGTH('l)" using fit by arith
  have f: "length pts + length pts + 1 < max_snat LENGTH('l)" using m(1) fit unfolding P length_map by arith
  have p: "live_records ua ps = map hrec (wlive ua pts)" unfolding P by (rule live_records_hrec)
  have v: "\<forall>x\<in>set (wlive ua pts). snd x < length mass" using V by auto
  have bounds: "length (live_records ua ps) \<le> B" "vol_pts mass (live_records ua ps) \<le> B"
    by (rule order_trans[OF live_records_bounds(1) m(1)], rule order_trans[OF live_records_bounds(2) m(2)])
  note F = spec_weaken[OF wwide_filter_spec[OF A f] costmult_mono_right[OF slice_parts(1)]]
  let ?q = "live_records ua ps"
  have read: "wbatch_slices TYPE('l) mass (wlive ua pts) D den i g \<le>
    SPECT (emb (\<lambda>x. zab x = batch_slices ?q (grid D den i) (grid D den (Suc i)) g)
     (lift_acost ((24*length ps+17) *m Kbatch_slice)))" if "g \<le> go" for g
  proof -
    have r: "g \<le> D*i div den" "D*i div den+g \<le> B" using that grid(3,4) by arith+
    note X = wbatch_slices_simr[OF p v bounds bm grid(1,2) r, unfolded simr_def tbatch_slices_val]
    show ?thesis by (rule spec_moreK[OF X order_trans[OF tbatch_slices_time]])
      (intro add_le_mono1 mult_le_mono2 live_records_bounds)
  qed
  show ?thesis unfolding wnested_live_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF F], hypsubst)
     apply (rule spec_bindK[OF read[OF order_refl]])
     apply (rule spec_bindK[OF read[OF grid(5)]])
     apply (rule spec_retK[where n=0], simp only: Let_def fst_conv snd_conv p simp_thms)
    by (simp only: P length_map; arith)
qed

lemmas wnested_live_llvm =
  llvm_costed_refinement[OF wnested_live_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wnested_live_spec]

context vseed_rows
begin

abbreviation "sides z h \<equiv> Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U h z)"

lemma retained_cost:
  fixes out :: bool
  assumes rec: "recovered m stamp s" and C: "vseed_const B m"
  defines "ps \<equiv> map hrec (snd (vkept s out))"
  shows "length ps \<le> B" "vol_pts read_weights ps \<le> B" "set (map snd ps) \<subseteq> {..<num_rows}"
    "length ps \<le> 8*payment"
proof -
  obtain h where h: "allowed h" and tr: "S.cert out h ps" using rec unfolding recovered_def ps_def by blast
  have b: "start_mass \<le> h" "h \<le> pool_mass" "h \<le> 2*payment"
    using h mass_interval(2) unfolding allowed_def by (auto intro: order_trans)
  have p: "length ps \<le> aug_mass!N+h" "vol_pts read_weights ps \<le> aug_mass!N+h"
    and sub: "set (map snd ps) \<subseteq> {..<num_rows}" using tr unfolding seed_trace_def by blast+
  note small = vseed_budget(1)[OF C b(1,2)]
  show "length ps \<le> B" "vol_pts read_weights ps \<le> B" "set (map snd ps) \<subseteq> {..<num_rows}"
    by (rule order_trans[OF p(1) small], rule order_trans[OF p(2) small], rule sub)
  show "length ps \<le> 8*payment" using p(1) seed_debit[OF b(1)] b(3) by arith
qed

theorem live_offsets:
  assumes rec: "recovered m stamp s" and chosen: "win = Some out" and ch: "S.choice out = Light_Cut l i"
    and cut: "full = Some z" and C: "vseed_const B m" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wnested_live TYPE('l) ua read_weights (snd (vkept s out)) D S.den i peel_width inner_width \<le>
     SPECT (emb (\<lambda>(ps,a,d). map hrec ps = visible s out \<and>
          rabs (map hrec ps) (zab a) = sides z peel_width \<and>
          rabs (map hrec ps) (zab d) = sides z inner_width)
       (lift_acost ((408*payment+36) *m Kbatch_slice)))"
proof -
  let ?xs = "snd (vkept s out)"
  let ?ps = "map hrec ?xs"
  note data = retained_cost[OF rec C, where out=out]
  have v: "\<forall>x\<in>set ?xs. snd x < length read_weights" "\<forall>x\<in>set ?xs. snd x < length ua"
    using data(3) lengths(1,4) by (auto simp: hrec_def image_subset_iff)
  have g: "4*Gr.Go*Suc Gr.J2 \<le> B" "D*(4*Gr.Go*Suc Gr.J2) \<le> B"
    using C unfolding vseed_const_def by blast+
  have u: "S.den \<le> 4*Gr.Go*Suc Gr.J2" by (rule mult_le_mono2) simp
  have grid: "S.den \<le> B" "D*S.den \<le> B"
    by (rule order_trans[OF u g(1)], rule order_trans[OF mult_le_mono2[OF u] g(2)])
  note ie = light_grid[OF ch]
  have ii: "i+1 \<le> B" "D*(i+1) \<le> B"
    by (rule order_trans[OF ie(5) grid(1)], rule order_trans[OF mult_le_mono2[OF ie(5)] grid(2)])
  have den_pos: "1 \<le> S.den" using ie(5) by arith
  have D: "D \<le> D*S.den" using mult_le_mono2[OF den_pos, of D] by (simp only: mult_1_right)
  have room: "S.radius i+peel_width \<le> B"
    by (rule order_trans[OF ie(2) order_trans[OF ie(4) order_trans[OF D grid(2)]]])
  note pair = wnested_live_spec[OF refl v data(1,2) cube_fit(3)[OF fit] ii ie(1)[unfolded grid_def]
      room[unfolded grid_def] inner_le]
  have time: "51*length ?ps+36 \<le> 408*payment+36"
    using mult_le_mono2[OF data(4), of 51] by (simp add: mult.assoc[symmetric])
  note sides = light_slices[OF rec chosen ch cut]
  show ?thesis
    apply (rule spec_postK[OF spec_moreK[OF pair time]])
    by (simp only: case_prod_unfold Let_def; elim conjE; simp only: sides[OF order_refl] sides[OF inner_le] simp_thms)
qed

lemmas live_offsets_llvm =
  llvm_costed_refinement[OF wnested_live_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] live_offsets]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vseed_rows.live_offsets_llvm})
  then () else error "Unexpected oracle in the two-width slices"
\<close>

end
