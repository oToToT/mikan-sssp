section \<open>Installing seeds and retaining both search traces\<close>
theory Veb_Rows_W
  imports Veb_Probe_W "Mikan_Batch_LLVM.Batch_Rows_W"
begin

definition wvreplay :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> vworkspace \<Rightarrow> (wseed_record \<times> wseed_record \<times> vworkspace,ecost) nrest" where
  "wvreplay TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id b ua ws = doN {
     (x,xs,w1) \<leftarrow> wvprobe TY z w st1 to1 eid1 cst mass reader_mass bt params src_id b ua ws;
     (y,ys,w2) \<leftarrow> wvprobe TY z w st2 to2 eid2 cst mass reader_mass bt params src_id b ua w1;
     RETURN ((x,xs),(y,ys),w2) }"

sepref_register "wvreplay TYPE('l::len2)"

sepref_def wvreplay_impl is "uncurry16 (PR_CONST (wvreplay TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a wseed_record_assn TYPE('l) \<times>\<^sub>a vworkspace_assn TYPE('l)"
  unfolding PR_CONST_def wvreplay_def
  by sepref_solver

context vswide
begin

text \<open>A completed decision certifies the records through the end
  of its block even if the queue stopped partway through a later
  distance layer. With a full budget the same list gives all the
  prefixes used by the heavy case.\<close>

lemma retained_block:
  assumes tr: "cert b ps" and hit: "decision b = Some (z,q)"
    and r: "j \<le> radius (block_end Gr.G1 z)"
  shows "prefix_ball (live_records ua ps) j = A.ball j"
proof -
  have z: "z = choice" and p: "end_mass \<le> b" using hit by (auto split: if_splits)
  have top: "radius finish_at \<le> D" by (rule grid_cap[OF batch_end_le[OF picked]])
  have bound: "j \<le> 2*D" using order_trans[OF r[unfolded z] top] by arith
  have ok: "volume (A.ball j) \<le> b" by (rule order_trans[OF _ p])
    (rule sum_mono2[OF finite_ball A.ball_mono[OF r[unfolded z]]], simp)
  show ?thesis using tr bound ok unfolding seed_trace_def by blast
qed

lemma retained_full:
  assumes tr: "cert b ps" and full: "volume U \<le> b" and r: "j \<le> 2*D"
  shows "prefix_ball (live_records ua ps) j = A.ball j"
proof -
  have ok: "volume (A.ball j) \<le> b" by (rule order_trans[OF _ full])
    (rule sum_mono2[OF finite_subset[OF region] A.ball_sub], simp_all)
  show ?thesis using tr r ok unfolding seed_trace_def by blast
qed

lemma retained_light:
  assumes tr: "cert b ps" and hit: "decision b = Some (Light_Cut k i,q)"
    and r: "j \<le> radius (i+Gr.G1)"
  shows "prefix_ball (live_records ua ps) j = A.ball j"
proof -
  have chosen: "choice = Light_Cut k i" using hit by (auto split: if_splits)
  obtain l where h: "block_of (Light_Cut k i) = l"
    and heavy: "M < 4 * rank_weight (4*Gr.G1*Suc l) \<longrightarrow> Light_Cut k i = Heavy_Block l"
    and cut: "\<not> M < 4 * rank_weight (4*Gr.G1*Suc l) \<longrightarrow>
      (\<exists>p. List.find (band_cut_test Gr.L M Gr.G1 rank_weight) [4*Gr.G1*l+Gr.G1..<4*Gr.G1*l+3*Gr.G1] = Some p \<and>
      Light_Cut k i = Light_Cut l p)"
    by (rule batch_pick_parts[OF picked[unfolded chosen]]) blast
  have "List.find (band_cut_test Gr.L M Gr.G1 rank_weight) [4*Gr.G1*l+Gr.G1..<4*Gr.G1*l+3*Gr.G1] = Some i"
    using heavy cut by auto
  then have pos: "i < 4*Gr.G1*l+3*Gr.G1" by (auto simp: find_Some_iff)
  have endpt: "i + Gr.G1 \<le> block_end Gr.G1 (Light_Cut k i)" unfolding block_end_def h mult_Suc_right using pos by arith
  show ?thesis by (rule retained_block[OF tr hit order_trans[OF r grid_mono[OF endpt]]])
qed

end

text \<open>The source is charged to the search, but carries zero
  weight for the reader. Both searches return their lists of records.
  Only the workspace is reused between the two calls.\<close>

locale vseed_rows =
  band_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm +
  fixes U :: "nat set" and extra :: "nat list" and j :: nat and ua :: "bool list" and M :: nat
  assumes subV: "U \<subseteq> V" and seeds: "set (take j extra) \<subseteq> U"
    and positive: "0 < M" and M_limit: "M \<le> Tm"
    and survive: "M < G.vol (set (take j extra)) * 2^(2^Suc (grid_exponent b))"
    and lengths: "length mass = N" "length extra = N" "j \<le> N" "length ua = Suc (Suc N)" "M < length btab"
    and spare: "\<And>v. v \<in> set extra \<Longrightarrow> v < N" and unique: "distinct (take j extra)"
    and active: "U = {v. v < Suc (Suc N) \<and> ua!v}"
begin

abbreviation "seed_ids \<equiv> set (take j extra)"
abbreviation "num_rows \<equiv> Suc (Suc N)"
abbreviation "aug_offsets out \<equiv> st out @ [length (to out)+j,length (to out)+N]"
abbreviation "aug_dest out \<equiv> to out @ extra"
abbreviation "aug_indices out \<equiv> eid out @ replicate N (length cst)"
abbreviation "aug_mass \<equiv> mass @ [Suc j,Suc N]"
abbreviation "read_weights \<equiv> mass @ [0,0]"

lemma ub: "v \<in> U \<Longrightarrow> v<N" using subV region by blast
lemma original_volume: "Y \<subseteq> U \<Longrightarrow> sum ((!) aug_mass) Y = G.vol Y"
  unfolding G.vol_def by (rule sum.cong[OF refl]) (use ub lengths(1) in \<open>auto simp: nth_append\<close>)

sublocale R: seed_rows N "st out" "to out" "eid out" cst mass extra j for out
  by (rule reserved_rows[OF lengths(1-3) spare])

sublocale Gr: separate_grids b by (rule separate_grids.intro[OF b_pos])

sublocale S: vswide num_rows "aug_offsets out" "aug_dest out" "aug_indices out" "cst@[0]" U
    aug_mass N D t E c seed_ids out b M ua read_weights btab for out t
proof (rule vswide.intro[OF seeded_csr[OF subV seeds lengths(1-3) spare] Gr.separate_grids_axioms])
  have read_mass: "read_weights!v = aug_mass!v" if "v \<in> U" for v using ub[OF that] lengths by (simp add: nth_append)
  have src: "read_weights!N = 0" using lengths by (simp add: nth_append)
  have tab: "btab!x = bits x" if "x \<le> M" for x by (rule btab[OF order_trans[OF that M_limit]])
  have lo: "M < sum ((!) aug_mass) seed_ids * 2^(2^Suc Gr.e)"
    unfolding original_volume[OF seeds] by (rule survive)
  show "vswide_axioms num_rows U aug_mass N seed_ids b M ua read_weights btab"
    by (rule vswide_axioms.intro[OF positive lo active src read_mass tab])
qed

lemma seed_debit:
  assumes h: "G.vol seed_ids \<le> h"
  shows "aug_mass!N + h + 1 \<le> 4*h"
proof -
  have pos: "0 < h" using h survive by (cases "G.vol seed_ids") auto
  show ?thesis by (rule R.seed_charge[OF unique _ pos]) (use h in \<open>simp add: G.vol_def\<close>)
qed

abbreviation "vparams \<equiv> (D,M,Gr.L,Gr.G1,Gr.J1,4*Gr.G1*Gr.J1)"
abbreviation "vstate m t \<equiv> vworkspace_ok num_rows (vq_sentinel N) (bits N) (vq_capacity N m) t"
abbreviation "record_ok out h x \<equiv> batch_rank_abs (fst x) = S.decision out h \<and>
    S.cert out h (map hrec (snd x))"
abbreviation "vpaired TY h ws \<equiv> wvreplay TY (vq_sentinel N) (bits N)
    (aug_offsets True) (aug_dest True) (aug_indices True)
    (aug_offsets False) (aug_dest False) (aug_indices False)
    (cst@[0]) aug_mass read_weights btab vparams N h ua ws"

definition vseed_const :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "vseed_const B m \<longleftrightarrow> bconst B \<and> m \<le> B \<and> (\<forall>out. length (to out) \<le> m) \<and>
      bits N \<le> L \<and> 4*Gr.G1*Suc Gr.J1 \<le> B \<and> D*(4*Gr.G1*Suc Gr.J1) \<le> B \<and> 24*Gr.L \<le> B"

lemma vseed_budget:
  assumes C: "vseed_const B m" and h: "G.vol seed_ids \<le> h" "h \<le> G.vol U"
  shows "aug_mass!N+h \<le> B" "2*M+1 \<le> B"
proof -
  have bc: "bconst B" using C unfolding vseed_const_def by blast
  have big: "4*(Tm+1)*(Tm+1) \<le> B" by (rule bconst_T[OF bc order_refl])
  have lin: "4*(Tm+1) \<le> B" by (rule order_trans[OF _ big]) (simp add: distrib_left)
  have mt: "h \<le> Tm" by (rule order_trans[OF h(2) order_trans[OF G.vol_mono[OF subV subset_refl] Tm]])
  show "aug_mass!N+h \<le> B" "2*M+1 \<le> B" using M_limit mt lin seed_debit[OF h(1)] by arith+
qed

lemma vseed_probe:
  assumes state: "vstate m t ws" and C: "vseed_const B m" and h: "G.vol seed_ids \<le> h" "h \<le> G.vol U"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "t+1 < max_snat LENGTH('l)"
  shows "S.vwide_call out TYPE('l) (vq_sentinel N) (bits N) h ws \<le>
    SPECT (emb (\<lambda>r. record_ok out h (fst r,fst (snd r)) \<and> vstate m (Suc t) (snd (snd r)))
      (lift_acost (((3722*b+126)*(4*h)) *m Kvprobe)))"
proof -
  have size: "length aug_mass=num_rows" "length read_weights=num_rows" by (simp_all add: lengths)
  have facts: "bconst B" "m \<le> B" "\<And>out. length (to out) \<le> m" "bits N \<le> L"
    "4*Gr.G1*Suc Gr.J1 \<le> B" "D*(4*Gr.G1*Suc Gr.J1) \<le> B" "24*Gr.L \<le> B"
    using C unfolding vseed_const_def by blast+
  note f = vq_machine[OF facts(1) fit(1) facts(2,3)]
  have sm: "24*Gr.L < max_snat LENGTH('l)"
    by (rule le_less_trans[OF facts(7) order_le_less_trans[OF _ cube_fit(1)[OF fit(1)]]]) simp
  note spec = S.vwide_probe[where out=out, OF state lengths(4) size lengths(5) f(2,5,1) vq_diameter(3)
    vq_depth_at[OF facts(4)] f(4)[OF lengths(2)] vseed_budget[OF C h] facts(5,6) fit(1) sm fit(2)]
  show ?thesis by (rule spec_postK[OF spec_moreK[OF spec mult_le_mono2[OF seed_debit[OF h(1)]]]])
    (simp only: fst_conv snd_conv conj_assoc)
qed

lemma wvreplay_spec:
  assumes state: "vstate m t ws" and C: "vseed_const B m" and h: "G.vol seed_ids \<le> h" "h \<le> G.vol U"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "t+2 < max_snat LENGTH('l)"
  shows "vpaired TYPE('l) h ws \<le>
    SPECT (emb (\<lambda>r. record_ok True h (fst r) \<and> record_ok False h (fst (snd r)) \<and>
       vstate m (Suc (Suc t)) (snd (snd r)))
      (lift_acost (((3722*b+126)*(8*h)) *m Kvprobe)))"
proof -
  have e: "t+1 < max_snat LENGTH('l)" "Suc t+1 < max_snat LENGTH('l)" using fit(2) by arith+
  note first = vseed_probe[where out=True, OF state C h fit(1) e(1)]
  note second = vseed_probe[where out=False, OF _ C h fit(1) e(2)]
  have price: "(3722*b+126)*(8*h) = (3722*b+126)*(4*h) + ((3722*b+126)*(4*h)+0)" by algebra
  show ?thesis unfolding wvreplay_def case_prod_unfold price
    apply (rule spec_bindK[OF first])
    apply (elim conjE)
    apply (rule spec_bindK, rule second, assumption)
    apply (rule spec_retK)
    by (simp only: fst_conv snd_conv; blast)
qed

lemmas wvreplay_llvm =
  llvm_costed_refinement[OF wvreplay_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvreplay_spec]

end

end
