section \<open>Reusing search memory with an epoch\<close>
theory Veb_Rows_W
  imports Veb_Trace "Mikan_Batch_Vball.Veb_Budget_W" "Mikan_Batch_Vqsetup.Veb_Setup_W"
    "Mikan_Batch_LLVM.Batch_Rows_W"
begin

type_synonym vworkspace = "int list \<times> nat list \<times> vqueue \<times> nat"

abbreviation "vworkspace_assn TY \<equiv>
  array_assn (sint_assn' TY) \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a vq_assn TY \<times>\<^sub>a snat_assn' TY"

definition vworkspace_ok :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vworkspace \<Rightarrow> bool" where
  "vworkspace_ok N z w C t ws \<longleftrightarrow> (case ws of (lab,seen,q,u) \<Rightarrow>
    length lab = N \<and> length seen = N \<and> (\<forall>v<N. seen!v < t) \<and> vqrep z w C q {#} 0 \<and> u=t)"

lemma vworkspace_data:
  assumes ok: "vworkspace_ok N z w C t (lab,seen,q,u)"
  shows "length lab = N" "length seen = N" "\<forall>v<N. seen!v < t" "vqrep z w C q {#} 0" "u=t"
  using ok unfolding vworkspace_ok_def prod.case by blast+

lemma vworkspace_epoch:
  assumes ok: "vworkspace_ok N z w C t ws"
  obtains lab seen q where "ws = (lab,seen,q,t)" "length lab = N" "length seen = N"
    "\<forall>v<N. seen!v < t" "vqrep z w C q {#} 0"
proof -
  obtain lab seen q u where ws: "ws = (lab,seen,q,u)" by (cases ws)
  note data = vworkspace_data[OF ok[unfolded ws]]
  show ?thesis by (rule that[OF ws[unfolded data(5)] data(1-4)])
qed

context bsearch
begin

lemma vworkspace_next:
  assumes post: "vball_post z w C B (lab,seen,q,pts,stop,ik)"
  shows "vworkspace_ok N z w C (Suc t) (lab,seen,q,Suc t)"
    "ball_post B (map hrec pts) (if stop then Some (int ik) else None)"
    "\<forall>K. (if stop then Some (int ik) else None) = Some K \<longrightarrow> B < layer_volume K"
  using post unfolding vball_post_def vworkspace_ok_def prod.case by auto

end

subsection \<open>The wide reader on a vEB search from a set of seeds\<close>

definition wvprobe :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> vworkspace
    \<Rightarrow> (wbatch_answer \<times> (nat \<times> nat) list \<times> vworkspace,ecost) nrest" where
  "wvprobe TY z w st to eid cst mass reader_mass bt params src_id b ua ws =
    (case params of (D,M,L,G,n,den) \<Rightarrow> case ws of (lab,seen,qm,t) \<Rightarrow> doN {
       cap \<leftarrow> wcd TY D;
       debit \<leftarrow> mop_array_nth mass src_id;
       ASSERT (debit+b < max_snat LENGTH('l));
       lim \<leftarrow> SPECc2 ''add'' (+) debit b;
       (la,se,qq,ps,stop,key) \<leftarrow> wvsball TY z w st to eid cst ua mass cap t src_id lim lab seen qm;
       ASSERT (2 < max_snat LENGTH('l) \<and> 2*M < max_snat LENGTH('l) \<and> 2*M+1 < max_snat LENGTH('l));
       twice \<leftarrow> SPECc2 ''mul'' (*) 2 M;
       H \<leftarrow> SPECc2 ''add'' (+) twice 1;
       rank \<leftarrow> wbatch_rank TY reader_mass ps bt L M H G n D den stop key;
       epoch \<leftarrow> wsuc TY t;
       RETURN (rank,ps,la,se,qq,epoch) })"

sepref_register "wvprobe TYPE('l::len2)"

sepref_def wvprobe_impl is "uncurry13 (PR_CONST (wvprobe TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbatch_answer_assn TYPE('l) \<times>\<^sub>a bkt_assn TYPE('l) \<times>\<^sub>a vworkspace_assn TYPE('l)"
  unfolding PR_CONST_def wvprobe_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kvprobe :: "(char list,nat) acost" where
  "Kvprobe = Kvs Kveb + Reader_W.Kd"

lemma wfR2_Kvprobe: "wfR2 Kvprobe"
  unfolding Kvprobe_def Reader_W.Kd_def Reader_W.Kc_def using wfR2_Kvs[OF wfR2_Kveb] wfR2_Kp by simp

lemma Kvprobe_ops:
  "Kvs Kveb \<le> Kvprobe" "Reader_W.Kd \<le> Kvprobe" "mop_array_nth_cost \<le> Kvprobe"
  "cost ''mul'' 1 \<le> Kvprobe" "cost ''add'' 1 \<le> Kvprobe"
  unfolding Kvprobe_def
  by (rule acost_le_add_nat, rule acost_le_add_left, rule acost_le_add_right_trans[OF Kvs_ops(4)],
      rule acost_le_add_right_trans[OF acost_le_trans_nat[OF Kveb_ops(6) Kvs_ops(1)]],
      rule acost_le_add_right_trans[OF Kvs_ops(11)])

lemma bind_sixK:
  fixes K :: "(char list, nat) acost"
  assumes m: "m \<le> SPECT (emb P (lift_acost (a *m K)))"
    and cont: "\<And>v w x y z t. P (v,w,x,y,z,t) \<Longrightarrow> f v w x y z t \<le> SPECT (emb Q (lift_acost (b *m K)))"
  shows "bindT m (\<lambda>(v,w,x,y,z,t). f v w x y z t) \<le> SPECT (emb Q (lift_acost ((a+b) *m K)))"
  by (rule spec_bindK[OF m]) (auto simp only: split: prod.splits intro: cont)

context vswide
begin

abbreviation "vwide_call TY z w b ws \<equiv>
   wvprobe TY z w st to eid cst mass reader_mass bt (D,M,Gr.L,Gr.G1,Gr.J1,den) src_id b ua ws"

lemma vwide_probe:
  assumes state: "vworkspace_ok N z w C t ws"
    and len: "length ua = N" "length mass = N" "length reader_mass = N" "M < length bt"
    and sizes: "2*N+1 < max_snat LENGTH('l::len2)" "2*D + mag cst < max_snat LENGTH('l)" "vqfits TYPE('l) z C"
    and keys: "2*D < 2^w" "w \<le> 2^(8*bitsize)" "length to < C"
    and budget: "limit b \<le> B" "2*M+1 \<le> B" "4*Gr.G1*Suc Gr.J1 \<le> B" "D*(4*Gr.G1*Suc Gr.J1) \<le> B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)" "24*Gr.L < max_snat LENGTH('l)" "t+1 < max_snat LENGTH('l)"
  shows "vwide_call TYPE('l) z w b ws \<le>
    SPECT (emb (\<lambda>r. batch_rank_abs (fst r) = decision b \<and> cert b (map hrec (fst (snd r))) \<and>
         vworkspace_ok N z w C (Suc t) (snd (snd r)))
      (lift_acost (((3722*bitsize+126)*(limit b+1)) *m Kvprobe)))"
proof -
  obtain lab seen q where ws: "ws = (lab,seen,q,t)" "length lab=N" "length seen=N"
    "\<forall>v<N. seen!v<t" "vqrep z w C q {#} 0" by (rule vworkspace_epoch[OF state])
  have active: "\<forall>v<N. (v \<in> U) \<longleftrightarrow> ua!v" unfolding mark by simp
  have pos: "0 < bitsize" using Gr.bpos by arith
  note ball = Q.wvsball_spec[where b=bitsize and B="limit b", unfolded nat_int,
    OF degrees len(1) active len(2) sizes keys(1,2) pos keys(3) ws(2-5)]
  note K = Kvprobe_ops
  note search = spec_weaken[OF ball costmult_mono_right[OF K(1)]]
  let ?W = "max_snat LENGTH('l)"
  have small: "2 < ?W" "2*D < ?W" "limit b < ?W" "2*M < ?W" "2*M+1 < ?W"
    using sizes(2) budget(1,2) cube_fit(3)[OF fit(1)] by arith+
  have v: "src_id < length mass" using Q.c len(2) by simp
  note cap = wcd_simr[OF small(1,2) K(4), unfolded simr_def tick_simps]
  note advance = wsuc_simr[OF fit(3) K(5), unfolded simr_def tick_simps]
  have price: "1+(1+(1+(3722*bitsize*(limit b+1)+(1+(1+(120*(limit b+1)+(1+0)))))))
       \<le> (3722*bitsize+126)*(limit b+1)" by (simp only: distrib_right; arith)
  have read: "wbatch_rank TYPE('l) reader_mass pts bt Gr.L M (2*M+1) Gr.G1 Gr.J1 D den stop ik
         \<le> SPECT (emb (\<lambda>x. batch_rank_abs x = decision b \<and> cert b (map hrec pts) \<and>
           vworkspace_ok N z w C (Suc t) (la,se,qq,Suc t)) (lift_acost ((120*(limit b+1)) *m Kvprobe)))"
    if res: "Q.vball_post z w C (limit b) (la,se,qq,pts,stop,ik)" for la se qq pts stop ik
  proof -
    note post = Q.vworkspace_next[OF res]
    note tr = trace[OF post(2,3)]
    note rank = spec_weaken[OF wide_spec[OF tr post(2,3) len(3,4) budget fit(1,2)]
      costmult_mono_right[OF K(2)]]
    show ?thesis by (rule spec_postK[OF rank]) (rule conjI, erule sym, rule conjI[OF tr post(1)])
  qed
  show ?thesis unfolding wvprobe_def ws(1) prod.case
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_bindK[OF cap], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF v K(3)]], hypsubst)
    apply (rule spec_assertK[OF small(3)])
    apply (rule spec_bindK[OF specc2_K[OF K(5)]], hypsubst)
    apply (rule bind_sixK[OF search], assumption)
    apply (rule spec_assertK, use small in blast)
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(5)]], hypsubst)
    apply (rule spec_bindK, rule read, assumption)
    apply (rule spec_bindK[OF advance], hypsubst)
    apply (rule spec_retK)
    by (simp only: fst_conv snd_conv)
qed

lemmas wvprobe_llvm =
  llvm_costed_refinement[OF wvprobe_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vwide_probe]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vswide.wvprobe_llvm wfR2_Kvprobe})
  then () else error "Unexpected oracle in the seeded vEB search"
\<close>

subsection \<open>Installing seeds and retaining both search traces\<close>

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
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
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
