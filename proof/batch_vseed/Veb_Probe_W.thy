section \<open>The wide reader on a vEB search from a set of seeds\<close>
theory Veb_Probe_W
  imports Veb_Workspace "Mikan_Batch_LLVM.Batch_Probe_W" "Mikan_Batch_Vtrace.Veb_Trace"
begin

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

end
