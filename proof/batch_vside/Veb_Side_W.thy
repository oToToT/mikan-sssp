section \<open>From a local search to the three pieces of a cut\<close>
theory Veb_Side_W
  imports "Mikan_Batch_Vlocal.Local_Grid_W" "Mikan_Batch_Gridreader.Capped_Reader_W"
    "Mikan_Batch_Vtrace.Veb_Trace" "Mikan_Batch_Vdecision.Veb_Decision_W"
begin

type_synonym vrow = "nat list \<times> nat list \<times> nat list"
type_synonym vparams = "nat \<times> nat \<times> int list \<times> nat list \<times> nat list \<times> nat \<times> nat \<times> int \<times> deep_config"
type_synonym vside = "(nat \<times> nat) list \<times> wrs \<times> vworkspace"

abbreviation "vrow_assn TY \<equiv> wgs_nat TY \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a wgs_nat TY"
abbreviation "vparams_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a array_assn (sint_assn' TY)
  \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a wgs_nat TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY
  \<times>\<^sub>a deep_config_assn TY"
abbreviation "vside_assn TY \<equiv> bkt_assn TY \<times>\<^sub>a wrs_assn TY \<times>\<^sub>a vworkspace_assn TY"

definition wvside :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> vworkspace \<Rightarrow> (vside,ecost) nrest" where
  "wvside TY cfg row ua T s bud W =
    (case cfg of (z,bits_key,cst,mass,bt,L,D,cap,g) \<Rightarrow> case row of (st,to,eid) \<Rightarrow> doN {
      (W,pts,stop,ik) \<leftarrow> wvlocal TY z bits_key st to eid cst ua mass cap s bud W;
      answer \<leftarrow> wcap_read TY mass pts bt L T D g stop ik;
      RETURN (pts,answer,W) })"

sepref_register "wvside TYPE('l::len2)"
sepref_def wvside_impl is "uncurry6 (PR_CONST (wvside TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vside_assn TYPE('l)"
  unfolding PR_CONST_def wvside_def
  by sepref_solver

definition Kvside :: "(char list,nat) acost" where
  "Kvside = Kvs Kveb + Kcapped + cost ''if'' 4"

lemma wfR2_Kvside: "wfR2 Kvside"
  by (simp add: Kvside_def wfR2_Kvs wfR2_Kveb wfR2_Kcapped)

lemma Kvside_ops: "Kvs Kveb \<le> Kvside" "Kcapped \<le> Kvside" "cost ''if'' 4 \<le> Kvside"
  unfolding Kvside_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "side_spec P n \<equiv> SPECT (emb P (lift_acost (n *m Kvside)))"

context local_grid_ram
begin

abbreviation "side_params \<equiv>
  (vq_sentinel N,bits N,cst,mass,btab,L,D,int (2*D),grid_words D Gr.G0 Gr.N0)"
abbreviation "side_row out \<equiv> (st out,to out,eid out)"

definition vside_post where
  "vside_post P t out U s bud result \<longleftrightarrow> (case result of (pts,z,W) \<Rightarrow>
    vside_ok P bud (cap_side P out U s bud) pts z \<and> vq_local m (Suc t) W)"

lemma side_read:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" and s: "s \<in> U" and bud: "bud \<le> G.vol P"
    and post: "vlocal_post m t out U s bud (W,pts,stop,ik)"
  shows "doN {
    z \<leftarrow> wcap_read TYPE('l) mass pts btab L (G.vol P) D (grid_words D Gr.G0 Gr.N0) stop ik;
    RETURN (pts,z,W) } \<le> side_spec (vside_post P t out U s bud) (106*bud+113)"
proof -
  let ?ps = "map hrec pts"
  let ?inc = "if stop then Some (int ik) else None"
  note info = post[unfolded vlocal_post_def prod.case]
  have len: "length pts \<le> bud" and vol: "vol_pts mass ?ps \<le> bud" and sub: "set (map snd ?ps) \<subseteq> U"
    using info by blast+
  have idx: "\<forall>x\<in>set pts. snd x < length mass"
    using sub U P region unfolding mass_len by (auto simp: hrec_def)
  note size = local_read_bounds[OF P bud len vol]
  have eq: "cap_read (G.vol P) ?ps ?inc = cap_side P out U s bud"
    by (rule cap_read_any[OF subset_trans[OF U P] s]) (use info in blast)+
  note read = wcap_read_spec[OF refl idx size(1,2) _ word, where stop=stop and ik=ik, unfolded eq length_map]
  show ?thesis
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF spec_weaken[OF read costmult_mono_right[OF Kvside_ops(2)]]], rule size(3), assumption)
     apply (rule spec_retK[where n=0], unfold vside_post_def vside_ok_def prod.case)
     apply (use info sub U in blast)
    using len by linarith
qed

theorem wvside_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" and s: "s \<in> U"
    and ua: "marked ua = U" "length ua = N" and bud: "bud \<le> G.vol P"
    and epoch: "t+1 < max_snat LENGTH('l)" and ok: "vq_local m t W"
  shows "wvside TYPE('l) side_params (side_row out) ua (G.vol P) s bud W
    \<le> side_spec (vside_post P t out U s bud) (3722*b*(bud+1)+1+(106*bud+113))"
proof -
  note run = wvlocal_spec[OF subset_trans[OF U P] s ua mass_len depth bounds(1) word(1) bounds(2,3)
    epoch ok, where out=out and bud=bud]
  show ?thesis unfolding wvside_def prod.case
    apply (rule spec_bindK[OF spec_weaken[OF run costmult_mono_right[OF Kvside_ops(1)]]])
    subgoal for x by (cases x, simp only: prod.case, rule side_read[OF P U s bud], assumption)
    done
qed

lemmas wvside_llvm =
  llvm_costed_refinement[OF wvside_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvside_spec]

end

end
