section \<open>Local search from a single centre\<close>
theory Veb_Pair_W
  imports "Mikan_Batch_Vseed.Veb_Rows_W" "Mikan_Batch_Gridreader.Capped_Reader_W"
    "Mikan_Batch_Grids.Capped_Geometry"
begin

type_synonym vlocal_result = "vworkspace \<times> (nat \<times> nat) list \<times> bool \<times> nat"

abbreviation "vlocal_assn TY \<equiv> vworkspace_assn TY \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TY"

definition wvlocal :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vworkspace \<Rightarrow> (vlocal_result,ecost) nrest" where
  "wvlocal TY z bits_key st to eid cst ua mass cap s bud W = (case W of (lab,seen,q,t) \<Rightarrow> doN {
     (lab,seen,q,pts,stop,ik) \<leftarrow> wvsball TY z bits_key st to eid cst ua mass cap t s bud lab seen q;
     j \<leftarrow> wsuc TY t;
     RETURN ((lab,seen,q,j),pts,stop,ik) })"

sepref_register "wvlocal TYPE('l::len2)"
sepref_def wvlocal_impl is "uncurry11 (PR_CONST (wvlocal TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vlocal_assn TYPE('l)"
  unfolding PR_CONST_def wvlocal_def
  by sepref_solver

context band_ram
begin

abbreviation "vq_local m t \<equiv> vworkspace_ok N (vq_sentinel N) (bits N) (vq_capacity N m) t"

definition vlocal_post :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vlocal_result \<Rightarrow> bool" where
  "vlocal_post m t out U s bud result \<longleftrightarrow> (case result of (W,pts,stop,ik) \<Rightarrow>
    vq_local m (Suc t) W \<and>
    bsearch.ball_post N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s (int (2*D))
      bud (map hrec pts) (if stop then Some (int ik) else None) \<and>
    (\<forall>z. (if stop then Some (int ik) else None) = Some z \<longrightarrow>
      bud < bsearch.layer_volume N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s z) \<and>
    length pts \<le> bud \<and> vol_pts mass (map hrec pts) \<le> bud \<and>
    distinct (map snd (map hrec pts)) \<and> set (map snd (map hrec pts)) \<subseteq> U \<and>
    sorted (map fst (map hrec pts)))"

lemma wvlocal_spec:
  assumes U: "U \<subseteq> V" and s: "s \<in> U" and ua: "marked ua = U" "length ua = N"
    and mass: "length mass = N" and T: "bits N \<le> L"
    and C: "bconst H" and fit: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l::len2)"
    and m: "m \<le> H" "\<And>dir. length (to dir) \<le> m"
    and epoch: "t+1 < max_snat LENGTH('l)"
    and ok: "vq_local m t W"
  shows "wvlocal TYPE('l) (vq_sentinel N) (bits N) (st out) (to out) (eid out) cst ua mass (int (2*D)) s bud W
      \<le> vspec Kveb (vlocal_post m t out U s bud) (3722*b*(bud+1)+1)"
proof -
  have sn: "s < N" using U s region by blast
  interpret S: bsearch N "st out" "to out" "eid out" cst "\<lambda>v. v \<in> U" mass s "int (2*D)" t
    by unfold_locales (use csr sn in auto)
  obtain lab seen q where W: "W=(lab,seen,q,t)" "length lab=N" "length seen=N" "\<forall>v<N. seen!v<t"
    "vqrep (vq_sentinel N) (bits N) (vq_capacity N m) q {#} 0" by (rule vworkspace_epoch[OF ok])
  note bounds = vq_machine[OF C fit m]
  have active: "\<forall>v<N. (v \<in> U) = ua!v" using ua(1) by (auto simp: marked_def)
  have nodes: "2*N+1 < max_snat LENGTH('l)" using bounds(2) by arith
  have weights: "nat (int (2*D)) + mag cst < max_snat LENGTH('l)"
    using C cube_fit(1)[OF fit] unfolding bconst_def by (simp; arith)
  have key: "nat (int (2*D)) < vq_sentinel N" using vq_diameter(3) by (simp only: nat_int)
  have b: "0 < b" using b_pos by arith
  note search = S.wvsball_spec[OF degree ua(2) active mass nodes weights bounds(1) key
    vq_depth_at[OF T] b bounds(3) W(2-5), where B=bud]
  note advance = wsuc_simr[OF epoch Kvs_ops(11)[where Kq=Kveb], unfolded simr_def tick_simps]
  show ?thesis unfolding W(1) wvlocal_def prod.case
    apply (rule spec_bindK[OF search], assumption)
    subgoal premises res for x
    proof -
      obtain l a q' pts stop ik where x: "x = (l,a,q',pts,stop,ik)" by (cases x)
      note post = S.vworkspace_next[OF res[unfolded x]]
      have len: "length pts \<le> bud" using S.ball_post_length[OF post(2) mass_pos] by simp
      have inside: "set (map snd (map hrec pts)) \<subseteq> U" using S.post_ok[OF post(2) s] by simp
      show ?thesis unfolding x prod.case
        apply (rule spec_bindK[OF advance, where b=0, unfolded add_0_right], hypsubst)
        apply (rule spec_retK, unfold vlocal_post_def prod.case)
        apply (intro conjI post len inside)
        using post(2) unfolding S.ball_post_def vol_pts_def by blast+
    qed
    done
qed

lemmas wvlocal_llvm =
  llvm_costed_refinement[OF wvlocal_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvlocal_spec]

end

subsection \<open>Machine bounds shared by the local trials\<close>

locale local_grid_ram = band_ram V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm
  for V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm +
  fixes TY :: "'l::len2 itself" and H m :: nat
  assumes mass_len: "length mass = N" and depth: "bits N \<le> L"
    and bounds: "bconst H" "m \<le> H" "\<And>dir. length (to dir) \<le> m"
    and word: "(H+8)*(H+8)*(H+8) < max_snat LENGTH('l)" "24*L < max_snat LENGTH('l)"
    and grid: "4 * Gr.G0 * Suc Gr.N0 \<le> H" "D * (4 * Gr.G0 * Suc Gr.N0) + cap_peel \<le> H"
    and table: "Tm < length btab"
begin

lemma local_read_bounds:
  assumes P: "P \<subseteq> V" and bud: "bud \<le> G.vol P"
    and len: "length pts \<le> bud" and vol: "vol_pts mass (map hrec pts) \<le> bud"
  shows "rreader.rconst mass (map hrec pts) (G.vol P) Gr.G0 Gr.N0 D cap_peel H"
    "G.vol P < length btab" "x \<le> G.vol P \<Longrightarrow> btab!x = bits x"
proof -
  have tot: "G.vol P \<le> Tm" by (rule order_trans[OF G.vol_mono[OF P subset_refl] Tm])
  interpret R: rreader mass "map hrec pts" btab L "G.vol P" Gr.G0 Gr.N0 D cap_shells cap_peel
    by unfold_locales (rule btab, use tot in arith)
  have H: "Suc (G.vol P) \<le> H" by (rule bconst_TB[OF bounds(1) tot])
  have "1 * Suc Gr.N0 \<le> 4 * Gr.G0 * Suc Gr.N0" by (rule mult_le_mono1) simp
  then have count: "Gr.N0 \<le> H" using grid(1) by (simp only: mult_1; arith)
  have Psize: "G.vol P \<le> H" using H by arith
  note bound = order_trans[OF bud Psize]
  show "rreader.rconst mass (map hrec pts) (G.vol P) Gr.G0 Gr.N0 D cap_peel H"
    unfolding R.rconst_def length_map
    by (intro conjI order_trans[OF len bound] order_trans[OF vol bound] grid Psize count)
  show "G.vol P < length btab" using tot table by arith
  show "x \<le> G.vol P \<Longrightarrow> btab!x = bits x" by (rule btab) (use tot in arith)
qed

end

subsection \<open>Deciding one budgeted trial from the two reader outputs\<close>

text \<open>The two traces are separately owned arrays. The original word operation
  \<open>wearly\<close> keeps exactly one of them, including when the answer is heavy
  or the budget is inconclusive. Only a cut uses its four positions.\<close>

definition vside_ok :: "nat set \<Rightarrow> nat \<Rightarrow> nat band_side \<Rightarrow> (nat \<times> nat) list \<Rightarrow> wrs \<Rightarrow> bool" where
  "vside_ok P bud side pts z \<longleftrightarrow>
    length pts \<le> bud \<and> distinct (map snd (map hrec pts)) \<and> set (map snd (map hrec pts)) \<subseteq> P \<and>
    Reader_RAM.rabs (map hrec pts) (zab z) = side"

definition vdecision_ok :: "nat set \<Rightarrow> nat \<Rightarrow> nat band_trial option \<Rightarrow> wtr \<Rightarrow> bool" where
  "vdecision_ok P bud answer x \<longleftrightarrow> map_option rtabs (wtab x) = answer \<and>
     (\<forall>r. wtab x = Some r \<longrightarrow> rsize r \<le> bud \<and> (r \<noteq> RTHeavy \<longrightarrow> rgood P r))"

lemma vdecision_flag:
  "vdecision_ok P bud answer x \<Longrightarrow> fst x \<longleftrightarrow> answer \<noteq> None"
  unfolding vdecision_ok_def wtab_def by (auto split: prod.splits if_splits)

lemma vdecision_abs:
  assumes side1: "vside_ok P bud side1 p1 z1" and side2: "vside_ok P bud side2 p2 z2"
    and d: "wtab x = rearly (map hrec p1) (zab z1) (map hrec p2) (zab z2)"
  shows "vdecision_ok P bud (band_early side1 side2) x"
proof -
  have e: "map_option rtabs (wtab x) = band_early side1 side2"
    unfolding d rearly_abs using side1 side2 unfolding vside_ok_def by simp
  have l: "length (map hrec p1) \<le> bud" "length (map hrec p2) \<le> bud"
    using side1 side2 unfolding vside_ok_def by simp_all
  show ?thesis unfolding vdecision_ok_def
  proof (intro conjI e allI impI)
    fix r assume r: "wtab x = Some r"
    show "rsize r \<le> bud" by (rule rearly_size[OF r[unfolded d] l])
  next
    fix r assume r: "wtab x = Some r" "r \<noteq> RTHeavy"
    show "rgood P r" by (rule rearly_good[OF r(1)[unfolded d] r(2)])
      (use side1 side2 in \<open>auto simp: vside_ok_def\<close>)
  qed
qed

lemma vdecision_spec:
  assumes "vside_ok P bud side1 p1 z1" "vside_ok P bud side2 p2 z2"
  shows "wearly z1 p1 z2 p2 \<le> SPECT (emb (vdecision_ok P bud (band_early side1 side2))
    (lift_acost (cost ''if'' 4)))"
  by (rule spec_postK[OF wearly_spec]) (rule vdecision_abs[OF assms], assumption)

context band_csr
begin

abbreviation "vattempt P U W s bud \<equiv> band_early (cap_side P True U s bud) (cap_side P False W s bud)"

lemma cap_decide_spec:
  assumes "vside_ok P bud (cap_side P True U s bud) p1 z1"
    "vside_ok P bud (cap_side P False W s bud) p2 z2"
  shows "wearly z1 p1 z2 p2 \<le> SPECT (emb (vdecision_ok P bud (vattempt P U W s bud))
    (lift_acost (cost ''if'' 4)))"
  by (rule vdecision_spec[OF assms])

end

text \<open>The remaining number of attempts and current budget suffice for control.
  The value spent is used only in the bound, so the loop stores no running sum.
  The caller drops the retained trace before starting another pair of searches.\<close>

definition vtest :: "nat \<Rightarrow> bool \<Rightarrow> (bool,ecost) nrest" where
  "vtest j f = doN {
     nf \<leftarrow> SPECc1 ''add'' Not f;
     c \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 j;
     SPECc2 ''and'' (\<and>) nf c }"

definition vnext :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "vnext TY T j bud f = MIf f (RETURN (j,bud)) (doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*bud < max_snat LENGTH('l) \<and> 1 \<le> j);
     b2 \<leftarrow> SPECc2 ''mul'' (*) 2 bud;
     k \<leftarrow> SPECc2 ''sub'' (-) j 1;
     le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) b2 T;
     nb \<leftarrow> MIf le (RETURN b2) (RETURN T);
     RETURN (k,nb) })"

definition vdrop :: "wtr \<Rightarrow> (unit,ecost) nrest" where
  "vdrop x = (case x of (f,h,out,pts,a,b,c,d) \<Rightarrow> wforget pts)"

sepref_register vtest "vnext TYPE('l::len2)" vdrop

sepref_def vtest_impl is "uncurry vtest"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding vtest_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def vnext_impl is "uncurry3 (PR_CONST (vnext TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def vnext_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def vdrop_impl is "vdrop"
  :: "(wtr_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding vdrop_def
  by sepref_solver

lemma vtest_spec:
  "vtest j f \<le> SPECT (emb (\<lambda>x. x=(\<not>f \<and> 0<j))
     (lift_acost (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)))"
  unfolding vtest_def SPECc1_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (rule emb_leI) (simp_all add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma vnext_spec:
  assumes "2 < max_snat LENGTH('l::len2)" "2*bud < max_snat LENGTH('l)" "1 \<le> j"
  shows "vnext TYPE('l) T j bud f \<le> SPECT (emb (\<lambda>x. x=(if f then (j,bud) else (j-1,min (2*bud) T)))
     (lift_acost (cost ''if'' 2 + cost ''mul'' 1 + cost ''sub'' 1 + cost ''icmp_sle'' 1)))"
  unfolding vnext_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule emb_leI, simp add: min_def, (unfold lift_acost_propagate lift_acost_cost)?,
    sc_solve, simp add: sym_cost_simps lift_acost_zero)+
  using assms by blast

lemma vdrop_spec: "vdrop x \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding vdrop_def wforget_def by (simp add: lift_acost_zero split: prod.splits)

lemmas vdecision_llvm =
  llvm_costed_refinement[OF wearly_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vdecision_spec]
lemmas vtest_llvm =
  llvm_costed_refinement[OF vtest_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vtest_spec]
lemmas vnext_llvm =
  llvm_costed_refinement[OF vnext_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vnext_spec]
lemmas vdrop_llvm =
  llvm_costed_refinement[OF vdrop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] vdrop_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vdecision_llvm vtest_llvm vnext_llvm vdrop_llvm
      band_csr.cap_decide_spec vdecision_flag})
  then () else error "Unexpected oracle in the capped trial decision"
\<close>

subsection \<open>From a local search to the three pieces of a cut\<close>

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

subsection \<open>Running the two directions at the same budget\<close>

type_synonym vdecision = "wtr \<times> vworkspace"
abbreviation "vdecision_assn TY \<equiv> wtr_assn TY \<times>\<^sub>a vworkspace_assn TY"

definition wvattempt :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> bool list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vworkspace \<Rightarrow> (vdecision,ecost) nrest" where
  "wvattempt TY cfg f g ua wa T s bud X = doN {
     (p1,z1,X) \<leftarrow> wvside TY cfg f ua T s bud X;
     (p2,z2,X) \<leftarrow> wvside TY cfg g wa T s bud X;
     y \<leftarrow> wearly z1 p1 z2 p2;
     RETURN (y,X) }"

sepref_register "wvattempt TYPE('l::len2)"
sepref_def wvattempt_impl is "uncurry8 (PR_CONST (wvattempt TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vdecision_assn TYPE('l)"
  unfolding PR_CONST_def wvattempt_def
  by sepref_solver

context local_grid_ram
begin

definition pair_post where
  "pair_post P t U W s bud result \<longleftrightarrow> (case result of (x,Y) \<Rightarrow>
     vdecision_ok P bud (vattempt P U W s bud) x \<and> vq_local m (t+2) Y)"

lemma decide_pair:
  assumes p: "vside_post P t True U s bud (p1,z1,X)"
    and q: "vside_post P (Suc t) False W s bud (p2,z2,Y)"
  shows "doN { y \<leftarrow> wearly z1 p1 z2 p2; RETURN (y,Y) }
    \<le> side_spec (pair_post P t U W s bud) (1+0)"
proof -
  have tt: "t+2 = Suc (Suc t)" by arith
  note left = p[unfolded vside_post_def prod.case]
  note right = q[unfolded vside_post_def prod.case]
  note choose = cap_decide_spec[OF conjunct1[OF left] conjunct1[OF right]]
  show ?thesis
    apply (rule spec_bindK[OF spec_oneK[OF choose Kvside_ops(3)]])
    apply (rule spec_retK)
    by (simp only: pair_post_def prod.case tt
        conjunct2[OF right] simp_thms)
qed

abbreviation "side_rate bud \<equiv> 3722*b*(bud+1)+1+(106*bud+113)"
abbreviation "pair_rate bud \<equiv> side_rate bud+(side_rate bud+(1+0))"

theorem wvattempt_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N"
    and bud: "bud \<le> G.vol P" and epoch: "t+2 < max_snat LENGTH('l)" and ok: "vq_local m t X"
  shows "wvattempt TYPE('l) side_params (side_row True) (side_row False) ua wa (G.vol P) s bud X
      \<le> side_spec (pair_post P t U W s bud) (pair_rate bud)"
proof -
  have time: "t+1 < max_snat LENGTH('l)" "Suc t+1 < max_snat LENGTH('l)" using epoch by arith+
  note left = wvside_spec[OF P U(1) IntD1[OF s] ua bud time(1) ok, where out=True]
  note right = wvside_spec[OF P U(2) IntD2[OF s] wa bud time(2), where out=False]
  show ?thesis unfolding wvattempt_def
    apply (rule spec_bindK[OF left])
    subgoal premises x for x
    proof -
      obtain p z Y where px: "x=(p,z,Y)" by (cases x)
      note one = x[unfolded px]
      note mem = conjunct2[OF one[unfolded vside_post_def prod.case]]
      show ?thesis unfolding px prod.case
        apply (rule spec_bindK[OF right[OF mem]])
        subgoal for y by (cases y, simp only: prod.case, rule decide_pair[OF one], assumption)
        done
    qed
    done
qed

lemmas wvattempt_llvm =
  llvm_costed_refinement[OF wvattempt_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvattempt_spec]

end

end
