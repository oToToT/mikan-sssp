section \<open>Collecting the capped trials in order\<close>
theory Veb_Collection
  imports "Mikan_Batch_Vside.Veb_Pair_W" "Mikan_Batch_Grids.Capped_Geometry"
begin

hide_const (open) Correctness.cost

sepref_register mop_oarray_upd

text \<open>The state stores the next position in the list of centres, two masks with
  their volumes, the reusable search workspace and the cuts in chronological
  order. The final two fields use the result codes of Trial_W. Testing the
  two volumes before the end of the list matters when the very last trial
  supplies the cut that finishes a side.\<close>

type_synonym vregions = "bool list \<times> bool list \<times> nat \<times> nat"
type_synonym vcstate = "nat \<times> vregions \<times> vworkspace \<times> wcut option list \<times> nat \<times> nat \<times> nat"
type_synonym vcallback = "vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat
  \<Rightarrow> vworkspace \<Rightarrow> (vdecision,ecost) nrest"
abbreviation "vregions_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a
    snat_assn' TY \<times>\<^sub>a snat_assn' TY"
abbreviation "vcstate_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a vregions_assn TY \<times>\<^sub>a vworkspace_assn TY
    \<times>\<^sub>a eoarray_assn (wcut_assn TY) \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

definition wvcgate :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wvcgate TY T np i vU vW = doN {
    ASSERT (4 < max_snat LENGTH('l) \<and> 4*vU < max_snat LENGTH('l)
      \<and> 4*vW < max_snat LENGTH('l) \<and> 3*T < max_snat LENGTH('l));
    u \<leftarrow> SPECc2 ''mul'' (*) 4 vU;
    w \<leftarrow> SPECc2 ''mul'' (*) 4 vW;
    t \<leftarrow> SPECc2 ''mul'' (*) 3 T;
    su \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) u t;
    sw \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) w t;
    e \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) np i;
    MIf su (RETURN 3) (MIf sw (RETURN 4) (MIf e (RETURN 1) (RETURN 0))) }"

definition wvcmark :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> vparams \<Rightarrow> bool \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat
    \<Rightarrow> vregions \<Rightarrow> (vregions,ecost) nrest" where
  "wvcmark TY n cfg out pts a regs = (case cfg of (z,w,c,mass,bt,L,D,cap,g) \<Rightarrow>
    case regs of (ua,wa,vU,vW) \<Rightarrow> MIf out
      (doN { (ua,vU) \<leftarrow> wunmark TY n mass pts a ua vU; RETURN (ua,wa,vU,vW) })
      (doN { (wa,vW) \<leftarrow> wunmark TY n mass pts a wa vW; RETURN (ua,wa,vU,vW) }))"

definition wvcput :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> vparams \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vregions \<Rightarrow> wcut option list
   \<Rightarrow> nat \<Rightarrow> vdecision \<Rightarrow> (vcstate,ecost) nrest" where
  "wvcput TY n cfg i s regs cs k y = (case y of ((f,h,out,pts,a,b,c,d),X) \<Rightarrow> doN {
    ASSERT (2 < max_snat LENGTH('l));
    MIf h (doN { wforget pts; RETURN (i,regs,X,cs,k,2,s) })
      (doN {
        regs \<leftarrow> wvcmark TY n cfg out pts a regs;
        cs \<leftarrow> mop_oarray_upd cs k (out,pts,a,b,c,d);
        ASSERT (k+1 < max_snat LENGTH('l));
        j \<leftarrow> SPECc2 ''add'' (+) k 1;
        RETURN (i,regs,X,cs,j,0,0) }) })"

definition wvccond :: "vcstate \<Rightarrow> (bool,ecost) nrest" where
  "wvccond x = (case x of (i,regs,X,cs,k,f,s) \<Rightarrow> SPECc2 ''icmp_eq'' (=) f 0)"

definition wvcbody :: "'l::len2 itself \<Rightarrow> vcallback \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> vcstate \<Rightarrow> (vcstate,ecost) nrest" where
  "wvcbody TY H cfg f g n T Ps np x = (case x of (i,(ua,wa,vU,vW),X,cs,k,code,sc) \<Rightarrow> doN {
     z \<leftarrow> wvcgate TY T np i vU vW;
     go \<leftarrow> SPECc2 ''icmp_eq'' (=) z 0;
     MIf go (doN {
       s \<leftarrow> mop_array_nth Ps i;
       u \<leftarrow> mop_array_nth ua s;
       w \<leftarrow> mop_array_nth wa s;
       both \<leftarrow> SPECc2 ''and'' (\<and>) u w;
       ASSERT (i+1 < max_snat LENGTH('l));
       j \<leftarrow> SPECc2 ''add'' (+) i 1;
       MIf both (doN {
         y \<leftarrow> H cfg f g ua wa T s X;
         wvcput TY n cfg j s (ua,wa,vU,vW) cs k y })
         (RETURN (j,(ua,wa,vU,vW),X,cs,k,0,0)) })
       (RETURN (i,(ua,wa,vU,vW),X,cs,k,z,0)) })"

definition wvcloop :: "'l::len2 itself \<Rightarrow> vcallback \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> vcstate \<Rightarrow> (vcstate,ecost) nrest" where
  "wvcloop TY H cfg f g n T Ps np x = monadic_WHILEIT (\<lambda>_. True) wvccond (wvcbody TY H cfg f g n T Ps np) x"

sepref_register "wvcgate TYPE('l::len2)" "wvcmark TYPE('l::len2)" "wvcput TYPE('l::len2)" wvccond

sepref_def wvcgate_impl is "uncurry4 (PR_CONST (wvcgate TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wvcgate_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wvcmark_impl is "uncurry5 (PR_CONST (wvcmark TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vparams_assn TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vregions_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a vregions_assn TYPE('l)"
  unfolding PR_CONST_def wvcmark_def by sepref_solver

sepref_def wvcput_impl is "uncurry7 (PR_CONST (wvcput TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vparams_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vregions_assn TYPE('l))\<^sup>d
      *\<^sub>a (eoarray_assn (wcut_assn TYPE('l)))\<^sup>d *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (vdecision_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vcstate_assn TYPE('l)"
  unfolding PR_CONST_def wvcput_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wvccond_impl is "wvccond" :: "(vcstate_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wvccond_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context
  fixes H :: vcallback and HI
  assumes H_rule [sepref_fr_rules]:
    "(uncurry7 HI, uncurry7 (PR_CONST H)) \<in>
      (vparams_assn TYPE('l::len2))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vdecision_assn TYPE('l)"
begin

sepref_register "PR_CONST H" "wvcbody TYPE('l::len2) H" "wvcloop TYPE('l::len2) H"

sepref_def wvcbody_impl is "uncurry7 (PR_CONST (wvcbody TYPE('l::len2) H))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vcstate_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vcstate_assn TYPE('l)"
  unfolding PR_CONST_def wvcbody_def
  apply (subst PR_CONST_def[of H, symmetric])
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wvcloop_impl is "uncurry7 (PR_CONST (wvcloop TYPE('l::len2) H))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vcstate_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vcstate_assn TYPE('l)"
  unfolding PR_CONST_def wvcloop_def
  by sepref_solver

end

subsection \<open>The invariant of the centre loop\<close>

definition Kvc :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kvc C = C + Ku + blk_kb + for_it_cost + cost ''mul'' 1 + cost ''icmp_sle'' 1 + cost ''and'' 1"

lemma vccost_parts:
  "C \<le> Kvc C" "Ku \<le> Kvc C" "blk_kb \<le> Kvc C" "for_it_cost \<le> Kvc C"
  "cost ''mul'' 1 \<le> Kvc C" "cost ''icmp_sle'' 1 \<le> Kvc C" "cost ''and'' 1 \<le> Kvc C"
  unfolding Kvc_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kvc: "wfR2 C \<Longrightarrow> wfR2 (Kvs (Kvc C))"
  by (rule wfR2_Kvs) (simp add: Kvc_def Ku_def wfR2_blk_um wfR2_blk_kb for_it_cost_def for_exit_cost_def)

abbreviation "vc_spec C P n \<equiv> vspec (Kvc C) P n"
lemmas vccost = acost_le_trans_nat[OF _ Kvs_ops(1)]
lemmas vcmul = specc2_K[OF vccost[OF vccost_parts(5)]]
lemmas vcle = specc2_K[OF vccost[OF vccost_parts(6)]]
lemmas vcand = specc2_K[OF vccost[OF vccost_parts(7)]]

definition vcgate :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "vcgate T np i a b = (if 4*a \<le> 3*T then 3 else if 4*b \<le> 3*T then 4 else if np \<le> i then 1 else 0)"

lemma wvcgate_spec:
  assumes "4 < max_snat LENGTH('l::len2)" "4*a < max_snat LENGTH('l)"
    "4*b < max_snat LENGTH('l)" "3*T < max_snat LENGTH('l)"
  shows "wvcgate TYPE('l) T np i a b \<le> vc_spec C (\<lambda>x. x = vcgate T np i a b) 9"
proof -
  have eq: "(9::nat) = 1+(1+(1+(1+(1+(1+(((0+1)+1)+1))))))" by simp
  show ?thesis unfolding wvcgate_def eq
    apply (rule spec_assertK, use assms in blast)
    apply (rule spec_bindK[OF vcmul], hypsubst)+
    apply (rule spec_bindK[OF vcle], hypsubst)+
    apply (rule vsif, rule spec_retK, simp add: vcgate_def)
    apply (rule vsif, rule spec_retK, simp add: vcgate_def)
    by (rule vsif) (rule spec_retK, simp add: vcgate_def)+
qed

context local_grid_ram
begin

definition vcreg :: "nat set \<Rightarrow> nat set \<Rightarrow> vregions \<Rightarrow> bool" where
  "vcreg U W rr \<longleftrightarrow> (case rr of (ua,wa,vU,vW) \<Rightarrow>
     marked ua = U \<and> marked wa = W \<and> length ua=N \<and> length wa=N \<and> vU=G.vol U \<and> vW=G.vol W)"

abbreviation "vcU out U A \<equiv> if out then U-A else U"
abbreviation "vcW out W A \<equiv> if out then W else W-A"

lemma wvcmark_spec:
  assumes rr: "vcreg U W regs" and a: "A=rslice (map hrec pts) j"
    and pay: "length pts \<le> p" "p < max_snat LENGTH('l)"
  shows "wvcmark TYPE('l) N side_params out pts j regs \<le>
    vc_spec C (vcreg (vcU out U A) (vcW out W A)) (10*p+2)"
proof -
  obtain ua wa where r: "regs=(ua,wa,G.vol U,G.vol W)" "marked ua=U" "marked wa=W"
    "length ua=N" "length wa=N" using rr by (cases regs) (auto simp: vcreg_def)
  have m: "min j (length pts) < max_snat LENGTH('l)" using pay by arith
  have eq: "10*p+2 = (10*p+1+0)+1" by simp
  show ?thesis unfolding r(1) wvcmark_def prod.case eq
    apply (rule vsif)
    subgoal premises out
    proof -
    note h = unmark_spec[OF r(4), of "G.vol U" j "map hrec pts", unfolded r(2), OF refl]
    note u = wunmark_spec[OF refl mass_len r(4) m, where v="G.vol U"]
    have cost: "ttime (unmark ua (G.vol U) j (map hrec pts)) \<le> 10*p+1" using h pay(1) by simp
    show ?thesis
      apply (rule spec_bindK[OF spec_moreK[OF spec_weaken[OF u costmult_mono_right[OF vccost[OF vccost_parts(2)]]] cost]])
      apply hypsubst
      apply (simp only: case_prod_unfold)
      apply (rule spec_retK)
      using h r a out by (auto simp: vcreg_def rslice_def)
    qed
    subgoal premises out
    proof -
    note h = unmark_spec[OF r(5), of "G.vol W" j "map hrec pts", unfolded r(3), OF refl]
    note u = wunmark_spec[OF refl mass_len r(5) m, where v="G.vol W"]
    have cost: "ttime (unmark wa (G.vol W) j (map hrec pts)) \<le> 10*p+1" using h pay(1) by simp
    show ?thesis
      apply (rule spec_bindK[OF spec_moreK[OF spec_weaken[OF u costmult_mono_right[OF vccost[OF vccost_parts(2)]]] cost]])
      apply hypsubst
      apply (simp only: case_prod_unfold)
      apply (rule spec_retK)
      using h r a out by (auto simp: vcreg_def rslice_def)
    qed
    done
qed

end

context local_grid_ram
begin

lemma wvcput_heavy:
  assumes ans: "vdecision_ok P p (Some Band_Heavy) x"
  shows "wvcput TYPE('l) N side_params i s regs cs nc (x,X) \<le>
    vc_spec C (\<lambda>z. z=(i,regs,X,cs,nc,2,s)) (0+(0+1))"
proof -
  obtain f h out pts a b0 c1 c2 where x: "x=(f,h,out,pts,a,b0,c1,c2)" by (metis prod.exhaust)
  have h using ans unfolding vdecision_ok_def wtab_def x prod.case by (auto simp: rtabs_def split: if_splits)
  show ?thesis unfolding wvcput_def x prod.case
    apply (rule spec_assertK, use cube_fit(1)[OF word(1)] in arith)
    apply (rule spec_moreK[where a="(0+0)+1"])
     apply (rule vsif)
      apply (rule spec_bindK[OF wforget_K], rule spec_retK, simp)
     apply (use \<open>h\<close> in blast)
    by simp
qed

definition stored where
  "stored P p out A B Z U W i nc cs zs X (y::vcstate) \<longleftrightarrow>
    (\<exists>rr cs' z. y=(i,rr,X,cs',Suc nc,0,0) \<and> vcreg (vcU out U A) (vcW out W A) rr \<and>
      length cs'=length cs \<and> cuts_ok (Suc nc) cs' (z#zs) \<and> rgood P z \<and>
      rsize z \<le> p \<and> z \<noteq> RTHeavy \<and> rtabs z = Band_Cut out A B Z)"

lemma wvcput_cut:
  assumes ans: "vdecision_ok P p (Some (Band_Cut out A B Z)) x"
    and rr: "vcreg U W regs" and cs: "cuts_ok nc cuts zs" "nc < length cuts"
      "length cuts < max_snat LENGTH('l)" and pay: "p < max_snat LENGTH('l)"
  shows "wvcput TYPE('l) N side_params i s regs cuts nc (x,X) \<le>
    vc_spec C (stored P p out A B Z U W i nc cuts zs X) (10*p+5)"
proof -
  obtain f h d0 pts a b0 c1 c2 where x: "x=(f,h,d0,pts,a,b0,c1,c2)" by (metis prod.exhaust)
  let ?z = "RTCut out (map hrec pts) a b0 c1 c2"
  have id: "f" "\<not>h" "d0=out" "rtabs ?z = Band_Cut out A B Z"
    using ans unfolding vdecision_ok_def wtab_def x prod.case by (auto simp: rtabs_def split: if_splits)
  have facts: "rsize ?z \<le> p" "rgood P ?z" using ans unfolding vdecision_ok_def wtab_def x prod.case id(3)
    by (simp_all add: id(1,2))
  have A: "A=rslice (map hrec pts) a" using id(4) by (simp add: rtabs_def)
  have len: "length pts \<le> p" using facts(1) by simp
  note mark = wvcmark_spec[OF rr A len pay, where out=out]
  note add = cuts_ok_add(2)[OF cs(1,2), where c="(out,pts,a,b0,c1,c2)", unfolded cutab_def prod.case]
  have plus: "nc+1 = Suc nc" by simp
  have eq: "10*p+5 = ((10*p+2)+(1+(1+0)))+1" by arith
  show ?thesis unfolding wvcput_def x prod.case id(3) eq
    apply (rule spec_assertK, use cube_fit(1)[OF word(1)] in arith)
    apply (rule vsif, use id(2) in blast)
    apply (rule spec_bindK[OF mark])
    apply (rule spec_bindK[OF upd_K[OF cs(2) cuts_ok_add(1)[OF cs(1,2)] Kvs_ops(3)]], hypsubst)
    apply (rule spec_assertK, use cs(2,3) in arith)
    apply (rule spec_bindK[OF vsadd], hypsubst)
    apply (rule spec_retK)
    unfolding stored_def
    apply (rule exI, rule exI, rule exI[of _ ?z])
    apply (rule conjI, unfold plus, rule refl)
    by (intro conjI add facts id(4), simp_all)
qed

end

context local_grid_ram
begin

abbreviation "vcbody TY0 (trial_fn::vcallback) P Ps \<equiv>
  wvcbody TY0 trial_fn side_params (side_row True) (side_row False) N (G.vol P) Ps (length Ps)"

abbreviation "vcloop TY0 (trial_fn::vcallback) P Ps \<equiv>
  wvcloop TY0 trial_fn side_params (side_row True) (side_row False) N (G.vol P) Ps (length Ps)"

lemma wvcbody_spec:
  assumes P: "P\<subseteq>V" "set Ps\<subseteq>P" "length Ps < max_snat LENGTH('l)"
    and sub: "U\<subseteq>P" "W\<subseteq>P" and rr: "vcreg U W regs"
    and gate: "vcgate (G.vol P) (length Ps) i (G.vol U) (G.vol W) = z"
    and stop: "z\<noteq>0 \<Longrightarrow> Q (i,regs,X,cuts,nc,z,0)"
    and skip: "z=0 \<Longrightarrow> Ps!i \<notin> U\<inter>W \<Longrightarrow> Q (Suc i,regs,X,cuts,nc,0,0)"
    and call: "\<And>ua wa. z=0 \<Longrightarrow> Ps!i \<in> U\<inter>W \<Longrightarrow> marked ua=U \<Longrightarrow> length ua=N \<Longrightarrow>
       marked wa=W \<Longrightarrow> length wa=N \<Longrightarrow>
       bindT (trial_fn side_params (side_row True) (side_row False) ua wa (G.vol P) (Ps!i) X)
        (wvcput TYPE('l) N side_params (Suc i) (Ps!i) regs cuts nc) \<le> vc_spec C Q p"
  shows "vcbody TYPE('l) trial_fn P Ps (i,regs,X,cuts,nc,0,0) \<le> vc_spec C Q (17+p)"
proof -
  obtain ua wa where r: "regs=(ua,wa,G.vol U,G.vol W)" "marked ua=U" "marked wa=W"
    "length ua=N" "length wa=N" using rr by (cases regs) (auto simp: vcreg_def)
  have size: "Suc (G.vol P) \<le> H" by (rule bconst_TB[OF bounds(1) order_trans[OF G.vol_mono[OF P(1) subset_refl] Tm]])
  have four: "4 * G.vol P < max_snat LENGTH('l)"
  proof -
    have "4 * G.vol P * 1 \<le> (H+8)*(H+8)*(H+8)" by (intro mult_le_mono) (use size in arith)+
    then show ?thesis using word(1) by (simp only: mult_1_right; arith)
  qed
  have fit: "4 < max_snat LENGTH('l)" "4*G.vol U < max_snat LENGTH('l)"
    "4*G.vol W < max_snat LENGTH('l)" "3*G.vol P < max_snat LENGTH('l)"
    using four G.vol_mono[OF sub(1) P(1)] G.vol_mono[OF sub(2) P(1)] cube_fit(1)[OF word(1)] by arith+
  note g = wvcgate_spec[OF fit, where np="length Ps" and i=i, unfolded gate]
  have eq: "17+p = 9 + (1+((1+(1+(1+(1+(1+(p+1))))))+1))" by arith
  show ?thesis unfolding wvcbody_def r(1) prod.case eq
    apply (rule spec_bindK[OF g], hypsubst)
    apply (rule spec_bindK[OF vscmp], hypsubst)
    apply (rule vsif)
    subgoal premises go
    proof -
      have i: "i < length Ps" using gate go unfolding vcgate_def by (auto split: if_splits)
      have plus: "i+1 = Suc i" by simp
      have s: "Ps!i < N" using nth_mem[OF i] P(1,2) region by blast
      have hit: "(ua!(Ps!i) \<and> wa!(Ps!i)) \<longleftrightarrow> Ps!i \<in> U\<inter>W"
        unfolding r(2,3)[symmetric] marked_def by (simp add: s)
      show ?thesis
        apply (rule spec_bindK[OF vsnth[OF i]], hypsubst)
        apply (rule spec_bindK[OF vsnth[OF s[folded r(4)]]], hypsubst)
        apply (rule spec_bindK[OF vsnth[OF s[folded r(5)]]], hypsubst)
        apply (rule spec_bindK[OF vcand], hypsubst)
        apply (rule spec_assertK, use i P(3) in arith)
        apply (rule spec_bindK[OF vsadd], hypsubst)
        apply (rule vsif)
         apply (simp only: plus r(1)[symmetric])
         apply (rule call[OF go _ r(2,4,3,5)], use hit in blast)
        apply (rule spec_retK)
        using skip[OF go] hit r(1) by simp
    qed
    by (rule spec_retK, rule stop[unfolded r(1)], assumption)
qed

lemma vc_exit:
  assumes "code \<noteq> 0" "Q (i,regs,X,cs,nc,code,s)"
  shows "vcloop TYPE('l) trial_fn P Ps (i,regs,X,cs,nc,code,s) \<le> vc_spec C Q 3"
proof -
  have check: "wvccond (i,regs,X,cs,nc,code,s) \<le> vc_spec C (\<lambda>b. b = (code=0)) 1"
    unfolding wvccond_def prod.case by (rule vscmp)
  have eq: "(3::nat) = 1+(1+(0+1))" by simp
  show ?thesis unfolding wvcloop_def eq by (rule vsloop_step[where c=wvccond, OF check]) (use assms in auto)
qed

lemma vc_step:
  assumes body: "vcbody TYPE('l) trial_fn P Ps (i,regs,X,cs,nc,0,0) \<le> vc_spec C R a"
    and cont: "\<And>y. R y \<Longrightarrow> vcloop TYPE('l) trial_fn P Ps y \<le> vc_spec C Q d0"
  shows "vcloop TYPE('l) trial_fn P Ps (i,regs,X,cs,nc,0,0) \<le> vc_spec C Q (3+a+d0)"
proof -
  have check: "wvccond (i,regs,X,cs,nc,0,0) \<le> vc_spec C (\<lambda>b. b = ((0::nat)=0)) 1"
    unfolding wvccond_def prod.case by (rule vscmp)
  have eq: "3+a+d0 = 1+(1+((a+d0)+1))" by arith
  show ?thesis unfolding wvcloop_def eq
    by (rule vsloop_step[where c=wvccond, OF check], rule spec_bindK[OF body cont[unfolded wvcloop_def]]) simp_all
qed

end

subsection \<open>The retained side of the collection\<close>

text \<open>The ownership array grows at the back. In the invariant its contents
  appear in reverse, so folding the saved cuts onto the remaining answer
  agrees with the order in which the recursive specification joins them.\<close>

fun vcjoin :: "rtrial \<Rightarrow> nat band_cover \<Rightarrow> nat band_cover" where
  "vcjoin RTHeavy c = c"
| "vcjoin (RTCut out ps a b c d) y = join_cut out (rcut (RTCut out ps a b c d)) y"

lemma vcjoin_cut:
  "rtabs z = Band_Cut out A B Z \<Longrightarrow> vcjoin z y = join_cut out (A,B,Z) y"
  by (cases z) (auto simp: rtabs_def)

lemma vcmap_cut:
  assumes cut: "rtabs z = Band_Cut out A B Z"
  shows "map_option (fold vcjoin (z#zs)) y =
    map_option (fold vcjoin zs) (map_option (join_cut out (A,B,Z)) y)"
  by (cases y) (simp_all add: vcjoin_cut[OF cut])

lemma vcf_sums:
  "sum_list (map rsize (filter f (rev zs))) \<le> sum_list (map rsize zs)"
proof -
  have "sum_list (map rsize (filter f xs)) \<le> sum_list (map rsize xs)" for xs
    by (induction xs) auto
  then show ?thesis by (metis rev_map sum_list_rev)
qed

context local_grid_ram
begin

lemma vc_fold:
  "map_option (rcabs ua wa) (map_option (fold rj zs) y) =
    map_option (fold vcjoin zs) (map_option (rcabs ua wa) y)"
proof (induction zs arbitrary: y)
  case Nil then show ?case by (cases y) simp_all
next
  case (Cons z zs)
  have a: "rcabs ua wa (rj z u) = vcjoin z (rcabs ua wa u)" for u
    by (cases z) (simp_all add: rcabs_join)
  show ?case using Cons.IH[of "map_option (rj z) y"] by (cases y) (simp_all add: a)
qed

abbreviation "vc_answer P ss U W \<equiv> band_collect G.vol P (cap_budget_trial P) ss U W"
abbreviation "vc_price ss pay \<equiv> 40*(length ss+1) + (8000+10)*pay"

definition vc_final where
  "vc_final P al n cap t ans (state::vcstate) \<longleftrightarrow>
    (\<exists>i ua wa X cs nc fk sc u zs base. state=(i,(ua,wa,G.vol (marked ua),G.vol (marked wa)),X,cs,nc,fk,sc) \<and>
       length ua=N \<and> length wa=N \<and> marked ua\<subseteq>P \<and> marked wa\<subseteq>P \<and>
       t \<le> u \<and> u \<le> t+al \<and> vq_local m u X \<and>
       length cs=cap \<and> cuts_ok nc cs zs \<and> nc\<le>n \<and> fkab fk sc=Some base \<and> fk\<le>4 \<and>
       (\<forall>z\<in>set zs. rgood P z) \<and> 2*sum_list (map rsize zs) \<le> al \<and>
       map_option (rcabs ua wa) (map_option (fold rj zs) base) = ans \<and>
       collect_more P al n P P (map_option (fold rj zs) base))"

lemma vc_more:
  assumes good: "\<forall>z\<in>set zs. rgood P z" and pay: "2*sum_list (map rsize zs) \<le> al" and len: "length zs \<le> n"
  shows "collect_more P al n P P (map_option (fold rj zs) (Some (RSide sd [])))"
proof -
  have sum: "2*sum_list (map rsize (filter (con sd) (rev zs))) \<le> al"
    by (rule order_trans[OF mult_le_mono2[OF vcf_sums] pay])
  have "length (filter (con sd) (rev zs)) \<le> n"
    by (rule order_trans[OF length_filter_le]) (simp add: len)
  then show ?thesis using good sum unfolding collect_more_def by (auto simp: fold_rj_side)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms local_grid_ram.wvcbody_spec local_grid_ram.vc_more})
  then () else error "Unexpected oracle in Veb_Collection"
\<close>

end
