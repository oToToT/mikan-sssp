theory Mikan_W
  imports Mikan_RAM_LLVM.Public_W Mikan_RAM_LLVM.Band_W
begin

named_theorems mikan_word_checks

(* Source: ScaleNative/Scale_Config.thy *)
section \<open>Initializing the recursive Band configuration at runtime\<close>



type_synonym wscale_config_triple = "nat list \<times> nat list \<times> nat list"
type_synonym wscale_config_dims = "nat \<times> nat \<times> nat \<times> nat"
type_synonym wscale_config_consts = "nat \<times> nat \<times> nat \<times> nat \<times> nat"

abbreviation "wscale_cfg_triple TY \<equiv> wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY"
abbreviation "wscale_cfg_dims TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"
abbreviation "wscale_cfg_consts TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"

text \<open>For a band scale, the common radix quantity \<open>g\<close> divides \<open>L\<close>.
  Dividing first avoids materializing \<open>384 * L + g - 1\<close> or \<open>12 * L\<close>.\<close>

definition wscale_config_params :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wscale_config_consts,ecost) nrest" where
  "wscale_config_params TY L b = doN {
     ASSERT (384 < max_snat LENGTH('l) \<and> 2 * b < max_snat LENGTH('l)
       \<and> 2 * b + 4 < max_snat LENGTH('l) \<and> 7 * b < max_snat LENGTH('l) \<and> b \<noteq> 0);
     b2 \<leftarrow> SPECc2 ''mul'' (*) 2 b;
     eg \<leftarrow> SPECc2 ''add'' (+) b2 4;
     g \<leftarrow> wpub_pow2 TY eg;
     eb \<leftarrow> SPECc2 ''mul'' (*) 7 b;
     p \<leftarrow> wpub_pow2 TY eb;
     ASSERT (g \<noteq> 0);
     lg \<leftarrow> SPECc2 ''udiv'' (div) L g;
     ASSERT (384 * lg < max_snat LENGTH('l) \<and> 12 * lg < max_snat LENGTH('l));
     h \<leftarrow> SPECc2 ''mul'' (*) 384 lg;
     t \<leftarrow> SPECc2 ''mul'' (*) 12 lg;
     lb \<leftarrow> SPECc2 ''udiv'' (div) L b;
     ASSERT (lb + 1 < max_snat LENGTH('l) \<and> lb + 1 + p < max_snat LENGTH('l)
       \<and> eb * t < max_snat LENGTH('l) \<and> lb + 1 + p + eb * t < max_snat LENGTH('l));
     lb1 \<leftarrow> SPECc2 ''add'' (+) lb 1;
     pb \<leftarrow> SPECc2 ''add'' (+) lb1 p;
     z \<leftarrow> SPECc2 ''mul'' (*) eb t;
     bn \<leftarrow> SPECc2 ''add'' (+) pb z;
     ASSERT (4 * g < max_snat LENGTH('l) \<and> 4 * g * h < max_snat LENGTH('l)
       \<and> 4 * g * bn < max_snat LENGTH('l));
     g4 \<leftarrow> SPECc2 ''mul'' (*) 4 g;
     hs \<leftarrow> SPECc2 ''mul'' (*) g4 h;
     bs \<leftarrow> SPECc2 ''mul'' (*) g4 bn;
     RETURN (g,h,hs,bs,bn) }"

definition wscale_config :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> wscale_config_triple \<Rightarrow> wscale_config_triple \<Rightarrow>
    wscale_config_dims \<Rightarrow> (wb_config,ecost) nrest" where
  "wscale_config TY gr revgr tbl dims0 = (case dims0 of (r,L,b,N) \<Rightarrow> doN {
     defs \<leftarrow> wscale_config_params TY L b;
     RETURN (gr,revgr,tbl,(r,L,b,N),defs) })"

sepref_register "wscale_config_params TYPE('l::len2)" "wscale_config TYPE('l::len2)"

sepref_def wscale_config_params_impl is "uncurry (PR_CONST (wscale_config_params TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wscale_cfg_consts TYPE('l)"
  unfolding PR_CONST_def wscale_config_params_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_config_impl is "uncurry3 (PR_CONST (wscale_config TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a
        (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_dims TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wb_config_assn TYPE('l)"
  unfolding PR_CONST_def wscale_config_def by sepref



(* Source: ScaleNative/Scale_Config_Model.thy *)


abbreviation "wscale_cfg_g b \<equiv> (2::nat)^(2*b+4)"
abbreviation "wscale_cfg_p b \<equiv> (2::nat)^(7*b)"

definition wscale_cfg_model where
  "wscale_cfg_model L b = (let g = wscale_cfg_g b; h = bhf L g; bn = bnk L b g (wscale_cfg_p b) in
    (g,h,4*g*h,4*g*bn,bn))"

lemma wscale_cfg_divide_first:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
  shows "0 < L div wscale_cfg_g b"
    "bhf L (wscale_cfg_g b) = 384 * (L div wscale_cfg_g b)"
    "12 * L div wscale_cfg_g b = 12 * (L div wscale_cfg_g b)"
proof -
  let ?g = "wscale_cfg_g b"
  let ?q = "(2::nat)^(8*b - (2*b+4))"
  have g: "0 < ?g" by simp
  have e: "2*b+4 \<le> 8*b" using b by linarith
  have e': "2*b+4 + (8*b - (2*b+4)) = 8*b" using e by simp
  have Lg: "L = ?g * ?q" unfolding power_add[symmetric] e' by (rule L)
  have Q: "L div ?g = ?q" unfolding Lg by simp
  have A: "384*L = (384 * ?q) * ?g" unfolding Lg by (simp only: mult.assoc mult.left_commute mult.commute)
  have B: "12*L = (12 * ?q) * ?g" unfolding Lg by (simp only: mult.assoc mult.left_commute mult.commute)
  have g1: "1 \<le> ?g" using g by simp
  have N: "384*L + ?g - 1 = (384 * ?q) * ?g + (?g - 1)"
    unfolding A by (rule Nat.add_diff_assoc[OF g1, symmetric])
  have r: "?g - 1 < ?g" using g by simp
  have gn: "?g \<noteq> 0" using g by simp
  show "0 < L div ?g" unfolding Q by simp
  show "bhf L ?g = 384 * (L div ?g)" unfolding bhf_def N Q
    by (simp only: div_mult_self3[OF gn] div_less[OF r] add_0_right)
  show "12 * L div ?g = 12 * (L div ?g)" unfolding B Q by simp
qed

lemma wscale_cfg_bnk_exact:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
  shows "bnk L b (wscale_cfg_g b) (wscale_cfg_p b) =
    L div b + 1 + wscale_cfg_p b + 7 * b * (12 * (L div wscale_cfg_g b))"
  by (simp only: bnk_def wscale_cfg_divide_first(3)[OF b L] Suc_eq_plus1)



(* Source: ScaleNative/Scale_Config_Spec.thy *)


definition Kscale_cfg :: "(char list,nat) acost" where
  "Kscale_cfg = cost ''mul'' 1 + (cost ''add'' 1 + (cost ''shl'' 1 + cost ''udiv'' 1))"

lemma Kscale_cfg_parts:
  "cost ''mul'' 1 \<le> Kscale_cfg" "cost ''add'' 1 \<le> Kscale_cfg"
  "cost ''shl'' 1 \<le> Kscale_cfg" "cost ''udiv'' 1 \<le> Kscale_cfg"
  unfolding Kscale_cfg_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_cfg: "wfR2 Kscale_cfg" unfolding Kscale_cfg_def by simp

lemma wscale_cfg_pow_K:
  assumes k: "k < LENGTH('l::len2)" "(2::nat)^k < max_snat LENGTH('l)"
  shows "wpub_pow2 TYPE('l) k \<le> SPECT (emb (\<lambda>x. x = 2^k) (lift_acost (1 *m Kscale_cfg)))"
  unfolding wpub_pow2_def
  apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF k])
  using specc2_K[OF Kscale_cfg_parts(3), of "(<<)" "1::nat" k]
  by (simp only: wpub_shift_one)

lemma wscale_cfg_pow_width:
  assumes "(2::nat)^e < max_snat n"
  shows "e < n"
proof -
  have "(2::nat)^e < 2^(n-1)" using assms unfolding max_snat_def .
  then have "e < n-1" by simp
  then show ?thesis by simp
qed

lemma wscale_config_params_spec:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
    and M: "4 * wscale_cfg_g b * bhf L (wscale_cfg_g b) < max_snat LENGTH('l::len2)"
           "4 * wscale_cfg_g b * bnk L b (wscale_cfg_g b) (wscale_cfg_p b) < max_snat LENGTH('l)"
  shows "wscale_config_params TYPE('l) L b \<le> SPECT
    (emb (\<lambda>x. x = wscale_cfg_model L b) (lift_acost (16 *m Kscale_cfg)))"
proof -
  let ?K = Kscale_cfg
  let ?M = "max_snat LENGTH('l)"
  let ?eg = "2*b+4"
  let ?eb = "7*b"
  let ?g = "wscale_cfg_g b"
  let ?p = "wscale_cfg_p b"
  let ?q = "L div ?g"
  let ?h = "384 * ?q"
  let ?t = "12 * ?q"
  let ?pb = "L div b + 1 + ?p"
  let ?z = "?eb * ?t"
  let ?n = "?pb + ?z"
  note Hg = wscale_cfg_divide_first[OF b L]
  note Nb = wscale_cfg_bnk_exact[OF b L]
  have cap: "4 * ?g * ?h < ?M" "4 * ?g * ?n < ?M"
    by (rule M(1)[unfolded Hg(2)], rule M(2)[unfolded Nb])
  have h: "0 < ?h" using Hg(1) by simp
  have g: "?g \<noteq> 0" "0 < 4 * ?g" by simp_all
  have mult1: "x \<le> x * y" if "0 < y" for x y :: nat
    using mult_le_mono2[OF Suc_leI[OF that], of x] by simp
  have mult2: "x \<le> y * x" if "0 < y" for x y :: nat by (simp only: mult.commute[of y x], rule mult1[OF that])
  have gf: "4 * ?g < ?M" by (rule le_less_trans[OF mult1[OF h] cap(1)])
  have hf: "?h < ?M" by (rule le_less_trans[OF mult2[OF g(2)] cap(1)])
  have nf: "?n < ?M" by (rule le_less_trans[OF mult2[OF g(2)] cap(2)])
  have gF: "?g < ?M" using gf by linarith
  have pF: "?p < ?M" by (rule le_less_trans[OF _ nf]) simp
  have Fg: "?eg < LENGTH('l)" "?g < ?M" by (rule wscale_cfg_pow_width[OF gF], rule gF)
  have Fb: "?eb < LENGTH('l)" "?p < ?M" by (rule wscale_cfg_pow_width[OF pF], rule pF)
  have eg: "?eg < ?M" by (rule less_trans[OF less_exp gF])
  have eb: "?eb < ?M" by (rule less_trans[OF less_exp pF])
  have h384: "384 \<le> ?h" by (rule mult1[OF Hg(1)])
  have G0: "384 < ?M \<and> 2 * b < ?M \<and> 2 * b + 4 < ?M \<and> 7 * b < ?M \<and> b \<noteq> 0"
    using hf h384 eg eb b by (intro conjI; linarith)
  have t_le: "?t \<le> ?h" by (rule mult_le_mono1) simp
  have G1: "?h < ?M \<and> ?t < ?M" using hf t_le by (intro conjI; linarith)
  have low: "L div b + 1 \<le> ?n" "?pb \<le> ?n" "?z \<le> ?n" by simp_all
  have G2: "L div b + 1 < ?M \<and> ?pb < ?M \<and> ?z < ?M \<and> ?n < ?M"
    using le_less_trans[OF low(1) nf] le_less_trans[OF low(2) nf] le_less_trans[OF low(3) nf] nf by blast
  have G3: "4 * ?g < ?M \<and> 4 * ?g * ?h < ?M \<and> 4 * ?g * ?n < ?M" using gf cap by blast
  have E: "(16::nat) = (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))" by simp
  show ?thesis unfolding wscale_config_params_def E
    apply (rule spec_assertK[OF G0])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF wscale_cfg_pow_K[OF Fg]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF wscale_cfg_pow_K[OF Fb]], hypsubst)
    apply (rule spec_assertK[OF g(1)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF G1])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF G2])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(2)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(2)]], hypsubst)
    apply (rule spec_assertK[OF G3])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)+
    apply (rule spec_retK[where n=0])
    unfolding wscale_cfg_model_def Let_def Hg(2) Nb by (rule refl)
qed

lemma wscale_config_spec:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
    and M: "4 * wscale_cfg_g b * bhf L (wscale_cfg_g b) < max_snat LENGTH('l::len2)"
           "4 * wscale_cfg_g b * bnk L b (wscale_cfg_g b) (wscale_cfg_p b) < max_snat LENGTH('l)"
  shows "wscale_config TYPE('l) gr revgr tbl (r,L,b,N) \<le> SPECT
    (emb (\<lambda>x. x = (gr,revgr,tbl,(r,L,b,N),wscale_cfg_model L b)) (lift_acost (16 *m Kscale_cfg)))"
proof -
  have X: "wscale_config TYPE('l) gr revgr tbl (r,L,b,N) \<le> SPECT
    (emb (\<lambda>x. x = (gr,revgr,tbl,(r,L,b,N),wscale_cfg_model L b)) (lift_acost ((16+0) *m Kscale_cfg)))"
    unfolding wscale_config_def prod.case
    by (rule spec_bindK[OF wscale_config_params_spec[OF b L M]], hypsubst, rule spec_retK[where n=0], rule refl)
  show ?thesis by (rule X[unfolded add_0_right])
qed

lemma wscale_config_simr:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
    and M: "4 * wscale_cfg_g b * bhf L (wscale_cfg_g b) < max_snat LENGTH('l::len2)"
           "4 * wscale_cfg_g b * bnk L b (wscale_cfg_g b) (wscale_cfg_p b) < max_snat LENGTH('l)"
  shows "simr (=) Kscale_cfg (step 16 (gr,revgr,tbl,(r,L,b,N),wscale_cfg_model L b))
    (wscale_config TYPE('l) gr revgr tbl (r,L,b,N))"
  unfolding simr_def tick_simps by (rule wscale_config_spec[OF b L M])

lemmas wscale_config_llvm =
  llvm_costed_refinement[OF wscale_config_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_config_simr[unfolded simr_def]]

context band_word_ram
begin

lemma wscale_config_width:
  assumes C: "BC B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "4 * wscale_cfg_g bb * bhf bL (wscale_cfg_g bb) < max_snat LENGTH('l)"
    "4 * wscale_cfg_g bb * bnk bL bb (wscale_cfg_g bb) (wscale_cfg_p bb) < max_snat LENGTH('l)"
proof -
  have d: "2 \<le> (2::nat)" "2 \<le> 4 * N" using npos by simp_all
  interpret Rd: band_ram V ms bL N st to eid cl edges c "2 div 64" 2 "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF d])
  have cb: "Rd.bconst B" using C d unfolding BC_def by blast
  have M: "B < max_snat LENGTH('l)" using shape_cube_fit(1)[OF fit] by linarith
  have H: "Rd.B.hS < max_snat LENGTH('l)" by (rule le_less_trans[OF Rd.bconst_facts(2)[OF cb] M])
  have S: "Rd.B.bS < max_snat LENGTH('l)" using Rd.bconst_facts(10)[OF cb] M by linarith
  show "4 * wscale_cfg_g bb * bhf bL (wscale_cfg_g bb) < max_snat LENGTH('l)"
    "4 * wscale_cfg_g bb * bnk bL bb (wscale_cfg_g bb) (wscale_cfg_p bb) < max_snat LENGTH('l)"
    by (simp only: Rd.band_flat H S)+
qed

lemma wscale_config_of_spec:
  assumes C: "BC B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
    (emb (\<lambda>x. x = wb_config_of) (lift_acost (16 *m Kscale_cfg)))"
proof -
  have b: "0 < bb" unfolding bb[symmetric] by (simp add: band_bits_def)
  have L: "bL = 2^(8*bb)" unfolding bL[symmetric] bb[symmetric] by (rule band_levels_pow)
  show ?thesis unfolding wb_config_of_def wscale_cfg_model_def Let_def
    using wscale_config_spec[OF b L wscale_config_width[OF C fit], unfolded wscale_cfg_model_def Let_def] .
qed

lemma wscale_config_charged:
  assumes C: "BC B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
    (emb (\<lambda>x. x = wb_config_of) (lift_acost (ttime bws_init *m Kscale_cfg)))"
proof -
  have T: "16 \<le> ttime bws_init" unfolding bws_init(2) using npos by linarith
  show ?thesis by (rule spec_moreK[OF wscale_config_of_spec[OF C fit] T])
qed

end

lemmas [mikan_word_checks] =
  wscale_cfg_divide_first wscale_config_llvm
  band_word_ram.wscale_config_width band_word_ram.wscale_config_charged



(* Source: ScaleNative/Scale_Scratch.thy *)
section \<open>Fresh arrays and radix storage for a scale\<close>


type_synonym wscale_scratch = "wrws \<times> (bool list \<times> nat list \<times> nat list option list \<times> int list)"
abbreviation "wscale_scratch_assn TY \<equiv> wrws_assn TY \<times>\<^sub>a (array_assn bool1_assn \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a cpint_assn TY)"

definition wscale_buckets :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list option list, ecost) nrest" where
  "wscale_buckets TY n = wonew TY n"

definition wscale_capacity :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wscale_capacity TY k r = doN {
     p \<leftarrow> wpub_pow2 TY r;
     ASSERT (k * p < max_snat LENGTH('l));
     z \<leftarrow> SPECc2 ''mul'' (*) k p;
     ASSERT (z + 1 < max_snat LENGTH('l));
     SPECc2 ''add'' (+) z 1 }"

definition wscale_alloc :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (wscale_scratch, ecost) nrest" where
  "wscale_alloc TY N k r = doN {
     cap \<leftarrow> wscale_capacity TY k r;
     qm \<leftarrow> wqinit TY cap;
     ua \<leftarrow> mop_array_new bool1_assn False N;
     wa \<leftarrow> mop_array_new bool1_assn False N;
     pa \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     qa \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     bk \<leftarrow> wscale_buckets TY N;
     lab \<leftarrow> wmsetup_labels TY N;
     seen \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     mb \<leftarrow> mop_array_new bool1_assn False N;
     ix \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     mm \<leftarrow> wscale_buckets TY N;
     sq \<leftarrow> wmsetup_labels TY N;
     RETURN ((ua,wa,pa,qa,bk,lab,seen,qm,1),(mb,ix,mm,sq)) }"

sepref_register "wscale_buckets TYPE('l::len2)" "wscale_capacity TYPE('l::len2)"
  "wscale_alloc TYPE('l::len2)"

sepref_def wscale_buckets_impl is "PR_CONST (wscale_buckets TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wscale_buckets_def wonew_def wonb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_capacity_impl is "uncurry (PR_CONST (wscale_capacity TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wscale_capacity_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wscale_alloc_impl is "uncurry2 (PR_CONST (wscale_alloc TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a wscale_scratch_assn TYPE('l)"
  unfolding PR_CONST_def wscale_alloc_def apply (annot_snat_const "TYPE('l)") by sepref

definition Kscale_ws :: "(char list,nat) acost" where
  "Kscale_ws = Kr + ((blk_on + for_it_cost) + (for_exit_cost + (cost'_narray_new 1 +
      (cost ''shl'' 1 + (cost ''mul'' 1 + cost ''add'' 1)))))"

lemma Kscale_ws_parts:
  "Kr \<le> Kscale_ws" "blk_on + for_it_cost \<le> Kscale_ws" "for_exit_cost \<le> Kscale_ws"
  "cost'_narray_new 1 \<le> Kscale_ws" "cost ''shl'' 1 \<le> Kscale_ws"
  "cost ''mul'' 1 \<le> Kscale_ws" "cost ''add'' 1 \<le> Kscale_ws"
  unfolding Kscale_ws_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_ws: "wfR2 Kscale_ws"
  unfolding Kscale_ws_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Kr wfR2_blk_on)

lemma wscale_pow_width:
  "(2::nat)^r < max_snat LENGTH('l::len2) \<Longrightarrow> r < LENGTH('l)"
proof -
  assume "(2::nat)^r < max_snat LENGTH('l)"
  then have "r < LENGTH('l)-1" by (simp add: max_snat_def)
  then show ?thesis by arith
qed

lemma wscale_capacity_spec:
  assumes r: "r < LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and c: "Suc (k * 2^r) < max_snat LENGTH('l)"
  shows "wscale_capacity TYPE('l) k r \<le> SPECT
    (emb (\<lambda>x. x = Suc (k * 2^r)) (lift_acost (3 *m Kscale_ws)))"
proof -
  have P: "wpub_pow2 TYPE('l) r \<le> SPECT (emb (\<lambda>x. x = 2^r) (lift_acost (1 *m Kscale_ws)))"
  proof -
    have F: "r < LENGTH('l) \<and> (1::nat) << r < max_snat LENGTH('l)"
      using r by (simp only: wpub_shift_one)
    have S: "SPECc2 ''shl'' (<<) (1::nat) r \<le> SPECT
        (emb (\<lambda>x. x = 2^r) (lift_acost (1 *m Kscale_ws)))"
      by (rule specc2_K[OF Kscale_ws_parts(5), where f="(<<)" and a="1::nat" and b=r,
        unfolded wpub_shift_one])
    show ?thesis unfolding wpub_pow2_def by (rule spec_assertK[OF F S])
  qed
  have B: "k * 2^r < max_snat LENGTH('l)" using c by simp
  have C: "k * 2^r + 1 < max_snat LENGTH('l)" using c by simp
  have A: "1+(1+1) = (3::nat)" by simp
  have "wscale_capacity TYPE('l) k r \<le> SPECT
    (emb (\<lambda>x. x = Suc (k * 2^r)) (lift_acost ((1+(1+1)) *m Kscale_ws)))"
    unfolding wscale_capacity_def
    apply (rule spec_bindK[OF P], hypsubst)
    apply (rule spec_assertK[OF B])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_ws_parts(6)]], hypsubst)
    apply (rule spec_assertK[OF C])
    using specc2_K[OF Kscale_ws_parts(7), where f="(+)" and a="k * 2^r" and b=1] by simp
  then show ?thesis unfolding A .
qed

abbreviation "wscale_scratch_ready N c x \<equiv> \<exists>qm.
  x = ((replicate N False,replicate N False,replicate N 0,replicate N 0,map Some (replicate N []),
        replicate N 0,replicate N 0,qm,1),
        (replicate N False,replicate N 0,wmarked (replicate N []),replicate N 0)) \<and>
  brel c qm (replicate c [], Tree.Leaf)"

lemma wscale_alloc_spec:
  assumes N: "N < max_snat LENGTH('l::len2)" and r: "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
    and c: "Suc (k * 2^r) < max_snat LENGTH('l)"
  shows "wscale_alloc TYPE('l) N k r \<le> SPECT
    (emb (wscale_scratch_ready N (Suc (k * 2^r))) (lift_acost ((13 * N + k * 2^r + 18) *m Kscale_ws)))"
proof -
  let ?C = "Suc (k * (2::nat)^r)"
  let ?K = Kscale_ws
  let ?a = "N+1"
  let ?b = "2 * N + 2"
  let ?X = "wscale_scratch_ready N ?C"
  have Q: "wqinit TYPE('l) ?C \<le> SPECT
     (emb (\<lambda>x. brel ?C x (replicate ?C [], Tree.Leaf)) (lift_acost ((?C+1) *m ?K)))"
    by (rule spec_weaken[OF wqinit_spec[OF c]
      acost_le_trans_nat[OF init_cost_le costmult_mono_right[OF Kscale_ws_parts(1)]]])
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 N \<le> SPECT
     (emb (\<lambda>x. x = replicate N 0) (lift_acost (?a *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_ws_parts(4)]])
  have B: "mop_array_new bool1_assn False N \<le> SPECT
     (emb (\<lambda>x. x = replicate N False) (lift_acost (?a *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_ws_parts(4)]])
  have S: "wmsetup_labels TYPE('l) N \<le> SPECT
     (emb (\<lambda>x. x = replicate N 0) (lift_acost (?a *m ?K)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kscale_ws_parts(4)]])
  have E: "wscale_buckets TYPE('l) N \<le> SPECT
     (emb (\<lambda>x. x = map Some (replicate N [])) (lift_acost (?b *m ?K)))"
    unfolding wscale_buckets_def by (rule wonew_spec[OF N Kscale_ws_parts(2-4)])
  have T: "wscale_alloc TYPE('l) N k r \<le> SPECT
    (emb ?X (lift_acost ((3+((?C+1)+(?a+(?a+(?a+(?a+(?b+(?a+(?a+(?a+(?a+(?b+(?a+0))))))))))))) *m ?K)))"
    unfolding wscale_alloc_def
    apply (rule spec_bindK[OF wscale_capacity_spec[OF r c]], hypsubst)
    apply (rule spec_bindK[OF Q])
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF S], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF S], hypsubst)
    by (rule spec_retK[where n=0]) simp
  have eq_nat: "3+((Suc x+1)+(?a+(?a+(?a+(?a+(?b+(?a+(?a+(?a+(?a+(?b+(?a+0)))))))))))) =
     13 * N + x + 18" for x :: nat
    unfolding Suc_eq_plus1 by arith
  have eq: "3+((?C+1)+(?a+(?a+(?a+(?a+(?b+(?a+(?a+(?a+(?a+(?b+(?a+0)))))))))))) =
     13 * N + k * 2^r + 18" by (rule eq_nat)
  show ?thesis by (rule T[unfolded eq])
qed



(* Source: ScaleNative/Scale_Workspace.thy *)
section \<open>Allocating a fresh Band workspace for one scale\<close>


text \<open>The graph and tables are passed through unchanged. The caller can keep
  their ownership separately by using the scratch-only allocator, or pass
  the existing configuration linearly when forming the workspace.\<close>

definition wscale_workspace :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wb_config \<Rightarrow> (wb_workspace,ecost) nrest" where
  "wscale_workspace TY k cfg = (case cfg of (gr,revgr,tbl,(r,L,b,N),defs) \<Rightarrow> doN {
     (sh,rt) \<leftarrow> wscale_alloc TY N k r;
     RETURN ((gr,revgr,tbl,(r,L,b,N),defs),sh,rt) })"

sepref_register "wscale_workspace TYPE('l::len2)"

sepref_def wscale_workspace_impl is "uncurry (PR_CONST (wscale_workspace TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wb_config_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_workspace_assn TYPE('l)"
  unfolding PR_CONST_def wscale_workspace_def by sepref

context band_word_ram
begin

lemma wscale_ws_alloc_eq:
  "wscale_workspace TYPE('l::len2) k wb_config_of =
    bindT (wscale_alloc TYPE('l) N k r) (\<lambda>(sh,rt). RETURNT (wb_config_of,sh,rt))"
  unfolding wscale_workspace_def wb_config_of_def Let_def prod.case by (rule refl)

lemma wscale_scratch_rel:
  "wscale_scratch_ready N (Suc RK.K) s \<Longrightarrow> wbws_rel RK.K wb_config_of (tval bws_init) (wb_config_of,s)"
  by (auto simp: wbws_rel_def wsr_def bws_init_val RK.rq_empty_def)

lemma wscale_radix_fit:
  assumes c: "Suc RK.K < max_snat LENGTH('l::len2)"
  shows "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
proof -
  have le: "1 * 2^r \<le> k * (2::nat)^r" by (rule mult_le_mono1) (use k_pos in simp)
  have "(2::nat)^r \<le> RK.K" using le by simp
  also have "\<dots> < max_snat LENGTH('l)" using c by simp
  finally show p: "2^r < max_snat LENGTH('l)" .
  show "r < LENGTH('l)" by (rule wscale_pow_width[OF p])
qed

lemma wscale_alloc_simr:
  assumes F: "N < max_snat LENGTH('l::len2)" "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
    "Suc RK.K < max_snat LENGTH('l)"
  shows "simr (\<lambda>x W. wbws_rel RK.K wb_config_of W (wb_config_of,x))
    (2 *m Kscale_ws) bws_init (wscale_alloc TYPE('l) N k r)"
proof -
  have bound: "x + 18 \<le> (x + 12) * 2" for x :: nat unfolding mult_2_right by arith
  have C: "13 * N + k * 2^r + 18 \<le> ttime bws_init * 2"
    unfolding bws_init(2) by (rule bound)
  show ?thesis unfolding simr_def costmult_assoc
    by (rule spec_moreK[OF spec_postK[OF wscale_alloc_spec[OF F] wscale_scratch_rel] C])
qed

lemma wscale_workspace_simr:
  assumes F: "N < max_snat LENGTH('l::len2)" "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
     "Suc RK.K < max_snat LENGTH('l)"
  shows "simr (\<lambda>x W. wbws_rel RK.K wb_config_of W x)
    (2 *m Kscale_ws) bws_init (wscale_workspace TYPE('l) k wb_config_of)"
proof -
  let ?K = "2 *m Kscale_ws"
  let ?P = "\<lambda>x. wbws_rel RK.K wb_config_of (tval bws_init) x"
  note A = wscale_alloc_simr[OF F, unfolded simr_def]
  have X: "wscale_workspace TYPE('l) k wb_config_of \<le> SPECT
    (emb ?P (lift_acost ((ttime bws_init+0) *m ?K)))"
    unfolding wscale_ws_alloc_eq
    apply (rule spec_bindK[OF A])
    subgoal for x by (cases x) (simp only: prod.case, rule spec_retK[where n=0], assumption)
    done
  show ?thesis unfolding simr_def by (rule X[unfolded add_0_right])
qed

lemmas wscale_alloc_llvm = llvm_costed_refinement[
  OF wscale_alloc_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_alloc_simr[unfolded simr_def]]
lemmas wscale_workspace_llvm = llvm_costed_refinement[
  OF wscale_workspace_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_workspace_simr[unfolded simr_def]]

lemma wscale_workspace_simr_fit:
  assumes n: "N < max_snat LENGTH('l::len2)" and c: "Suc RK.K < max_snat LENGTH('l)"
  shows "simr (\<lambda>x W. wbws_rel RK.K wb_config_of W x)
    (2 *m Kscale_ws) bws_init (wscale_workspace TYPE('l) k wb_config_of)"
  by (rule wscale_workspace_simr[OF n wscale_radix_fit[OF c] c])

lemmas wscale_workspace_llvm_fit = llvm_costed_refinement[
  OF wscale_workspace_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_workspace_simr_fit[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  wfR2_Kscale_ws band_word_ram.wscale_alloc_llvm
  band_word_ram.wscale_workspace_llvm band_word_ram.wscale_workspace_simr
  band_word_ram.wscale_workspace_llvm_fit



(* Source: ScaleNative/Scale_Band_Call.thy *)
section \<open>One counted scale calls the recursive LLVM Band program\<close>


definition wscale_vertices :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wscale_vertices TY n = nmap TY (snat_assn' TY) 0 n RETURNT"

text \<open>The recursive implementation does not read the termination fuel.
  It reads the vertex array, its length, the increment, and the owned
  workspace. The vertex array is released when the recursion returns it.\<close>

definition wscale_band :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wb_config \<Rightarrow> (wb_exec_out,ecost) nrest" where
  "wscale_band TY k cfg = (case cfg of (gr,revgr,tbl,(r,L,b,N),defs) \<Rightarrow> doN {
     W \<leftarrow> wscale_workspace TY k (gr,revgr,tbl,(r,L,b,N),defs);
     ASSERT (4 < max_snat LENGTH('l) \<and> 4 * N < max_snat LENGTH('l));
     inc \<leftarrow> SPECc2 ''mul'' (*) 4 N;
     vs \<leftarrow> wscale_vertices TY N;
     (vs',ok,ls,W') \<leftarrow> wb_band TY (vs,N,inc,W);
     mop_free vs';
     RETURN (ok,ls,W') })"

sepref_register "wscale_vertices TYPE('l::len2)" "wscale_band TYPE('l::len2)" "wb_band TYPE('l::len2)"

sepref_def wscale_vertices_impl is "PR_CONST (wscale_vertices TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mnat_assn TYPE('l)"
  unfolding PR_CONST_def wscale_vertices_def nmap_def wfor_def nres_bind_left_identity
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_band_impl is "uncurry (PR_CONST (wscale_band TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wb_config_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_exec_out_assn TYPE('l)"
  supply wb_band_refine[sepref_fr_rules]
  unfolding PR_CONST_def wscale_band_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kscale_vert :: "(char list,nat) acost" where
  "Kscale_vert = (mop_array_upd_cost + for_it_cost) + (cost'_narray_new 1 + for_exit_cost)"

lemma wfR2_Kscale_vert: "wfR2 Kscale_vert"
  unfolding Kscale_vert_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_vertices_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
  shows "wscale_vertices TYPE('l) n \<le> SPECT (emb (\<lambda>x. x = [0..<n])
    (lift_acost ((n+1) *m (2 *m Kscale_vert))))"
proof -
  let ?K = Kscale_vert
  let ?Z = "0 :: (char list,nat) acost"
  let ?I = "[0..<n]"
  have Br: "mop_array_upd_cost + for_it_cost \<le> ?K"
    unfolding Kscale_vert_def by (rule acost_le_add_right_trans[OF acost_le_refl])
  have Al: "cost'_narray_new 1 + for_exit_cost \<le> ?K"
    unfolding Kscale_vert_def by (rule acost_le_add_left)
  have split: "(n+1) *m (cost'_narray_new 1 + for_exit_cost) =
      (n+1) *m cost'_narray_new 1 + (n+1) *m for_exit_cost"
    by (rule costmult_add_distrib)
  have X: "cost'_narray_new n + for_exit_cost \<le> (n+1) *m (cost'_narray_new 1 + for_exit_cost)"
    unfolding split
    by (rule acost_add_mono_nat[OF narray_new_K[OF acost_le_refl] acost_le_scale]) simp
  have Y: "cost'_narray_new n + for_exit_cost \<le> (n+1) *m ?K"
    by (rule acost_le_trans_nat[OF X costmult_mono_right[OF Al]])
  have G: "RETURNT i \<le> SPECT (emb (\<lambda>y. y = id (?I ! i)) (lift_acost ?Z))" if "i<n" for i
  proof -
    have R: "RETURNT i \<le> SPECT (emb (\<lambda>y. y = i) (lift_acost (0 *m ?K)))"
      by (rule spec_retK) (rule refl)
    show ?thesis using R that by simp
  qed
  have M: "sim ?K (tmap 1 id ?I) (wscale_vertices TYPE('l) n)"
    unfolding wscale_vertices_def
  proof (rule tmap_sim[where B="?Z"])
    show "n = length ?I" by simp
    show "n < max_snat LENGTH('l)" by (rule n)
    show "RETURNT i \<le> SPECT (emb (\<lambda>y. y = id (?I ! i)) (lift_acost ?Z))" if "i<n" for i
      by (rule G[OF that])
    show "wfR2 ?Z" by simp
    show "?Z + mop_array_upd_cost + for_it_cost \<le> 1 *m ?K" using Br by simp
    show "cost'_narray_new n + for_exit_cost \<le> (n+1) *m ?K" by (rule Y)
  qed
  have V: "wscale_vertices TYPE('l) n \<le> SPECT (emb (\<lambda>x. x = [0..<n])
    (lift_acost ((2 * n+1) *m ?K)))"
    using M unfolding sim_def by (simp add: tmap_eq mult_2)
  have A: "2 * n+1 \<le> (n+1) * 2" by (simp add: mult_2_right mult_2)
  show ?thesis unfolding costmult_assoc by (rule spec_moreK[OF V A])
qed

definition Kscale_band :: "(char list,nat) acost" where
  "Kscale_band = (2 *m Kscale_ws) + (Kbband + ((2 *m Kscale_vert) + cost ''mul'' 1))"

lemma Kscale_band_parts:
  "2 *m Kscale_ws \<le> Kscale_band" "Kbband \<le> Kscale_band"
  "2 *m Kscale_vert \<le> Kscale_band" "cost ''mul'' 1 \<le> Kscale_band"
  unfolding Kscale_band_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_band: "wfR2 Kscale_band"
  unfolding Kscale_band_def by (simp add: wfR2_Kscale_ws wfR2_Kbband wfR2_Kscale_vert wfR2_costmult)

lemma wb_exec_rel_view:
  assumes W: "wb_exec_rel K cfg (ok,ls,out) p"
  shows "mround_result (ok,ls) = fst p" "fst out = cfg"
    "ok \<Longrightarrow> wbws_rel K cfg (snd p) out"
proof -
  obtain result ws where p: "p = (result,ws)" by (cases p) auto
  have R: "mround_result (ok,ls) = result"
    "if ok then wbws_rel K cfg ws out else wbws_fail cfg out"
    using W by (simp_all add: p wb_exec_rel_def)
  show "mround_result (ok,ls) = fst p" using R(1) by (simp add: p)
  have F: "wbws_fail cfg out" using R(2) by (cases ok) (auto intro: wbws_rel_fail)
  show "fst out = cfg" using F by (simp add: wbws_fail_def)
  show "ok \<Longrightarrow> wbws_rel K cfg (snd p) out" using R(2) by (simp add: p)
qed

context band_word_ram
begin

abbreviation "rband_initial \<equiv> rband (Suc (vo + 4 * N)) [0..<N] (4 * N) (tval bws_init)"

lemma bscale_initial_eq:
  "tval bscale = tval rband_initial"
  "ttime bscale = ttime bws_init + (1 + (1 + ((N+1) + ttime rband_initial)))"
  unfolding bscale_def by (simp_all only: tick_simps)

lemma wb_band_initial_simr:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
    and initial: "wbws_rel RK.K wb_config_of (tval bws_init) x"
  shows "simr (wb_band_rel RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have vv: "volume = vo" unfolding ms by (rule vo)
  have M0: "bm B (tval bws_init)" unfolding bws_init_val bm_def by (simp add: R0.wmag_def rq_empty_mag)
  have E0: "bep (tval bws_init) = 1" by (simp add: bws_init_val)
  have tx: "ttime bscale = (13 * N + k * 2^r + 12) + (N + 3) + ttime rband_initial"
    unfolding bscale_def tick_simps using bws_init(2) by (simp del: rband.simps)
  have T0: "tok B (tval bws_init) (ttime rband_initial)"
    using T tx E0 by simp
  have C: "set [0..<N] \<subseteq> V" by (simp only: sv subset_refl)
  have I: "call_inv edges c (set [0..<N]) (4*N)" unfolding sv by (rule inv)
  have F: "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (vo + 4 * N)"
    unfolding sv using fuel unfolding vv .
  have H: "simr (wb_band_rel RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],length [0..<N],4 * N,x))"
    by (rule wb_band_simr[OF SQ B W tab mass_len so C inc I F bws_init(1) M0 T0 initial])
  show ?thesis using H by simp
qed

lemma wscale_BC_capacity:
  "BC B \<Longrightarrow> 4 * N \<le> B \<and> Suc RK.K \<le> B"
proof -
  assume C: "BC B"
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  have d: "2 \<le> 4 * N" using npos by simp
  have bc: "R0.bconst B"
    using C unfolding BC_def by (blast intro: d le_refl)
  have "Suc RK.K \<le> B" using bc unfolding R0.bconst_def by simp
  then show ?thesis using C by (simp add: BC_def)
qed

lemma wscale_band_eq:
  "wscale_band TYPE('l::len2) k wb_config_of = doN {
     W \<leftarrow> wscale_workspace TYPE('l) k wb_config_of;
     ASSERT (4 < max_snat LENGTH('l) \<and> 4 * N < max_snat LENGTH('l));
     inc \<leftarrow> SPECc2 ''mul'' (*) 4 N;
     vs \<leftarrow> wscale_vertices TYPE('l) N;
     (vs',ok,ls,W') \<leftarrow> wb_band TYPE('l) (vs,N,inc,W);
     mop_free vs';
     RETURN (ok,ls,W') }"
  unfolding wscale_band_def wb_config_of_def Let_def prod.case by (rule refl)

lemma wscale_band_simr:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wb_exec_rel RK.K wb_config_of) Kscale_band bscale (wscale_band TYPE('l) k wb_config_of)"
proof -
  let ?K = Kscale_band and ?M = "max_snat LENGTH('l)" and ?P = "wb_exec_rel RK.K wb_config_of"
  have b: "B < ?M" using fit_B[OF W] by linarith
  have D: "4 * N \<le> B" "Suc RK.K \<le> B" using wscale_BC_capacity[OF B] by blast+
  have F: "4 * N < ?M" "Suc RK.K < ?M" using le_less_trans[OF D(1) b] le_less_trans[OF D(2) b] by simp_all
  have nB: "N \<le> 4 * N" by simp
  have N: "N < ?M" by (rule le_less_trans[OF nB F(1)])
  have four: "4 \<le> 4 * N" using npos by simp
  have q: "4 < ?M \<and> 4 * N < ?M" by (rule conjI[OF le_less_trans[OF four F(1)] F(1)])
  have r: "2^r < ?M" by (rule wscale_radix_fit(2)[OF F(2)])
  note A = simr_mono[OF wscale_workspace_simr_fit[OF N F(2)] Kscale_band_parts(1), unfolded simr_def]
  have V: "wscale_vertices TYPE('l) N \<le> SPECT (emb (\<lambda>x. x = [0..<N])
      (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF wscale_vertices_spec[OF N] costmult_mono_right[OF Kscale_band_parts(3)]])
  have E: "wb_band TYPE('l) ([0..<N],N,4 * N,x) \<le>
      SPECT (emb (\<lambda>z. wb_band_rel RK.K wb_config_of [0..<N] z (tval rband_initial))
       (lift_acost (ttime rband_initial *m ?K)))"
    if "wbws_rel RK.K wb_config_of (tval bws_init) x" for x
  proof -
    have E: "simr (wb_band_rel RK.K wb_config_of [0..<N]) Kbband rband_initial
        (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
      by (rule wb_band_initial_simr[OF SQ B W r T tab mass_len that])
    show ?thesis by (rule simr_mono[OF E Kscale_band_parts(2), unfolded simr_def])
  qed
  have finish: "(case z of (vs',ok,ls,W') \<Rightarrow> doN { mop_free vs'; RETURN (ok,ls,W') })
      \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial)) (lift_acost (0 *m ?K)))"
    if z: "wb_band_rel RK.K wb_config_of [0..<N] z (tval rband_initial)" for z
  proof -
    obtain vs ok ls ws where Z: "z = (vs,ok,ls,ws)" by (cases z rule: prod_cases4)
    have R: "?P (ok,ls,ws) (tval rband_initial)" using z unfolding Z by (simp add: wb_band_rel_def)
    show ?thesis unfolding Z prod.case mop_free_def nres_bind_left_identity
      by (rule spec_retK, rule R)
  qed
  have X: "wscale_band TYPE('l) k wb_config_of \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial))
      (lift_acost ((ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0)))) *m ?K)))"
    unfolding wscale_band_eq
    apply (rule spec_bindK[OF A])
    apply (rule spec_assertK[OF q])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_band_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF V], hypsubst)
    apply (rule spec_bindK[OF E], assumption)
    by (erule finish)
  have cost: "ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0))) \<le> ttime bscale"
    unfolding bscale_initial_eq(2) by simp
  show ?thesis unfolding simr_def bscale_initial_eq(1) by (rule spec_moreK[OF X cost])
qed

lemmas wscale_band_llvm =
  llvm_costed_refinement[OF wscale_band_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_simr[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  wfR2_Kscale_band
  wb_exec_rel_view band_word_ram.wb_band_initial_simr
  band_word_ram.wscale_band_simr band_word_ram.wscale_band_llvm



(* Source: ScaleNative/Scale_Band_Bounds.thy *)
section \<open>Bounds for an accepted scaling round\<close>



context band_scaling_ram
begin

lemma wscale_round_band_word:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
  shows "band_word_ram N st to eid ef et r k kw lt c (costs c) ms vo bL bb btab Tm"
  by (rule word_at) (use ok checked_costs in blast)

lemma wscale_round_capped_mag:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs (Sb.capped j q))"
  shows "mag (costs (Sb.capped j q)) \<le> 4 * N + 4"
proof -
  let ?C = "costs (Sb.capped j q)"
  have lo: "-2 \<le> z" if "z \<in> set ?C" for z using ok that by (simp add: list_all_iff)
  have hi: "z \<le> 4 * int N + 4" if "z \<in> set ?C" for z
    using that by (auto simp: costs_def Sb.capped_def)
  show ?thesis unfolding mag_list_le[of "?C"]
  proof
    fix z assume z: "z \<in> set ?C"
    show "mag z \<le> 4 * N + 4" using z lo hi by fastforce
  qed
qed

text \<open>These are the three hypotheses consumed by the recursive word
  implementation. They are the estimates used by \<open>band_call_mag\<close>,
  exposed before the magnitude theorem forgets them.\<close>

lemma wscale_round_band_bounds:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
  shows "band_word_ram.BC N to r k kw (costs c) bL bb Tm B"
    "band_word_ram.SHw r k \<le> 1270 * Suc (floor_sqrt bandL)"
    "16 * ttime (band_call (costs c)) + mag (costs c) + 5 * N + 5 \<le> B"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF ok])
  have SQ: "Bw.SHw \<le> 1270 * Suc (floor_sqrt bandL)" by (rule Bw.SHw_bound[OF rk kwL])
  have C: "Bw.BC B" unfolding Bw.BC_def
  proof (intro conjI allI impI)
    show "4 * N \<le> B" using B(1) unfolding Bc_def by linarith
    have tt: "length (to True) \<le> B" "length (to False) \<le> B"
      using B(1) unfolding Bc_def by linarith+
    show "length (to out) \<le> B" for out using tt by (cases out) simp_all
    show "band_ram.bconst bL N to (costs c) (d div 64) d bb r k kw Tm B"
      if "2 \<le> d" "d \<le> 4 * N" for d
      by (rule bconst_at[OF Bw.ram_at[OF that] that(2) mc B(1)])
  qed
  have r1: "real (ttime Bw.bscale) \<le> 2740 * bill + real (13 * N + 8 * 2^kw + 14)"
    by (rule Bw.band_scale_ram_sqrt(2)[OF rk kwL])
  have r2: "2740 * bill \<le> 2740 * real (3 * 2^25 * volume * bandL^2)"
    using bill_le by (simp del: of_nat_sum)
  have "real (ttime Bw.bscale) \<le> real (Ab + (13 * N + 8 * 2^kw + 14))"
    using r1 r2 unfolding Ab_def by (simp only: of_nat_add of_nat_mult)
  then have tx: "ttime Bw.bscale \<le> Ab + (13 * N + 8 * 2^kw + 14)"
    by (simp only: of_nat_le_iff)
  have T1: "16 * ttime Bw.bscale \<le> 16 * (Ab + (13 * N + 8 * 2^kw + 14))"
    by (rule mult_le_mono2[OF tx])
  have T2: "16 * (Ab + (13 * N + 8 * 2^kw + 14)) + mag (costs c) + 5 * N + 5 \<le> B"
    using mc B(2) unfolding Tb_def by linarith
  show "band_word_ram.BC N to r k kw (costs c) bL bb Tm B" by (rule C)
  show "band_word_ram.SHw r k \<le> 1270 * Suc (floor_sqrt bandL)" by (rule SQ)
  show "16 * ttime (band_call (costs c)) + mag (costs c) + 5 * N + 5 \<le> B"
    unfolding band_call_def using T1 T2 by linarith
qed

lemma wscale_round_band_result:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4" and B: "Bc \<le> B" "Tb \<le> B"
    and y: "fst (tval (band_call (costs c))) = Return ys"
  shows "length ys = N" "mag ys \<le> 2 * N"
  using band_call_mag(2)[OF _ mc B y] ok unfolding checked_costs by blast+

end

lemmas [mikan_word_checks] =
  band_scaling_ram.wscale_round_band_word
  band_scaling_ram.wscale_round_capped_mag band_scaling_ram.wscale_round_band_bounds
  band_scaling_ram.wscale_round_band_result



(* Source: ScaleNative/Scale_Band_Round.thy *)
section \<open>Constructing and executing the Band workspace for one scaling round\<close>



definition wscale_band_round :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wmp_csr \<Rightarrow>
    wscale_config_triple \<Rightarrow> wscale_config_triple \<Rightarrow> wscale_config_dims \<Rightarrow> (wb_exec_out,ecost) nrest" where
  "wscale_band_round TY k gr revgr tbl dims0 = doN {
     cfg \<leftarrow> wscale_config TY gr revgr tbl dims0;
     wscale_band TY k cfg }"

sepref_register "wscale_band_round TYPE('l::len2)"

sepref_def wscale_band_round_impl is "uncurry4 (PR_CONST (wscale_band_round TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wmp_csr_assn TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a
      (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_dims TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wb_exec_out_assn TYPE('l)"
  unfolding PR_CONST_def wscale_band_round_def by sepref

definition Kscale_band_round :: "(char list,nat) acost" where
  "Kscale_band_round = Kscale_cfg + Kscale_band"

lemma wfR2_Kscale_band_round: "wfR2 Kscale_band_round"
  unfolding Kscale_band_round_def by (simp add: wfR2_Kscale_cfg wfR2_Kscale_band)

context band_word_ram
begin

lemma wscale_band_round_simr:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wb_exec_rel RK.K wb_config_of) Kscale_band_round bscale
    (wscale_band_round TYPE('l) k (st True,to True,eid True,cst)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  have cost: "ttime bws_init \<le> ttime bscale" unfolding bscale_initial_eq(2) by simp
  have CFG: "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
      (emb (\<lambda>x. x = wb_config_of) (lift_acost (ttime bscale *m Kscale_cfg)))"
    by (rule spec_moreK[OF wscale_config_charged[OF B W] cost])
  note EX = wscale_band_simr[OF SQ B W T tab mass_len, unfolded simr_def]
  show ?thesis unfolding simr_def wscale_band_round_def Kscale_band_round_def costmult_add_distrib
    by (rule spec_bind[OF CFG], hypsubst, rule EX)
qed

lemmas wscale_band_round_llvm =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_round_simr[unfolded simr_def]]

end

context band_scaling_ram
begin

lemma wscale_round_accepted_simr:
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  defines "cfg \<equiv> ((st True,to True,eid True,costs c),(st False,to False,eid False),
      (lt,ms,btab),(r,bL,bb,N),wscale_cfg_model bL bb)"
  shows "simr (wb_exec_rel RK.K cfg) Kscale_band_round (band_call (costs c))
    (wscale_band_round TYPE('l) k (st True,to True,eid True,costs c)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF ok])
  note C = wscale_round_band_bounds[OF ok mc B]
  have E: "band_call (costs c) = Bw.bscale" unfolding band_call_def by (rule refl)
  have cfg': "cfg = Bw.wb_config_of"
    unfolding cfg_def Bw.wb_config_of_def wscale_cfg_model_def Let_def by (rule refl)
  show ?thesis unfolding E cfg'
    by (rule Bw.wscale_band_round_simr[OF C(2,1) W C(3)[unfolded E] tab mass_len])
qed

lemmas wscale_round_accepted_llvm =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_round_accepted_simr[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  wfR2_Kscale_band_round band_word_ram.wscale_band_round_llvm
  band_scaling_ram.wscale_round_accepted_llvm



(* Source: ScaleNative/Scale_Release_Machine.thy *)
section \<open>Reclaiming scratch storage between scaling rounds\<close>


definition wscale_clear_at :: "('a \<Rightarrow> (unit,ecost) nrest) \<Rightarrow> nat \<Rightarrow> 'a option list
    \<Rightarrow> ('a option list,ecost) nrest" where
  "wscale_clear_at dropf i arr = doN {
     (x,arr) \<leftarrow> mop_oarray_extract arr i;
     dropf x;
     RETURN arr }"

definition wscale_clear :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> (unit,ecost) nrest) \<Rightarrow> nat
    \<Rightarrow> 'a option list \<Rightarrow> (unit,ecost) nrest" where
  "wscale_clear TY dropf n arr = doN {
     arr \<leftarrow> wfor TY 0 n (wscale_clear_at dropf) arr;
     mop_oarray_free arr }"

definition wscale_clear_vs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (unit,ecost) nrest" where
  "wscale_clear_vs TY n arr = wscale_clear TY vforget n arr"

definition wscale_clear_pairs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list option list
    \<Rightarrow> (unit,ecost) nrest" where
  "wscale_clear_pairs TY n arr = wscale_clear TY wforget n arr"

definition wscale_release :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wb_workspace \<Rightarrow> (wb_config,ecost) nrest" where
  "wscale_release TY k W = (case W of
    ((gr,revgr,tbl,(r,L,b,N),defs),(ua,wa,pa,qa,bk,lab,seen,(qb,hk,hv,hn),epoch),(mb,ix,mm,sq)) \<Rightarrow> doN {
     cap \<leftarrow> wscale_capacity TY k r;
     wscale_clear_vs TY N bk;
     wscale_clear_vs TY N mm;
     wscale_clear_pairs TY cap qb;
     mop_free ua; mop_free wa; mop_free pa; mop_free qa;
     mop_free lab; mop_free seen; mop_free hk; mop_free hv;
     mop_free mb; mop_free ix; mop_free sq;
     RETURN (gr,revgr,tbl,(r,L,b,N),defs) })"

sepref_register "wscale_clear_vs TYPE('l::len2)" "wscale_clear_pairs TYPE('l::len2)" "wscale_release TYPE('l::len2)"

sepref_def wscale_clear_vs_impl is "uncurry (PR_CONST (wscale_clear_vs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wscale_clear_vs_def wscale_clear_def wscale_clear_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_clear_pairs_impl is "uncurry (PR_CONST (wscale_clear_pairs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (bkt_assn TYPE('l)))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wscale_clear_pairs_def wscale_clear_def wscale_clear_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_release_impl is "uncurry (PR_CONST (wscale_release TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wb_workspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_config_assn TYPE('l)"
  unfolding PR_CONST_def wscale_release_def by sepref_solver



(* Source: ScaleNative/Scale_Round_Tail_Machine.thy *)
section \<open>The successful-price or negative-cycle continuation of a scaling round\<close>


type_synonym wscale_tail_out =
  "bool \<times> wscale_config_triple \<times> wscale_config_triple \<times> wscale_config_triple \<times> int list"

abbreviation "wscale_tail_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a wscale_cfg_triple TY
  \<times>\<^sub>a wscale_cfg_triple TY \<times>\<^sub>a wscale_cfg_triple TY \<times>\<^sub>a mlab_assn TY"

definition wscale_round_tail :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> wb_exec_out
      \<Rightarrow> (wscale_tail_out,ecost) nrest" where
  "wscale_round_tail TY k N q x = (case x of (ok,ys,ws) \<Rightarrow> doN {
    ((s',t',e',cs'),bw',tbl',dims,cnst) \<leftarrow> wscale_release TY k ws;
    mop_free cs';
    q' \<leftarrow> MIf ok (wscale_price TY N ys q) (RETURN q);
    mop_free ys;
    RETURN (ok,(s',t',e'),bw',tbl',q') })"

sepref_register "wscale_round_tail TYPE('l::len2)"

sepref_def wscale_round_tail_impl is "uncurry3 (PR_CONST (wscale_round_tail TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d
    *\<^sub>a (wb_exec_out_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wscale_tail_out_assn TYPE('l)"
  unfolding PR_CONST_def wscale_round_tail_def by sepref_solver



(* Source: ScaleNative/Scale_Round_Machine.thy *)


type_synonym wscale_round_sources = "int list \<times> nat list \<times> nat list"
type_synonym wscale_round_data =
  "wscale_config_triple \<times> wscale_config_triple \<times> wscale_config_triple \<times> int list"
type_synonym wscale_round_state = "nat \<times> bool \<times> wscale_round_data"
type_synonym wscale_round_fixed = "int \<times> int \<times> nat \<times> nat \<times> wscale_config_dims"

abbreviation "wscale_round_sources_assn l \<equiv> mlab_assn l \<times>\<^sub>a mnat_assn l \<times>\<^sub>a mnat_assn l"
abbreviation "wscale_round_data_assn l \<equiv> wscale_cfg_triple l \<times>\<^sub>a wscale_cfg_triple l
   \<times>\<^sub>a wscale_cfg_triple l \<times>\<^sub>a mlab_assn l"
abbreviation "wscale_round_state_assn l \<equiv> snat_assn' l \<times>\<^sub>a bool1_assn \<times>\<^sub>a wscale_round_data_assn l"
abbreviation "wscale_round_fixed_assn l \<equiv> sint_assn' l \<times>\<^sub>a sint_assn' l
   \<times>\<^sub>a snat_assn' l \<times>\<^sub>a snat_assn' l \<times>\<^sub>a wscale_cfg_dims l"

text \<open>A kept composite input must remain borrowed componentwise when
  the round already owns each array through its state or input.\<close>

definition wscale_round_prepare_flat ::
  "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> (nat \<times> bool \<times> int list,ecost) nrest" where
  "wscale_round_prepare_flat TY wl ef et q p m = wscale_round_prepare TY (wl,ef,et,q) p m"

definition wscale_round_prepare_flat_impl where
  "wscale_round_prepare_flat_impl wl ef et q p m = wscale_round_prepare_impl (wl,ef,et,q) p m"

lemmas [llvm_inline] = wscale_round_prepare_flat_impl_def

sepref_register "wscale_round_prepare_flat TYPE('l::len2)"

lemma wscale_round_prepare_flat_refine[sepref_fr_rules]:
  "(uncurry5 wscale_round_prepare_flat_impl,
    uncurry5 (PR_CONST (wscale_round_prepare_flat TYPE('l::len2))))
    \<in> (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
       *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
       *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l)"
  apply (rule hfrefI)
  unfolding to_hnr_prod_fst_snd keep_drop_sels hf_pres_fst PR_CONST_def
    wscale_round_prepare_flat_def wscale_round_prepare_flat_impl_def uncurry_def
  subgoal for c a
    using wscale_round_prepare_impl.refine[to_hnr, where
      a="(fst (fst (fst (fst (fst a)))), snd (fst (fst (fst (fst a)))), snd (fst (fst (fst a))), snd (fst (fst a)))"
      and ai="(fst (fst (fst (fst (fst c)))), snd (fst (fst (fst (fst c)))), snd (fst (fst (fst c))), snd (fst (fst c)))"
      and ba="snd (fst a)" and bia="snd (fst c)" and b="snd a" and bi="snd c"]
    unfolding APP_def PR_CONST_def to_hnr_prod_def hn_ctxt_def prod_assn_def
    by (simp only: case_prod_beta fst_conv snd_conv sep_conj_assoc)
  done

definition wscale_round_machine ::
  "'l::len2 itself \<Rightarrow> wscale_round_fixed \<Rightarrow> wscale_round_sources \<Rightarrow> wscale_round_state
    \<Rightarrow> (wscale_round_state,ecost) nrest" where
  "wscale_round_machine TY fixed input state = (case fixed of (a,cap,m,k,(r,L,b,N)) \<Rightarrow>
     case input of (wl,ef,et) \<Rightarrow> case state of (j,active,(s,t,e),bw,tbl,q) \<Rightarrow> doN {
       (j',valid,cs) \<leftarrow> wscale_round_prepare TY (wl,ef,et,q) (a,j,cap) m;
       MIf valid (doN {
          out \<leftarrow> wscale_band_round TY k (s,t,e,cs) bw tbl (r,L,b,N);
          (ok,fw',bw',tbl',q') \<leftarrow> wscale_round_tail TY k N q out;
          RETURN (j',ok,fw',bw',tbl',q') })
         (doN { mop_free cs; RETURN (j',False,(s,t,e),bw,tbl,q) }) })"

sepref_register "wscale_round_machine TYPE('l::len2)"

sepref_def wscale_round_machine_impl is "uncurry2 (PR_CONST (wscale_round_machine TYPE('l::len2)))"
  :: "(wscale_round_fixed_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_round_sources_assn TYPE('l))\<^sup>k
     *\<^sub>a (wscale_round_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wscale_round_state_assn TYPE('l)"
  unfolding PR_CONST_def wscale_round_machine_def wscale_round_prepare_flat_def[symmetric]
  by sepref_solver

lemmas [mikan_word_checks] =
  wscale_round_prepare_flat_refine wscale_round_machine_impl.refine



(* Source: ScaleNative/Scale_Run_Machine.thy *)


definition wscale_run ::
  "'l::len2 itself \<Rightarrow> wscale_round_fixed \<Rightarrow> wscale_round_sources
    \<Rightarrow> wscale_round_state \<Rightarrow> (wscale_round_state,ecost) nrest" where
  "wscale_run TY fixed input = monadic_WHILEIT (\<lambda>_. True)
    (\<lambda>(j,b,d). doN {
       nz \<leftarrow> SPECc2 ''icmp_slt'' (<) (0::nat) j;
       SPECc2 ''and'' (\<and>) nz b })
    (wscale_round_machine TY fixed input)"

sepref_register "wscale_run TYPE('l::len2)"

sepref_def wscale_run_impl is "uncurry2 (PR_CONST (wscale_run TYPE('l::len2)))"
  :: "(wscale_round_fixed_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_round_sources_assn TYPE('l))\<^sup>k
     *\<^sub>a (wscale_round_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wscale_round_state_assn TYPE('l)"
  unfolding PR_CONST_def wscale_run_def
  apply (annot_snat_const "TYPE('l)")
  by sepref



(* Source: ScaleNative/Scale_Zero_Check.thy *)


definition scale_floor :: "nat \<Rightarrow> int" where
  "scale_floor sh = (if sh=0 then -2 else if sh=1 then -1 else 0)"

text \<open>Checking the lowest admissible integer avoids multiplying an
  input weight by a potentially large power of two.\<close>

lemma scale_floor_exact: "scale_floor sh \<le> x \<longleftrightarrow> 0 \<le> (2::int)^sh * x + 2"
proof (cases "sh=0")
  case True
  then show ?thesis by (simp add: scale_floor_def; linarith)
next
  case False
  note ne = False
  show ?thesis
  proof (cases "sh=1")
    case True
    then show ?thesis using ne unfolding scale_floor_def by (simp; linarith)
  next
    case False
    have sh: "2 \<le> sh" using ne False by presburger
    have P: "(2::int)^2 \<le> 2^sh" by (rule power_increasing[OF sh]) simp
    have A: "scale_floor sh = 0" unfolding scale_floor_def using ne False by simp
    show ?thesis unfolding A
    proof
      assume "0 \<le> x"
      then show "0 \<le> (2::int)^sh * x + 2"
        by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
    next
      assume R: "0 \<le> (2::int)^sh * x + 2"
      show "0 \<le> x"
      proof (rule ccontr)
        assume "\<not> 0 \<le> x"
        then have "x \<le> -1" by simp
        then have "(2::int)^sh * x \<le> 2^sh * (-1)" by (rule mult_left_mono) simp
        then show False using P R by (simp; linarith)
      qed
    qed
  qed
qed

definition wscale_floor :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wscale_floor TY sh = doN {
    ASSERT ((-2::int) \<in> sints LENGTH('l));
    z \<leftarrow> SPECc2 ''icmp_eq'' (=) sh 0;
    MIf z (RETURN (-2::int)) (doN {
      u \<leftarrow> SPECc2 ''icmp_eq'' (=) sh 1;
      MIf u (RETURN (-1::int)) (RETURN (0::int)) }) }"

definition wscale_is_zero ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (bool,ecost) nrest" where
  "wscale_is_zero TY sh m raw = doN {
     lo \<leftarrow> wscale_floor TY sh; wscale_ge TY m raw lo }"

sepref_register "wscale_floor TYPE('l::len2)" "wscale_is_zero TYPE('l::len2)"

sepref_def wscale_floor_impl is "PR_CONST (wscale_floor TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wscale_floor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wscale_is_zero_impl is "uncurry2 (PR_CONST (wscale_is_zero TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wscale_is_zero_def
  by sepref

definition Kscale_zero :: "(char list,nat) acost" where
  "Kscale_zero = cost ''icmp_eq'' 1 + (cost ''if'' 1 + 4 *m Kscale_ge)"

lemma Kscale_zero_parts:
  "cost ''icmp_eq'' 1 \<le> Kscale_zero" "cost ''if'' 1 \<le> Kscale_zero" "4 *m Kscale_ge \<le> Kscale_zero"
  unfolding Kscale_zero_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_zero: "wfR2 Kscale_zero"
  unfolding Kscale_zero_def by (simp add: wfR2_wscale_ge)

lemma wscale_floor_spec:
  assumes F: "(-2::int) \<in> sints LENGTH('l::len2)"
  shows "wscale_floor TYPE('l) sh \<le> SPECT
    (emb (\<lambda>r. r = scale_floor sh) (lift_acost (4 *m Kscale_zero)))"
proof -
  let ?K = Kscale_zero
  let ?P = "\<lambda>r. r = scale_floor sh"
  have second: "MIf (sh=1) (RETURNT (-1)) (RETURNT 0) \<le> SPECT (emb ?P (lift_acost ((0+1) *m ?K)))"
    if "sh \<noteq> 0"
    by (rule mif_K[OF _ _ Kscale_zero_parts(2)]; rule spec_retK; simp add: scale_floor_def that)
  have E: "(4::nat) = 1+((1+(0+1))+1)" by presburger
  show ?thesis unfolding wscale_floor_def E
    apply (rule spec_assertK[OF F])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_zero_parts(1)]], hypsubst)
    apply (rule mif_K[OF _ _ Kscale_zero_parts(2)])
     apply (rule spec_retK, simp add: scale_floor_def)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_zero_parts(1)]], hypsubst)
    by (rule second)
qed

lemma wscale_is_zero_simr:
  assumes M: "m < max_snat LENGTH('l::len2)" and len: "length raw = m" and F: "(-2::int) \<in> sints LENGTH('l)"
  shows "simr (=) (5 *m Kscale_zero)
    (step (4 * m + n + 1) (list_all (\<lambda>x. 0 \<le> (2::int)^sh*x+2) raw))
    (wscale_is_zero TYPE('l) sh m raw)"
proof -
  let ?K = Kscale_zero
  let ?P = "\<lambda>r. r = list_all (\<lambda>x. 0 \<le> (2::int)^sh*x+2) raw"
  have G: "wscale_ge TYPE('l) m raw (scale_floor sh) \<le>
      SPECT (emb ?P (lift_acost ((m+1) *m (4 *m Kscale_ge))))"
    using wscale_ge_simr[OF M len, where lo="scale_floor sh"]
    by (simp add: simr_def tall_eq scale_floor_exact len)
  have charged: "(m+1) *m (4 *m Kscale_ge) \<le> (m+1) *m ?K"
    by (rule costmult_mono_right[OF Kscale_zero_parts(3)])
  have X: "wscale_is_zero TYPE('l) sh m raw \<le> SPECT
      (emb ?P (lift_acost ((4+(m+1)) *m ?K)))"
    unfolding wscale_is_zero_def
    by (rule spec_bindK[OF wscale_floor_spec[OF F]], hypsubst, rule spec_weaken[OF G charged])
  show ?thesis unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wscale_is_zero_llvm =
  llvm_costed_refinement[OF wscale_is_zero_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_is_zero_simr[unfolded simr_def]]

lemmas [mikan_word_checks] =
  scale_floor_exact wscale_is_zero_simr wscale_is_zero_llvm



(* Source: ScaleNative/Scale_Zero_CSR.thy *)


lemma scale_weights_arcs:
  assumes C: "csr n st to raw"
  shows "weights (arcs n st to raw) = raw"
proof -
  from C have S: "length st = Suc n" "st ! 0 = 0" "sorted st"
    "st ! n = length raw" unfolding csr_def by auto
  have W: "k \<le> n \<Longrightarrow> weights (arcs k st to raw) = map ((!) raw) [0..<st ! k]" for k
  proof (induction k)
    case 0
    then show ?case by (simp add: arcs_def S(2))
  next
    case (Suc k)
    have Z: "st ! k \<le> st ! Suc k"
      by (rule sorted_nth_mono[OF S(3)]) (use S(1) Suc.prems in simp_all)
    have U: "[0..<st ! Suc k] = [0..<st ! k] @ [st ! k..<st ! Suc k]"
      using upt_add_eq_append[of 0 "st ! k" "st ! Suc k - st ! k"] Z by simp
    have A: "arcs (Suc k) st to raw = arcs k st to raw @
        map (\<lambda>e. (k,to ! e,raw ! e)) [st ! k..<st ! Suc k]"
      by (simp add: arcs_def out_edges_def upt_Suc_append)
    have B: "map (snd \<circ> snd) (map (\<lambda>e. (k,to ! e,raw ! e)) [st ! k..<st ! Suc k])
      = map ((!) raw) [st ! k..<st ! Suc k]" by simp
    show ?case by (simp only: A U map_append Suc.IH[OF Suc_leD[OF Suc.prems]] B)
  qed
  show ?thesis unfolding W[OF order_refl] S(4) by (rule map_nth)
qed

context band_scaling_ram
begin

lemma wscale_zero_csr_simr:
  assumes M: "length raw < max_snat LENGTH('l::len2)" and F: "(-2::int) \<in> sints LENGTH('l)"
  shows "simr (=) (5 *m Kscale_zero) (tcheck_rows ((2::int)^sh) (st True) raw 0 N)
      (wscale_is_zero TYPE('l) sh (length raw) raw)"
proof -
  have W: "weights H.input = raw" by (rule scale_weights_arcs[OF H.rows])
  let ?p = "\<lambda>x. 0 \<le> (2::int)^sh * x + 2"
  have P: "list_all (\<lambda>(u,v,x). ?p x) H.input = list_all ?p (weights H.input)"
    by (auto simp: list_all_iff)
  have L: "length H.input = length raw" using arg_cong[OF W, of length] by (simp only: length_map)
  show ?thesis unfolding input_check[unfolded aE] P W L
    by (rule wscale_is_zero_simr[OF M refl F])
qed

lemmas wscale_zero_csr_llvm =
  llvm_costed_refinement[OF wscale_is_zero_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_zero_csr_simr[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  scale_weights_arcs band_scaling_ram.wscale_zero_csr_llvm



(* Source: ScaleNative/Scale_Start.thy *)


definition wscale_int :: "nat \<Rightarrow> (int,ecost) nrest" where
  "wscale_int n = RETURN (int n)"

lemma wscale_int_refine[sepref_fr_rules]:
  "(\<lambda>x. return x,wscale_int) \<in> (snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wscale_int_def
  supply [simp] = in_br_conv snat_rel_def snat.rel_def sint_rel_def sint.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

definition wscale_start ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list
    \<Rightarrow> (int \<times> bool \<times> int list,ecost) nrest" where
  "wscale_start TY sh n m raw = doN {
    p \<leftarrow> wpub_pow2 TY sh; a \<leftarrow> wscale_int p;
    ok \<leftarrow> wscale_is_zero TY sh m raw;
    q \<leftarrow> mop_array_new (sint_assn' TY) (0::int) n;
    RETURN (a,ok,q) }"

sepref_register wscale_int "wscale_start TYPE('l::len2)"

sepref_def wscale_start_impl is "uncurry3 (PR_CONST (wscale_start TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_start_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition Kscale_start :: "(char list,nat) acost" where
  "Kscale_start = cost ''shl'' 1 + (5 *m Kscale_zero + cost'_narray_new 1)"

lemma Kscale_start_parts:
  "cost ''shl'' 1 \<le> Kscale_start" "5 *m Kscale_zero \<le> Kscale_start" "cost'_narray_new 1 \<le> Kscale_start"
  unfolding Kscale_start_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_start: "wfR2 Kscale_start"
  unfolding Kscale_start_def by (simp add: wfR2_Kscale_zero wfR2_costmult)

context band_scaling_ram
begin

definition scale_start_counted :: "(int \<times> bool \<times> int list) tick" where
  "scale_start_counted = do {
    a \<leftarrow> step 1 ((2::int)^sh);
    ok \<leftarrow> tcheck_rows a (st True) raw 0 N;
    q \<leftarrow> step (N+1) (replicate N (0::int));
    tret (a,ok,q) }"

lemma wscale_start_simr:
  assumes P: "sh < LENGTH('l::len2)" "2^sh < max_snat LENGTH('l)"
    and N: "N < max_snat LENGTH('l)" and M: "length raw < max_snat LENGTH('l)"
    and SIGN: "(-2::int) \<in> sints LENGTH('l)"
  shows "simr (=) Kscale_start scale_start_counted (wscale_start TYPE('l) sh N (length raw) raw)"
proof -
  let ?K = Kscale_start
  let ?c = "tcheck_rows ((2::int)^sh) (st True) raw 0 N"
  have E: "wpub_pow2 TYPE('l) sh \<le> SPECT
      (emb (\<lambda>x. x = 2^sh) (lift_acost (1 *m ?K)))"
    unfolding wpub_pow2_def wpub_shift_one
    by (rule spec_assertK[OF conjI[OF P]])
       (rule specc2_K[OF Kscale_start_parts(1), of "(<<)" "1::nat" sh, unfolded wpub_shift_one])
  have Z: "wscale_is_zero TYPE('l) sh (length raw) raw \<le>
       SPECT (emb (\<lambda>z. z = tval ?c) (lift_acost (ttime ?c *m ?K)))"
    using simr_mono[OF wscale_zero_csr_simr[OF M SIGN] Kscale_start_parts(2)]
    unfolding simr_def .
  have Q: "mop_array_new (sint_assn' TYPE('l)) (0::int) N \<le> SPECT
      (emb (\<lambda>r. r = replicate N (0::int)) (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_start_parts(3)]])
  have X: "wscale_start TYPE('l) sh N (length raw) raw \<le> SPECT
    (emb (\<lambda>r. r = ((2::int)^sh,tval ?c,replicate N (0::int)))
      (lift_acost ((1+(ttime ?c+((N+1)+0))) *m ?K)))"
    unfolding wscale_start_def wscale_int_def nres_bind_left_identity
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF Z], hypsubst)
    apply (rule spec_bindK[OF Q], hypsubst)
    by (rule spec_retK) simp
  show ?thesis using X unfolding simr_def scale_start_counted_def tick_simps by simp
qed

lemmas wscale_start_llvm = llvm_costed_refinement[
  OF wscale_start_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wscale_start_simr[unfolded simr_def]]

lemma rresult_start_split:
  "tval rresult = tval (tbind scale_start_counted (\<lambda>(a,ok,q).
    if ok then tret (Some q) else do { j \<leftarrow> step 1 Jv; rrun j q }))"
  "ttime rresult = ttime (tbind scale_start_counted (\<lambda>(a,ok,q).
    if ok then tret (Some q) else do { j \<leftarrow> step 1 Jv; rrun j q }))"
  by (simp_all add: rresult_flat scale_start_counted_def tick_simps)

end



(* Source: ScaleNative/Scale_Result_Machine.thy *)


type_synonym wscale_result_fixed = "nat \<times> nat \<times> nat \<times> nat \<times> int \<times> wscale_config_dims"
type_synonym wscale_result_graph = "wscale_config_triple \<times> wscale_config_triple \<times> wscale_config_triple"
type_synonym wscale_result_out = "bool \<times> wscale_round_data"

abbreviation "wscale_result_fixed_assn l \<equiv> snat_assn' l \<times>\<^sub>a snat_assn' l
   \<times>\<^sub>a snat_assn' l \<times>\<^sub>a snat_assn' l \<times>\<^sub>a sint_assn' l \<times>\<^sub>a wscale_cfg_dims l"
abbreviation "wscale_result_graph_assn l \<equiv> wscale_cfg_triple l \<times>\<^sub>a wscale_cfg_triple l \<times>\<^sub>a wscale_cfg_triple l"
abbreviation "wscale_result_out_assn l \<equiv> bool1_assn \<times>\<^sub>a wscale_round_data_assn l"

definition wscale_result ::
  "'l::len2 itself \<Rightarrow> wscale_result_fixed \<Rightarrow> wscale_round_sources \<Rightarrow> int list
    \<Rightarrow> wscale_result_graph \<Rightarrow> (wscale_result_out,ecost) nrest" where
  "wscale_result TY fixed sources raw graph = (case fixed of (sh,m,k,J,cap,(r,L,b,N)) \<Rightarrow>
    case graph of (fw,bw,tbl) \<Rightarrow> doN {
      (a,zero,q) \<leftarrow> wscale_start TY sh N m raw;
      MIf zero (RETURN (True,fw,bw,tbl,q)) (doN {
         (jl,ok,out) \<leftarrow> wscale_run TY (a,cap,m,k,(r,L,b,N)) sources (J,True,fw,bw,tbl,q);
         RETURN (ok,out) }) })"

sepref_register "wscale_result TYPE('l::len2)"

sepref_def wscale_result_impl is "uncurry3 (PR_CONST (wscale_result TYPE('l::len2)))"
  :: "(wscale_result_fixed_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_round_sources_assn TYPE('l))\<^sup>k
     *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_result_graph_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wscale_result_out_assn TYPE('l)"
  unfolding PR_CONST_def wscale_result_def
  by sepref



(* Source: PublicFinal/Mikan_Machine.thy *)


definition wpub_mikan_core :: "'l::len2 itself \<Rightarrow> wpub_core_cb" where
  "wpub_mikan_core TY = wpub_core_run TY (wscale_result TY)"

definition wpub_mikan :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_mikan TY = wpub_entry TY (wpub_mikan_core TY)"

definition mikan_verified_impl where
  "mikan_verified_impl n m src es =
     wpub_entry_impl (wpub_core_run_impl wscale_result_impl) n m src es"

lemma wpub_mikan_core_refine:
  "(uncurry2 (wpub_core_run_impl wscale_result_impl), uncurry2 (PR_CONST (wpub_mikan_core TYPE('l::len2)))) \<in>
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding wpub_mikan_core_def
  by (rule wpub_core_run_impl.refine[OF wscale_result_impl.refine])

lemma mikan_verified_refine:
  "(uncurry3 mikan_verified_impl, uncurry3 (PR_CONST (wpub_mikan TYPE('l::len2)))) \<in>
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding wpub_mikan_def mikan_verified_impl_def
  by (rule wpub_entry_impl.refine[OF wpub_mikan_core_refine])

lemmas [mikan_word_checks] =
  wpub_mikan_core_refine mikan_verified_refine



(* Source: FrontWork/Public_Entry_Restore.thy *)


lemma wpub_restore_layout_simr:
  assumes z: "wpub_observe z = Some r" "fst z \<in> {1,2,3}"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n" "length cid = n"
    and J: "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst (snd z))"
      "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (snd (snd z))"
  shows "simr (wpub_entry_rel n) (5 *m Kpub_rest)
    (trestore n mk cid r) (wpub_restore TYPE('l) n mk cid z)"
proof -
  obtain tag src where Z: "z = (tag,src)" by (cases z)
  let ?P = "\<lambda>x. wpub_entry_rel n x (Some (rrestore n mk cid r))"
  let ?C = Kpub_rest
  let ?N = "11*n+3"
  let ?yes = "doN {
          ds \<leftarrow> wpub_restore_dist TYPE('l) n mk cid src;
          wpub_drop_dists TYPE('l) src;
          mop_free mk;
          mop_free cid;
          RETURN (tag,ds) }"
  let ?no = "doN { mop_free mk; mop_free cid; RETURN (tag,src) }"
  have F: "MIf (tag=3) ?yes ?no \<le> SPECT (emb ?P (lift_acost ((?N+1) *m ?C)))"
  proof (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    assume t: "tag=3"
    have fz: "fst z = 3" using Z t by simp
    have D: "wpub_restore_dist TYPE('l) n mk cid src \<le> SPECT
        (emb (wpub_rest_inv mk cid src n n) (lift_acost (?N *m ?C)))"
      by (rule wpub_restore_dist_spec[OF n(1,3,4) J(1)[OF fz, unfolded Z snd_conv] J(2)[OF fz, unfolded Z snd_conv]])
    have R: "r = Distances (map (wpub_project src) [0..<length (fst src)])"
      using z(1) unfolding Z t wpub_observe_def prod.case by simp
    have properties: "?P (tag,ds)" if I: "wpub_rest_inv mk cid src n n ds" for ds
    proof -
      have L: "wpub_result_layout n (tag,ds)"
        using I unfolding t wpub_result_layout_def wpub_rest_inv_def fst_conv snd_conv by simp
      have S: "wpub_observe (tag,ds) = Some (rrestore n mk cid r)"
        unfolding t R by (rule wpub_restore_dist_observe[OF I J(1)[OF fz, unfolded Z snd_conv]])
      show ?thesis unfolding wpub_entry_rel_def using L S by blast
    qed
    have "?yes \<le> SPECT (emb ?P (lift_acost ((?N+0) *m ?C)))"
      unfolding wpub_drop_dists_ret mop_free_def nres_bind_left_identity
      by (rule spec_bindK[OF D], rule spec_retK[where n=0], rule properties)
    then show "?yes \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))" by simp
  next
    assume t: "tag \<noteq> 3"
    have tags: "tag=1 \<or> tag=2" using z(2) unfolding Z fst_conv using t by auto
    have "?P (tag,src)" using z(1) tags unfolding Z wpub_entry_rel_def wpub_result_layout_def wpub_observe_def prod.case
      by (auto simp: rrestore_def)
    then show "?no \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))"
      unfolding mop_free_def nres_bind_left_identity by (rule spec_retK)
  qed
  have c: "1 + ((?N+1)+0) \<le> (3*n+1)*5" by presburger
  show ?thesis unfolding simr_def Z wpub_restore_def prod.case trestore_eq tick_simps costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF n(2)])
     apply (rule spec_bindK[OF specc2_K[OF Kpub_rest_parts(6)]], hypsubst)
     apply (rule spec_bindK[OF F])
     apply (rule spec_retK[where n=0], assumption)
    by (rule c)
qed

lemma wpub_restore_layout_call_simr:
  assumes z: "wpub_core_rel (length ns) z r"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n"
    and D: "distinct ns" and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and M: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
  shows "simr (wpub_entry_rel n) (5 *m Kpub_rest)
    (trestore n mk (tval (tcid n ns)) r) (wpub_restore TYPE('l) n mk (tval (tcid n ns)) z)"
proof (rule wpub_restore_layout_simr[OF wpub_core_rel_shape(1,2)[OF z] n tpub_cid_len])
  fix v assume t: "fst z = 3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (fst (snd z))"
    unfolding wpub_core_rel_shape(3)[OF z t] by (rule tpub_cid_guard[OF D R M v])
next
  fix v assume t: "fst z = 3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (snd (snd z))"
    unfolding wpub_core_rel_shape(4)[OF z t] by (rule tpub_cid_guard[OF D R M v])
qed



(* Source: FrontWork/Public_Entry_Spec.thy *)
section \<open>Composing the public refinement with the compact core contract\<close>



definition Kpub_entry0 :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kpub_entry0 K = Kpub_input + (Kpub_prep + (Kpub_condense +
     (Kdown_free + (5 *m Kpub_rest + (K + (cost'_narray_new 1 + cost ''if'' 1))))))"

lemma Kpub_entry0_parts:
  "Kpub_input \<le> Kpub_entry0 K" "Kpub_prep \<le> Kpub_entry0 K" "Kpub_condense \<le> Kpub_entry0 K"
  "Kdown_free \<le> Kpub_entry0 K" "5 *m Kpub_rest \<le> Kpub_entry0 K" "K \<le> Kpub_entry0 K"
  "cost'_narray_new 1 \<le> Kpub_entry0 K" "cost ''if'' 1 \<le> Kpub_entry0 K"
  unfolding Kpub_entry0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kpub_entry :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kpub_entry K = 3 *m Kpub_entry0 K"

lemma wfR2_Kpub_entry:
  assumes "wfR2 K"
  shows "wfR2 (Kpub_entry K)"
  unfolding Kpub_entry_def Kpub_entry0_def
  using assms by (simp add: wfR2_costmult wfR2_Kpub_input wfR2_Kpub_prep wfR2_Kpub_condense
      wfR2_Kdown_free wfR2_Kpub_restore)

lemma wpub_rejected_spec:
  "wpub_rejected TYPE('l::len2) \<le> SPECT
    (emb (\<lambda>x. wpub_entry_rel n x None) (lift_acost (2 *m Kpub_entry0 K)))"
proof -
  let ?K = "Kpub_entry0 K"
  have Z0: "cost'_narray_new 0 \<le> (0+1) *m ?K" by (rule narray_new_K[OF Kpub_entry0_parts(7)])
  have C: "cost'_narray_new 0 \<le> 1 *m ?K"
    using Z0 by simp
  have M: "mop_array_new bool1_assn False 0 \<le> SPECT
     (emb (\<lambda>r. r = []) (lift_acost (1 *m ?K)))"
    by (rule spec_postK[OF spec_weaken[OF array_new_spec C]]) simp
  have Z: "wmsetup_labels TYPE('l) 0 \<le> SPECT
     (emb (\<lambda>r. r = []) (lift_acost (1 *m ?K)))"
    by (rule spec_postK[OF spec_weaken[OF wmsetup_labels_spec C]]) simp
  have Q: "wpub_entry_rel n (0,[],[]) None"
    by (simp add: wpub_entry_rel_def wpub_result_layout_def wpub_observe_def)
  have X: "wpub_rejected TYPE('l) \<le> SPECT
     (emb (\<lambda>x. wpub_entry_rel n x None) (lift_acost ((1+(1+0)) *m ?K)))"
    unfolding wpub_rejected_def
    by (rule spec_bindK[OF M], hypsubst, rule spec_bindK[OF Z], hypsubst, rule spec_retK[where n=0], rule Q)
  have E: "1+(1+0) = (2::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

text \<open>The caller supplies only the full core's refinement on the compact
  graph produced by this input. The front end does not assume the core
  succeeds. Tags for cycle and overflow are restored unchanged.\<close>

lemma wpub_entry_valid_spec:
  assumes V: "valid_unbounded_input n A s" and m: "m = length A"
    and fit: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)"
    and H: "\<And>ns. unbounded_compaction n A s ns \<Longrightarrow>
       simr (wpub_core_rel (length ns)) K (rcore_answer (weighted_records A ns) (length ns))
          (core (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
  shows "wpub_entry_valid TYPE('l) core n m s A \<le> SPECT
    (emb (\<lambda>x. wpub_entry_rel n x (tval (tpub_entry_valid n A s)))
      (lift_acost ((ttime (tpub_entry_valid n A s) + (n+1)) *m Kpub_entry0 K)))"
proof -
  let ?K = "Kpub_entry0 K"
  let ?T = "tpub_entry_valid n A s"
  let ?P = "tpub_prepare n A s"
  have n: "n < max_snat LENGTH('l)" using fit(1) by presburger
  obtain ns mk adj where p: "tval ?P = (ns,mk,adj)"
    and nc: "unbounded_compaction n A s ns" and dst: "distinct ns"
    and range: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and mk: "length mk = n" "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    and adj: "length adj = n"
       "\<And>u. u < n \<Longrightarrow> adj ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    by (rule tpub_prepare_ready[OF V]) blast
  let ?D = "tpub_condense n ns adj"
  obtain cid cs where d: "tval ?D = (cid,cs)" by (cases "tval ?D") auto
  have ci: "cid = tval (tcid n ns)"
    using arg_cong[OF d, of fst] unfolding tpub_condense_def by (simp only: tick_simps fst_conv)
  have cS: "fst (snd (tval ?D)) = weighted_records A ns"
    by (rule tpub_condense_core_ready(4)[OF nc dst range adj(2)]) (rule reflexive)?
  have C: "fst cs = weighted_records A ns" using cS unfolding d by simp
  let ?N = "length ns"
  let ?cs = "fst cs"
  let ?R = "rcore_answer ?cs ?N"
  let ?r = "tval ?R"
  let ?F = "trestore n mk cid ?r"
  note E = tpub_entry_valid_exact[OF p d refl]
  have P: "wpub_prepare TYPE('l) n m s A \<le> SPECT
      (emb (\<lambda>x. x = (ns,mk,map Some adj)) (lift_acost (ttime ?P *m ?K)))"
    using simr_mono[OF wpub_prepare_simr[OF V m fit(1)] Kpub_entry0_parts(2)]
    unfolding simr_def p wpub_prepare_rel_def prod.case .
  have D: "wpub_condense TYPE('l) n ns (map Some adj) \<le> SPECT
      (emb (\<lambda>x. x = (map Some adj,?N,cid,length ?cs,?cs)) (lift_acost (ttime ?D *m ?K)))"
    using simr_mono[OF wpub_condense_ready[OF V p fit(1)] Kpub_entry0_parts(3)]
    unfolding simr_def d fst_conv snd_conv .
  have G: "wdown_free TYPE('l) n (map Some adj) \<le> SPECT
      (emb (\<lambda>x. x = n) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF wdown_free_spec[OF adj(1)[symmetric] n] costmult_mono_right[OF Kpub_entry0_parts(4)]])
  have R: "core ?N (length ?cs) ?cs \<le> SPECT
      (emb (\<lambda>x. wpub_core_rel ?N x ?r) (lift_acost (ttime ?R *m ?K)))"
    unfolding C by (rule simr_mono[OF H[OF nc] Kpub_entry0_parts(6), unfolded simr_def])
  have F: "wpub_restore TYPE('l) n mk cid z \<le> SPECT
      (emb (\<lambda>x. wpub_entry_rel n x (tval ?F)) (lift_acost (ttime ?F *m ?K)))"
    if "wpub_core_rel ?N z ?r" for z
    unfolding ci
    by (rule simr_mono[OF wpub_restore_layout_call_simr[OF that n fit(2) mk(1) dst range mk(2)]
        Kpub_entry0_parts(5), unfolded simr_def])
  have X: "wpub_entry_valid TYPE('l) core n m s A \<le> SPECT
      (emb (\<lambda>x. wpub_entry_rel n x (tval ?F))
        (lift_acost ((ttime ?P + (ttime ?D + (0 + ((n+1) + (ttime ?R + ttime ?F))))) *m ?K)))"
    unfolding wpub_entry_valid_def mop_free_def nres_bind_left_identity
    apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF D], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF vforget_K])
    apply (rule spec_bindK[OF G])
    apply (rule spec_bindK[OF R])
    by (rule F)
  have units: "ttime ?P + (ttime ?D + (0 + ((n+1) + (ttime ?R + ttime ?F)))) =
      ttime ?T + (n+1)" unfolding E(2) by presburger
  show ?thesis by (rule X[unfolded E(1)[symmetric] units])
qed

lemma wpub_entry_simr_fit:
  assumes m: "m = length A"
    and fit: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)"
    and H: "\<And>ns. unbounded_compaction n A s ns \<Longrightarrow>
       simr (wpub_core_rel (length ns)) K (rcore_answer (weighted_records A ns) (length ns))
          (core (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
  shows "simr (wpub_entry_rel n) (Kpub_entry K) (rpublic n A s)
    (wpub_entry TYPE('l) core n m s A)"
proof -
  let ?K = "Kpub_entry0 K"
  let ?I = "tinput n A s"
  let ?B = "tpub_entry_valid n A s"
  let ?T = "tpub_entry n A s"
  let ?v = "valid_unbounded_input n A s"
  let ?q = "if ?v then ttime ?B + (n+1) else 2"
  let ?P = "\<lambda>x. wpub_entry_rel n x (tval ?T)"
  have mfit: "m < max_snat LENGTH('l)" using fit(1) unfolding m by presburger
  have VT: "tval ?I = ?v" by (simp only: tinput_eq tick_simps)
  have I: "wpub_input TYPE('l) n m s A \<le> SPECT
      (emb (\<lambda>x. x = ?v) (lift_acost (ttime ?I *m ?K)))"
    by (rule simr_mono[OF wpub_input_simr[OF m mfit, where n=n and s=s]
        Kpub_entry0_parts(1), unfolded simr_def VT])
  have branched: "MIf ?v (wpub_entry_valid TYPE('l) core n m s A) (wpub_rejected TYPE('l))
      \<le> SPECT (emb ?P (lift_acost ((?q+1) *m ?K)))"
  proof (rule mif_K[OF _ _ Kpub_entry0_parts(8)])
    assume v: ?v
    have eq: "tval ?T = tval ?B" unfolding tpub_entry_def tick_simps VT if_P[OF v] by (rule refl)
    show "wpub_entry_valid TYPE('l) core n m s A \<le> SPECT (emb ?P (lift_acost (?q *m ?K)))"
      unfolding if_P[OF v] eq
      by (rule wpub_entry_valid_spec[where core=core and K=K, OF v m fit]) (erule H)
  next
    assume v: "\<not> ?v"
    have eq: "tval ?T = None" unfolding tpub_entry_def tick_simps VT if_not_P[OF v] by (rule refl)
    show "wpub_rejected TYPE('l) \<le> SPECT (emb ?P (lift_acost (?q *m ?K)))"
      unfolding if_not_P[OF v] eq by (rule wpub_rejected_spec)
  qed
  have X: "wpub_entry TYPE('l) core n m s A \<le> SPECT
       (emb ?P (lift_acost ((ttime ?I + (?q+1)) *m ?K)))"
    unfolding wpub_entry_def by (rule spec_bindK[OF I], hypsubst, rule branched)
  have T: "ttime ?T = ttime ?I + (if ?v then ttime ?B else 0)"
    unfolding tpub_entry_def by (cases ?v; simp only: tick_simps VT if_True if_False)
  have i2: "2 \<le> ttime ?I" unfolding tinput_eq tick_simps by simp
  have C: "ttime ?I + (?q+1) \<le> ttime ?T * 3"
  proof (cases ?v)
    case True
    show ?thesis unfolding T if_P[OF True]
      using i2 tpub_entry_valid_dfs_charge[of n A s] by presburger
  next
    case False
    show ?thesis unfolding T if_not_P[OF False] using i2 by presburger
  qed
  show ?thesis unfolding simr_def Kpub_entry_def costmult_assoc tpub_entry_exact(1,2)[symmetric]
    by (rule spec_moreK[OF X C])
qed

lemma wpub_entry_simr:
  assumes m: "m = length A"
    and W: "2 ^ 62 * (n + length A + mag A + 2) ^ 4 < max_snat LENGTH('l::len2)"
    and H: "\<And>ns. unbounded_compaction n A s ns \<Longrightarrow>
       simr (wpub_core_rel (length ns)) K (rcore_answer (weighted_records A ns) (length ns))
          (core (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
  shows "simr (wpub_entry_rel n) (Kpub_entry K) (rpublic n A s)
    (wpub_entry TYPE('l) core n m s A)"
  by (rule wpub_entry_simr_fit[where core=core and K=K, OF m tpub_entry_word_fit(1,4)[OF W]]) (erule H)

lemmas wpub_entry_fit_llvm =
  llvm_costed_refinement[OF wpub_entry_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_entry_simr_fit[unfolded simr_def]]

lemmas wpub_entry_llvm =
  llvm_costed_refinement[OF wpub_entry_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_entry_simr[unfolded simr_def]]

lemma wpub_entry_public_result:
  assumes R: "wpub_entry_rel n x (tval (rpublic n A s))"
  shows "wpub_observe x = band_public n A s"
    "fst x = wpub_result_tag (band_public n A s)"
    "wpub_observe x = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
    "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n \<and> length (snd (snd x)) = n"
proof -
  have obs: "wpub_observe x = tval (rpublic n A s)" using R unfolding wpub_entry_rel_def by blast
  show "wpub_observe x = band_public n A s" unfolding obs by (rule rpublic_spec(1))
  show "fst x = wpub_result_tag (band_public n A s)"
    unfolding rpublic_spec(1)[symmetric] by (rule wpub_entry_rel_tag[OF R])
  show "wpub_observe x = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r" unfolding obs by (rule rpublic_word_ram(2))
  show "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n \<and> length (snd (snd x)) = n"
    using R unfolding wpub_entry_rel_def wpub_result_layout_def by blast
qed

lemmas [mikan_word_checks] =
  wpub_entry_llvm wpub_entry_fit_llvm wpub_entry_simr wpub_entry_public_result
  wpub_entry_rel_tag tpub_entry_exact tpub_entry_word_fit wfR2_Kpub_entry



(* Source: CoreWork/Public_Core_Run.thy *)


definition wcore_scale_rel :: "wcore_scale_graph \<Rightarrow> wcore_scale_out \<Rightarrow> int list option \<Rightarrow> bool" where
  "wcore_scale_rel g x q \<longleftrightarrow> (case x of (ok,fw,bw,tbl,p) \<Rightarrow>
     (fw,bw,tbl)=g \<and> wpub_scale_opt_rel (ok,p) q)"

definition Kcore_cap :: "(char list,nat) acost" where
  "Kcore_cap = cost ''mul'' 1 + cost ''add'' 1"

definition Kcore_cont :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kcore_cont K = Kcore_cap + (K + Kpub_finish)"

definition Kpub_core_run :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kpub_core_run K = Kpub_core_init + 6 *m Kcore_cont K"

lemma wfR2_Kcore_cont: "wfR2 K \<Longrightarrow> wfR2 (Kcore_cont K)"
  unfolding Kcore_cont_def Kcore_cap_def by (simp add: wfR2_Kpub_finish)

lemma wfR2_Kpub_core_run: "wfR2 K \<Longrightarrow> wfR2 (Kpub_core_run K)"
  unfolding Kpub_core_run_def by (simp add: wfR2_Kpub_core_init wfR2_Kcore_cont wfR2_costmult)

lemma Kcore_cont_parts:
  "Kcore_cap \<le> Kcore_cont K" "K \<le> Kcore_cont K" "Kpub_finish \<le> Kcore_cont K"
  unfolding Kcore_cont_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wcore_run_cap_simr:
  assumes W: "4*N+4 < max_snat LENGTH('l::len2)"
  shows "simr (=) Kcore_cap (step 2 (4*int N+4)) (wcore_run_cap TYPE('l) N)"
proof -
  let ?K = Kcore_cap
  let ?M = "max_snat LENGTH('l)"
  have P: "4<?M \<and> 4*N<?M" using W by presburger
  have U: "cost ''mul'' 1 \<le> ?K" "cost ''add'' 1 \<le> ?K"
    unfolding Kcore_cap_def by (rule acost_le_add_nat, rule acost_le_add_left)
  have A: "wcore_add TYPE('l) (4*N) 4 \<le>
       SPECT (emb (\<lambda>r. r=4*N+4) (lift_acost (1 *m ?K)))"
    by (rule wcore_add_simr[OF W U(2), unfolded simr_def tick_simps])
  have X: "wcore_run_cap TYPE('l) N \<le>
      SPECT (emb (\<lambda>r. r=4*int N+4) (lift_acost ((1+(1+0)) *m ?K)))"
    unfolding wcore_run_cap_def
    apply (rule spec_assertK[OF P])
    apply (rule spec_bindK[OF specc2_K[OF U(1)]], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    unfolding Radix_W.wint_def
    by (rule spec_retK) simp
  have e: "1+(1+0)=(2::nat)" by simp
  show ?thesis unfolding simr_def tick_simps by (rule X[unfolded e])
qed

lemma wcore_free_sources_ret: "wcore_free_sources TY x = RETURN ()"
  unfolding wcore_free_sources_def mop_free_def nres_bind_left_identity by (cases x) auto

lemma wcore_free_fin_ret: "wcore_free_fin TY x = RETURN ()"
  unfolding wcore_free_fin_def mop_free_def nres_bind_left_identity by (cases x) auto

lemma wcore_free_triple_ret: "wcore_free_triple TY x = RETURN ()"
  unfolding wcore_free_triple_def mop_free_def nres_bind_left_identity by (cases x) auto

lemma wpub_finish_core_rel: "wpub_finish_rel N x y \<Longrightarrow> wpub_core_rel N x y"
  unfolding wpub_finish_rel_def wpub_core_rel_def wpub_entry_rel_def wpub_result_layout_def by auto

lemma wpub_after_init_simr:
  assumes W: "4*N+4 < max_snat LENGTH('l::len2)"
    and P: "1 \<le> ttime p"
    and S: "simr (wcore_scale_rel ((fs,fd,fi),bw,(lt,ms,bt))) K p
      (scale (sb,m,r,J,4*int N+4,(r,L,b,N)) (wl,ef,et) raw ((fs,fd,fi),bw,(lt,ms,bt)))"
    and F: "\<And>q. tval p = Some q \<Longrightarrow>
      wpub_finish_fit TYPE('l) M (N,m,sb,ch) (fs,fd,raw,Tl) q"
  shows "simr (wpub_core_rel N) (6 *m Kcore_cont K) (tbind p (tpub_finish N fs fd raw Tl sb ch))
    (wpub_after_init TYPE('l) scale N m
      ((ef,et,wl,(fs,fd,fi),bw,raw),(Wb,kw,ch,sb,J,r,lt,Tl),(ms,v,bt,L,b)))"
proof -
  let ?G = "tpub_finish N fs fd raw Tl sb ch"
  let ?A = "wpub_after_init TYPE('l) scale N m
      ((ef,et,wl,(fs,fd,fi),bw,raw),(Wb,kw,ch,sb,J,r,lt,Tl),(ms,v,bt,L,b))"
  let ?C = "Kcore_cont K"
  let ?p = "\<lambda>q. tbind (step 3 ()) (\<lambda>_. ?G q)"
  let ?T = "tbind (step 2 (4*int N+4)) (\<lambda>_. tbind p ?p)"
  let ?g = "((fs,fd,fi),bw,(lt,ms,bt))"
  let ?rel = "wpub_finish_rel N"
  note CAP = simr_mono[OF wcore_run_cap_simr[OF W] Kcore_cont_parts(1)]
  note SS = simr_mono[OF S Kcore_cont_parts(2)]
  have C: "simr ?rel ?C ?T ?A"
    unfolding wpub_after_init_def prod.case nres_bind_left_identity wcore_free_sources_ret wcore_free_fin_ret
      wcore_free_triple_ret mop_free_def f_nres_bind_right_identity
    apply (rule wfinish_bind[OF CAP])
    apply (simp only: tick_simps)
    apply (rule simr_bind[OF SS])
    subgoal premises XX for x
  proof -
    have X: "wcore_scale_rel ?g x (tval p)" by (rule XX)
    obtain ok fs' fd' fi' bw' tbl' q where xx: "x=(ok,(fs',fd',fi'),bw',tbl',q)" by (cases x) auto
    have eq: "fs'=fs" "fd'=fd" "fi'=fi" "bw'=bw" "tbl'=(lt,ms,bt)"
      using X unfolding wcore_scale_rel_def xx wpub_scale_opt_rel_def by simp_all
    have Q: "tval p = (if ok then Some q else None)"
      using X unfolding wcore_scale_rel_def xx wpub_scale_opt_rel_def by simp
    have V: "ok \<Longrightarrow> wpub_finish_fit TYPE('l) M (N,m,sb,ch) (fs,fd,raw,Tl) q"
      by (rule F) (simp only: Q if_True)
    have E: "ttime (?G (tval p))+3 = 3+ttime (?G (tval p))" by (rule add.commute)
    have A: "simr ?rel ?C (?p (tval p)) (wpub_core_finish TYPE('l) (N,m,sb,ch) (fs,fd,raw,Tl) ok q)"
      unfolding simr_def tick_simps
      by (rule spec_weaken[OF wpub_core_finish_spec[OF Q V, unfolded E]
            costmult_mono_right[OF Kcore_cont_parts(3)]])
    show ?thesis unfolding xx eq prod.case by (rule A)
  qed
    done
  have V: "tval ?T = tval (tbind p ?G)" by simp
  have L: "1\<le>t \<Longrightarrow> 2+(t+(3+u)) \<le> (t+u)*6" for t u :: nat by presburger
  have T: "ttime ?T \<le> ttime (tbind p ?G)*6" unfolding tick_simps by (rule L[OF P])
  have R: "simr ?rel (6 *m ?C) (tbind p ?G) ?A"
    unfolding simr_def costmult_assoc by (rule spec_moreK[OF C[unfolded simr_def V] T])
  show ?thesis by (rule simr_rel[OF R wpub_finish_core_rel])
qed

lemma wpub_core_run_simr:
  assumes I: "simr (=) Kpub_core_init (tpub_core_init cs N) (wpub_core_init TYPE('l::len2) N m cs)"
    and C: "simr (wpub_core_rel N) (6 *m Kcore_cont K)
       (tpub_core_finish N (tval (tpub_core_init cs N)))
       (wpub_after_init TYPE('l) scale N m (tval (tpub_core_init cs N)))"
  shows "simr (wpub_core_rel N) (Kpub_core_run K) (rcore_answer cs N) (wpub_core_run TYPE('l) scale N m cs)"
proof -
  have a: "Kpub_core_init \<le> Kpub_core_run K" unfolding Kpub_core_run_def by (rule acost_le_add_nat)
  have b: "6 *m Kcore_cont K \<le> Kpub_core_run K" unfolding Kpub_core_run_def by (rule acost_le_add_left)
  note I' = simr_mono[OF I a]
  note C' = simr_mono[OF C b]
  have R: "simr (wpub_core_rel N) (Kpub_core_run K)
       (tbind (tpub_core_init cs N) (tpub_core_finish N)) (wpub_core_run TYPE('l) scale N m cs)"
    unfolding wpub_core_run_def
    by (rule wfinish_bind[OF I']) (rule C')
  have v: "tval (rcore_answer cs N) = tval (tbind (tpub_core_init cs N) (tpub_core_finish N))"
    by (rule rcore_answer_from_init(1))
  have t: "ttime (rcore_answer cs N) = ttime (tbind (tpub_core_init cs N) (tpub_core_finish N))"
    by (rule rcore_answer_from_init(2))
  show ?thesis unfolding simr_def v t by (rule R[unfolded simr_def])
qed

lemmas wpub_core_run_llvm = llvm_costed_refinement[OF
  wpub_core_run_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wpub_core_run_simr[unfolded simr_def]]

lemmas [mikan_word_checks] =
  wpub_after_init_simr wpub_core_run_simr wpub_core_run_llvm wfR2_Kpub_core_run



(* Source: CoreWork/Public_Core_Budget.thy *)
section \<open>Explicit bounds for the compact scaling and finishing budgets\<close>



context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT by (rule compact_rows(1))

lemma rcore_compact_scale_locale:
  "band_scaling_ram rN rst rto rid (tails C) (targets C) rW rraw edgeweight rT rr rr rkw (level_table rr (2 ^ rkw))
    (btab_dp (Suc rvol)) rvol (weights C) (word_rows.masses rN rst) rvol (band_levels rvol) (band_bits rvol)
    S.H.G.saved (rH - S.H.G.saved) (bits rW + (rH - S.H.G.saved))"
proof (intro band_scaling_ram.intro[OF compact_rows(1)] nat_keys.intro band_scaling_ram_axioms.intro)
  show "0 < rr" by simp
  show "rkw \<le> rr * rr" using Suc_floor_sqrt_power2_gt[of rkw] by (simp add: power2_eq_square)
  show "rN < 2 ^ rkw" by (rule less_two_power_bits)
  show "\<And>x. x \<le> rvol \<Longrightarrow> btab_dp (Suc rvol) ! x = bits x" using btab_dp[of "Suc rvol"] by simp
  show "S.volume \<le> rvol" using rvol by simp
  show "rr = floor_sqrt rkw + 1" "rr = floor_sqrt rkw + 1" by simp_all
  have "rkw \<le> bits S.volume" using n_le_vol rvol by (intro bits_mono) simp
  also have "\<dots> \<le> S.bandL" by (rule bits_le_levels)
  finally show "rkw \<le> S.bandL" .
  show "length (weights C) = length (tails C)" by simp
  show "\<And>i. i < length (tails C) \<Longrightarrow> weights C ! i = edgeweight (tails C ! i) (targets C ! i)"
  proof -
    fix i assume i: "i < length (tails C)"
    obtain u v z where c: "C ! i = (u, v, z)" by (cases "C ! i")
    have "(u, v, z) \<in> set C" using nth_mem[of i C] i c by simp
    then show "weights C ! i = edgeweight (tails C ! i) (targets C ! i)" using arc_rep c i by simp
  qed
qed (use rvol in simp_all)

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

text \<open>The public magnitude proof needs these bounds internally. Expose
  them also for the additional temporary fields in the LLVM refinement.\<close>

lemma rcore_compact_budgets:
  "R.Bsc \<le> 2331316494607000000 * rY ^ 4"
  "R.Bd \<le> 100 * rY ^ 4"
  "R.Bcore (2 ^ rH) \<le> 2 ^ 62 * rY ^ 4"
  "R.QJ \<le> 16 * rY ^ 3"
  "R.Sd \<le> 4 * rY ^ 2"
proof -
  define Y where "Y = rY"
  define y4 where "y4 = Y ^ 4"
  let ?M = "4611686018427387904 * Y ^ 4"
  have e62: "(2::nat) ^ 62 = 4611686018427387904" by simp
  have N0: "0 < rN" using ns by simp
  have Y1: "1 \<le> Y" unfolding Y_def by simp
  have Y2: "1 \<le> Y ^ 2" using Y1 by simp
  have Yy: "Y \<le> y4" unfolding y4_def using power_increasing[of 1 4 Y] Y1 by simp
  have y1: "1 \<le> y4" using Y1 Yy by linarith
  have pw: "a \<le> c * Y ^ i \<Longrightarrow> i \<le> 4 \<Longrightarrow> a \<le> c * y4" for a c i unfolding y4_def using pup[OF Y1] by blast
  have nY: "rN \<le> Y" "length C \<le> Y" "mag (weights C) \<le> Y" unfolding Y_def by simp_all
  have nN: "rN \<le> y4" using nY Yy by linarith
  have WY: "rW \<le> Y" unfolding Y_def by (rule rW_le)
  have Wp: "0 < rW" by (rule weight_extent(1))
  have kwN: "bits rN \<le> rN" by (rule bits_le)
  have p4: "2 ^ rH \<le> 4 * rN" by (rule bits_pow_le[OF N0])
  have p2: "2 ^ rkw \<le> 2 * rN" by (rule two_power_bits[OF N0])
  have rrb: "rr \<le> rH" using floor_sqrt_le[of rkw] by simp
  have rrY: "rr \<le> Y" using rrb kwN nY(1) Y1 unfolding Y_def by simp
  have prr0: "2 ^ rr \<le> (2::nat) ^ rH" by (rule power_increasing[OF rrb]) simp
  have prr: "2 ^ rr \<le> 4 * rN" using prr0 p4 by linarith
  have vY: "rvol + 1 \<le> 2 * Y" using vol_le unfolding Y_def by simp
  have vS: "S.volume = rvol" by (rule rvol[symmetric])

  text \<open>The band divider.\<close>
  have Lb: "S.bandL = (2 ^ S.bandb) ^ 8" by (simp add: band_levels_def)
  have b1: "1 \<le> S.bandb" by (simp add: band_bits_def)
  note BC = band_consts[OF b1 Lb]
  have LY: "S.bandL \<le> 512 * Y ^ 1"
  proof -
    have l1: "S.bandL \<le> 256 * Suc (bits S.volume)" by (rule band_levels_le)
    have l2: "bits S.volume \<le> S.volume" by (rule bits_le)
    have l3: "bits S.volume + 1 \<le> 2 * Y" using l2 vY unfolding vS by linarith
    have "256 * Suc (bits S.volume) \<le> 512 * Y"
    proof -
      obtain x where x: "x = bits S.volume" by blast
      have "x + 1 \<le> 2 * Y" using l3 unfolding x .
      then have "256 * Suc x \<le> 512 * Y" by simp
      then show ?thesis unfolding x .
    qed
    then show ?thesis using l1 by simp
  qed
  have L2: "S.bandL * S.bandL \<le> 262144 * Y ^ 2" by (rule pmul[OF LY LY]) simp_all
  have L3: "S.bandL * (S.bandL * S.bandL) \<le> 134217728 * Y ^ 3" by (rule pmul[OF LY L2]) simp_all
  have LL: "S.bandL ^ 2 \<le> 262144 * Y ^ 2" using L2 by (simp add: power2_eq_square)
  have G: "R.bGs \<le> 8192 * Y ^ 1" using BC(1) LY by linarith
  have NN: "Suc R.bNs \<le> 2621441 * Y ^ 2" using BC(2) L2 Y2 by linarith
  have "R.bNs \<le> 2621440 * Y ^ 2" using BC(2) L2 by linarith
  then have NN0: "R.bNs \<le> 2621440 * y4" by (rule pw) simp
  have "band_divider.bS S.bandL S.bandb \<le> 85899345920 * Y ^ 3" using BC(3) L3 by linarith
  then have SS: "band_divider.bS S.bandL S.bandb \<le> 85899345920 * y4" by (rule pw) simp
  have "band_divider.bH S.bandL S.bandb \<le> 204800 * Y ^ 1" using BC(4) LY by linarith
  then have HH: "band_divider.bH S.bandL S.bandb \<le> 204800 * y4" by (rule pw) simp
  have "band_divider.hS S.bandL S.bandb \<le> 6710886400 * Y ^ 2" using BC(5) L2 by linarith
  then have hh: "band_divider.hS S.bandL S.bandb \<le> 6710886400 * y4" by (rule pw) simp

  text \<open>The terms of \<open>Bc\<close>.\<close>
  have f1: "Suc (rr * 2 ^ rr) \<le> 5 * y4"
  proof -
    have a: "rr \<le> 1 * Y ^ 1" "2 ^ rr \<le> 4 * Y ^ 1" using rrY prr nY by simp_all
    have "rr * 2 ^ rr \<le> 4 * Y ^ 2" by (rule pmul[OF a]) simp_all
    then have "rr * 2 ^ rr \<le> 4 * y4" using pw[of _ 4 2] by simp
    then show ?thesis using y1 by linarith
  qed
  have f2: "2 ^ rkw \<le> 2 * y4" using p2 nN by linarith
  have f3: "length (rto True) \<le> y4" "length (rto False) \<le> y4" using len_to[of True] len_to[of False] nY Yy by linarith+
  have f5: "4 * (rvol + 1) * (rvol + 1) \<le> 16 * y4"
  proof -
    have a: "4 * (rvol + 1) \<le> 8 * Y ^ 1" "rvol + 1 \<le> 2 * Y ^ 1" using vY by simp_all
    have "4 * (rvol + 1) * (rvol + 1) \<le> 16 * Y ^ 2" by (rule pmul[OF a]) simp_all
    then show ?thesis using pw[of _ 16 2] by simp
  qed
  have f6: "Suc rN * (4 * R.bGs * Suc R.bNs) \<le> 171798757376 * y4"
  proof -
    have a1: "Suc rN \<le> 2 * Y ^ 1" using nY Y1 by simp
    have a2: "4 * R.bGs \<le> 32768 * Y ^ 1" using G by linarith
    have a3: "4 * R.bGs * Suc R.bNs \<le> 85899378688 * Y ^ 3" by (rule pmul[OF a2 NN]) simp_all
    show ?thesis unfolding y4_def by (rule pmul[OF a1 a3]) simp_all
  qed
  have hBc: "R.Bc \<le> 17592186044416 * y4" unfolding R.Bc_def using f1 f2 f3 f5 f6 NN0 SS HH hh nN y1 by linarith

  text \<open>The band budgets.\<close>
  have hAb: "R.Ab \<le> 144607769285099520 * y4"
  proof -
    have c1: "3 * 2 ^ 25 * S.volume \<le> (3 * 2 ^ 25 * 2) * Y ^ 1" using vS vY by simp
    have c2: "3 * 2 ^ 25 * S.volume * S.bandL ^ 2 \<le> 52776558133248 * Y ^ 3" by (rule pmul[OF c1 LL]) simp_all
    have c3: "3 * 2 ^ 25 * S.volume * S.bandL ^ 2 \<le> 52776558133248 * y4" by (rule pw[OF c2]) simp
    show ?thesis unfolding R.Ab_def using c3 by linarith
  qed
  have hTb: "R.Tb \<le> 2313724308561593100 * y4" unfolding R.Tb_def distrib_left using hAb nN f2 y1 by linarith

  text \<open>The scaling loop and the decoding.\<close>
  have sh: "R.sh \<le> rH" by simp
  have psh0: "2 ^ R.sh \<le> (2::nat) ^ rH" by (rule power_increasing[OF sh]) simp
  have psh: "2 ^ R.sh \<le> 4 * Y ^ 1" using psh0 p4 nY by simp
  have pW: "2 ^ bits rW \<le> 2 * Y ^ 1" using two_power_bits[OF Wp] WY by simp
  have J: "2 ^ R.Sb.J \<le> 8 * Y ^ 2"
  proof -
    show ?thesis unfolding power_add R.shE by (rule pmul[OF pW psh]) simp_all
  qed
  have J4: "2 ^ R.Sb.J \<le> 8 * y4" by (rule pw[OF J]) simp
  have wsh: "mag (weights C) * 2 ^ R.sh \<le> 4 * y4"
  proof -
    have a: "mag (weights C) \<le> 1 * Y ^ 1" using nY by simp
    have b: "mag (weights C) * 2 ^ R.sh \<le> 4 * Y ^ 2" by (rule pmul[OF a psh]) simp_all
    show ?thesis by (rule pw[OF b]) simp
  qed
  have QJ: "2 * rN * 2 ^ R.Sb.J \<le> 16 * y4"
  proof -
    have a: "2 * rN \<le> 2 * Y ^ 1" using nY by simp
    have b: "2 * rN * 2 ^ R.Sb.J \<le> 16 * Y ^ 3" by (rule pmul[OF a J]) simp_all
    show ?thesis by (rule pw[OF b]) simp
  qed
  have hBsc: "R.Bsc \<le> 2331316494607000000 * y4" unfolding R.Bsc_def using hBc hTb J4 nN wsh QJ y1 by linarith
  have Sd: "rN * (R.Sd + 2) \<le> 6 * y4"
  proof -
    have r: "mag rraw \<le> 1 * Y ^ 1" using raw_mag nY by simp
    have a: "2 ^ R.sh * mag rraw \<le> 4 * Y ^ 2" by (rule pmul[OF psh r]) simp_all
    have b: "R.Sd + 2 \<le> 6 * Y ^ 2" using a Y2 unfolding R.Sd_def by linarith
    have c: "rN \<le> 1 * Y ^ 1" using nY by simp
    have d: "rN * (R.Sd + 2) \<le> 6 * Y ^ 3" by (rule pmul[OF c b]) simp_all
    show ?thesis by (rule pw[OF d]) simp
  qed
  have stm: "mag (rst True) \<le> y4" using st_mag[of True] nY Yy by linarith
  have hBd: "R.Bd \<le> 100 * y4" unfolding R.Bd_def R.QJ_def using Sd QJ nN stm y1 by linarith
  have MT: "2 ^ rH \<le> 4 * y4" using p4 nN by linarith
  have hcore: "R.Bcore (2 ^ rH) \<le> ?M" unfolding R.Bcore_def R.QJ_def y4_def[symmetric] using hBsc hBd QJ MT nN y1 by linarith

  show "R.Bsc \<le> 2331316494607000000 * rY ^ 4" using hBsc unfolding y4_def Y_def .
  show "R.Bd \<le> 100 * rY ^ 4" using hBd unfolding y4_def Y_def .
  show "R.Bcore (2 ^ rH) \<le> 2 ^ 62 * rY ^ 4" using hcore unfolding Y_def e62 .
  have two: "2 * rN \<le> 2 * Y ^ 1" using nY by simp
  show "R.QJ \<le> 16 * rY ^ 3" unfolding R.QJ_def Y_def[symmetric]
    by (rule pmul[OF two J]) simp_all
  have rm: "mag rraw \<le> 1 * Y ^ 1" using raw_mag nY by simp
  show "R.Sd \<le> 4 * rY ^ 2" unfolding R.Sd_def Y_def[symmetric]
    by (rule pmul[OF psh rm]) simp_all
qed

end

lemmas [mikan_word_checks] =
  unbounded_compaction.rcore_compact_budgets



(* Source: FrontWork/Public_Core_Input_Bounds.thy *)


abbreviation "wpub_size n A \<equiv> n + length A + mag A + 2"
abbreviation "wpub_budget n A \<equiv> (2::nat)^62 * wpub_size n A ^ 4"


context unbounded_compaction
begin

lemma wpub_compact_input_sizes:
  "rN \<le> n" "length C \<le> length A" "rY \<le> wpub_size n A"
proof -
  let ?es = "erase_weights A"
  obtain seen ord where I: "dfs_inv ([],seen,ord)" by (rule dfs_final) blast
  have S: "set ns = set seen" using reached dfs_reachable(6)[OF I] by simp
  have view: "set ns \<subseteq> {..<n}" using I unfolding S dfs_inv_def prod.case by auto
  have "rN = card (set ns)" by (rule sym, rule distinct_card[OF ns(1)])
  also have "\<dots> \<le> card {..<n}" by (rule card_mono[OF _ view]) simp
  finally show N: "rN \<le> n" by simp
  let ?keys = "map (\<lambda>(u,v,w). (u,v)) (records ns)"
  let ?trans = "\<lambda>(u,v,w). (compact_id ns u,compact_id ns v)"
  let ?in = "map ?trans ?es"
  have subset: "set ?keys \<subseteq> set ?in"
  proof
    fix uv assume "uv \<in> set ?keys"
    then obtain i j w where rec: "(i,j,w) \<in> set (records ns)" "uv = (i,j)" by auto
    then obtain v where h: "i < length ns" "v \<in> set (heads (ns ! i))" "j = compact_id ns v"
      by (auto simp: record_iff)
    obtain a where A: "(ns ! i,v,a) \<in> set ?es" using h(2) unfolding head_iff by blast
    have "uv = ?trans (ns ! i,v,a)" unfolding rec(2) h(3) prod.case compact_id_nth[OF ns(1) h(1)] by (rule refl)
    then show "uv \<in> set ?in" using A by (simp only: set_map imageI)
  qed
  have "length C = length (records ns)" by (simp add: weighted_records_def)
  also have "\<dots> = card (set ?keys)" using distinct_card[OF record_keys[OF ns(1) reached]] by simp
  also have "\<dots> \<le> card (set ?in)" by (rule card_mono[OF _ subset]) simp
  also have "\<dots> \<le> length ?es" using card_length[of ?in] by simp
  finally show M: "length C \<le> length A" by (simp add: erase_weights_def)
  show "rY \<le> wpub_size n A" by (rule add_right_mono[OF add_mono[OF add_mono[OF N M] weights_mag]])
qed

end



(* Source: FrontWork/Public_Word_Envelope.thy *)
section \<open>Explicit word-width conditions for the public LLVM solver\<close>




text \<open>The counted magnitude theorem is quartic. We allow the LLVM
  Band premises to cube that envelope, including their additive slack.\<close>

definition wpub_wide :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "wpub_wide TY n A \<longleftrightarrow> (2::nat)^189 * wpub_size n A ^ 12 < max_snat LENGTH('l)"

lemma wpub_wide_from_bits:
  assumes W: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "wpub_wide TYPE('l) n A"
proof -
  let ?x = "wpub_size n A"
  let ?b = "bits ?x"
  have X: "?x < (2::nat)^?b" by (rule less_two_power_bits)
  have b: "?x ^ 12 < ((2::nat)^?b) ^ 12"
    by (rule power_strict_mono[OF X]) simp_all
  have "(2::nat)^189 * ?x ^ 12 < 2^189 * (2^?b)^12"
    by (rule mult_strict_left_mono[OF b]) simp
  also have "\<dots> = 2^(189+12*?b)"
    by (simp only: power_mult[symmetric] power_add[symmetric] mult.commute)
  also have "\<dots> \<le> max_snat LENGTH('l)"
    unfolding max_snat_def by (rule power_increasing) (use W in presburger, simp)
  finally show ?thesis unfolding wpub_wide_def .
qed

lemma wpub_budget_linear:
  "512 * wpub_size n A \<le> wpub_budget n A"
proof -
  let ?x = "wpub_size n A"
  have x: "1 \<le> ?x" by simp
  have X: "?x^1 \<le> ?x^4" by (rule power_increasing[OF _ x]) simp
  have Q: "?x \<le> ?x^4" using X by simp
  show ?thesis by (rule mult_le_mono[OF _ Q]) simp_all
qed

lemma wpub_budget_cube:
  assumes W: "wpub_wide TYPE('l::len2) n A"
  shows "(wpub_budget n A + 8) * (wpub_budget n A + 8) * (wpub_budget n A + 8) < max_snat LENGTH('l)"
proof -
  let ?x = "wpub_size n A"
  let ?B = "wpub_budget n A"
  have x1: "1 \<le> ?x" by simp
  have hx: "512*1 \<le> 512 * ?x" by (rule mult_le_mono2[OF x1])
  have "8 \<le> (512*1::nat)" by simp
  then have big: "8 \<le> ?B" by (rule le_trans[OF _ le_trans[OF hx wpub_budget_linear]])
  have D: "?B + 8 \<le> 2 * ?B" unfolding mult_2 by (rule add_left_mono[OF big])
  have "(?B+8) * (?B+8) * (?B+8) \<le> (2*?B)*(2*?B)*(2*?B)"
    by (intro mult_le_mono D)
  also have "\<dots> = (2 * ?B)^3" by (simp add: power3_eq_cube)
  also have "\<dots> = (2^63 * ?x^4)^3" by (simp only: mult.assoc[symmetric]) simp
  also have "\<dots> = (2::nat)^189 * ?x^12" by (simp only: power_mult_distrib power_mult[symmetric]) simp
  also have "\<dots> < max_snat LENGTH('l)" using W unfolding wpub_wide_def .
  finally show ?thesis .
qed

lemma wpub_wide_linear:
  assumes "wpub_wide TYPE('l::len2) n A"
  shows "wpub_budget n A < max_snat LENGTH('l)"
proof -
  have A: "b \<le> 6 * b + 5" for b :: nat by presburger
  show ?thesis by (rule le_less_trans[OF A shape_cube_fit(1)[OF wpub_budget_cube[OF assms]]])
qed

context unbounded_compaction
begin

lemma wpub_compact_init_width:
  assumes W: "wpub_budget n A < max_snat LENGTH('l::len2)"
  shows "2 * (length C + 2 * rN) + 1 < max_snat LENGTH('l)"
    "rW < max_snat LENGTH('l)" "band_levels (rN + 2 * length C) < max_snat LENGTH('l)"
proof -
  let ?x = "wpub_size n A"
  let ?D = "rN + 2 * length C"
  let ?M = "max_snat LENGTH('l)"
  note C = wpub_compact_input_sizes
  have L: "512 * ?x < ?M" by (rule le_less_trans[OF wpub_budget_linear W])
  have rows: "2 * (length C + 2 * rN) + 1 \<le> 4 * ?x" using C(1,2) by presburger
  have four: "4 * ?x \<le> 512 * ?x" by (rule mult_le_mono1) simp
  show "2 * (length C + 2 * rN) + 1 < ?M" by (rule le_less_trans[OF le_trans[OF rows four] L])
  have one: "?x \<le> 512 * ?x" using mult_le_mono1[of "1::nat" 512 ?x] by simp
  show "rW < ?M" by (rule le_less_trans[OF le_trans[OF rW_le le_trans[OF C(3) one]] L])
  have D: "Suc (bits ?D) \<le> 2 * ?x" using C(1,2) bits_le[of ?D] by presburger
  have "band_levels ?D \<le> 256 * Suc (bits ?D)" by (rule band_levels_le)
  also have "\<dots> \<le> 256 * (2 * ?x)" by (rule mult_le_mono2[OF D])
  also have "\<dots> = 512 * ?x" by (simp only: mult.assoc[symmetric])
  also have "\<dots> < ?M" by (rule L)
  finally show "band_levels ?D < ?M" .
qed

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

lemma wpub_compact_linear_budgets:
  "R.Bsc \<le> wpub_budget n A" "R.Bcore (2^rH) \<le> wpub_budget n A"
proof -
  have Y: "rY ^ 4 \<le> wpub_size n A ^ 4" by (rule power_mono[OF wpub_compact_input_sizes(3)]) simp
  have b: "2331316494607000000 \<le> (2::nat)^62" by simp
  show "R.Bsc \<le> wpub_budget n A"
    by (rule le_trans[OF rcore_compact_budgets(1) mult_le_mono[OF b Y]]; simp)
  show "R.Bcore (2^rH) \<le> wpub_budget n A"
    by (rule le_trans[OF rcore_compact_budgets(3) mult_le_mono2[OF Y]])
qed

lemma wpub_compact_scale_fit:
  assumes W: "wpub_wide TYPE('l::len2) n A"
  shows "R.Bsc \<le> wpub_budget n A"
    "(wpub_budget n A+8)*(wpub_budget n A+8)*(wpub_budget n A+8) < max_snat LENGTH('l)"
    "R.Bcore (2^rH) \<le> wpub_budget n A" "wpub_budget n A < max_snat LENGTH('l)"
  by (rule wpub_compact_linear_budgets(1), rule wpub_budget_cube[OF W],
      rule wpub_compact_linear_budgets(2), rule wpub_wide_linear[OF W])

end

lemmas [mikan_word_checks] =
  wpub_wide_from_bits wpub_budget_cube
  unbounded_compaction.wpub_compact_init_width unbounded_compaction.wpub_compact_scale_fit



(* Source: ScaleNative/Scale_Loop_Model.thy *)


type_synonym scale_loop_state = "nat \<times> int list option"

definition scale_loop_cond :: "scale_loop_state \<Rightarrow> bool" where
  "scale_loop_cond s \<longleftrightarrow> 0 < fst s \<and> snd s \<noteq> None"

context band_scaling_ram
begin

text \<open>The machine loop reuses the shift multiplier. Its while
  condition spends the counted tick that reconstructed this multiplier
  in each recursive round. One final test remains, charged to the
  surrounding result initialization pass.\<close>

definition scale_round_rest :: "nat \<Rightarrow> int list \<Rightarrow> int list option tick" where
  "scale_round_rest j q = do {
     _ \<leftarrow> step 1 ((2::int)^j);
     cs \<leftarrow> step (12 * length ef + 1) (costs (Sb.capped j ((!) q)));
     ok \<leftarrow> tall 1 (\<lambda>z. -2 \<le> z) cs;
     if \<not> ok then tret None else do {
       b \<leftarrow> band_call cs;
       (case fst b of NegCycle \<Rightarrow> tret None
          | Return ys \<Rightarrow> step (3 * N + 1) (Some (map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N]))) } }"

lemma rrun_round_rest:
  fixes j :: nat and q :: "int list"

  defines "p \<equiv> (do {
     _ \<leftarrow> step 1 ((2::int)^sh);
     res \<leftarrow> scale_round_rest j q;
     case res of None \<Rightarrow> tret None | Some x \<Rightarrow> rrun j x })"
  shows "tval (rrun (Suc j) q) = tval p" "ttime (rrun (Suc j) q) = ttime p"
  unfolding p_def
  by (simp only: rrun_Suc scale_round_rest_def tall_eq tick_simps capped_costs; simp add: costs_def split: mresult.split)+

definition scale_loop_step :: "scale_loop_state \<Rightarrow> scale_loop_state tick" where
  "scale_loop_step s = (case s of (j,q) \<Rightarrow> case q of
     None \<Rightarrow> tret (0,None)
     | Some u \<Rightarrow> tbind (scale_round_rest (j-1) u) (\<lambda>r. tret (j-1,r)))"

lemma scale_loop_run:
  "while_option scale_loop_cond (\<lambda>s. tval (scale_loop_step s)) (j,q) \<noteq> None"
proof (induction j arbitrary: q)
  case 0
  show ?case by (subst while_option_unfold) (simp add: scale_loop_cond_def)
next
  case (Suc j)
  show ?case
  proof (cases q)
    case None
    then show ?thesis by (subst while_option_unfold) (simp add: scale_loop_cond_def)
  next
    case (Some q')
    have Y: "scale_loop_cond (Suc j,Some q')" by (simp add: scale_loop_cond_def)
    have S: "tval (scale_loop_step (Suc j,Some q')) = (j,tval (scale_round_rest j q'))"
      by (simp add: scale_loop_step_def)
    show ?thesis unfolding Some
      apply (subst while_option_unfold)
      unfolding if_P[OF Y] S
      by (rule Suc.IH)
  qed
qed

lemma scale_loop_none:
  "tval (twhile 1 scale_loop_cond scale_loop_step (j,None)) = (j,None)"
  "ttime (twhile 1 scale_loop_cond scale_loop_step (j,None)) = 1"
  by (rule twhile_unfold(3,4)[OF scale_loop_run]; simp add: scale_loop_cond_def)+

lemma scale_loop_exact0:
  "snd (tval (twhile 1 scale_loop_cond scale_loop_step (j,Some q))) = tval (rrun j q) \<and>
   ttime (twhile 1 scale_loop_cond scale_loop_step (j,Some q)) = ttime (rrun j q) + 1"
proof (induction j arbitrary: q)
  case 0
  have n: "\<not> scale_loop_cond (0,Some q)" by (simp add: scale_loop_cond_def)
  show ?case unfolding twhile_unfold(3,4)[OF scale_loop_run n] rrun.simps(1) by simp
next
  case (Suc j)
  have Y: "scale_loop_cond (Suc j,Some q)" by (simp add: scale_loop_cond_def)
  let ?p = "scale_round_rest j q"
  have V: "tval (scale_loop_step (Suc j,Some q)) = (j,tval ?p)"
    by (simp add: scale_loop_step_def)
  have T: "ttime (scale_loop_step (Suc j,Some q)) = ttime ?p"
    by (simp add: scale_loop_step_def)
  note U = twhile_unfold(1,2)[OF scale_loop_run Y, where c=1]
  show ?case
    unfolding U V T rrun_round_rest
    by (cases "tval ?p"; simp only: tick_simps scale_loop_none option.case snd_conv
        Suc.IH[THEN conjunct1] Suc.IH[THEN conjunct2]; simp add: add.assoc)
qed

lemmas scale_loop_exact = scale_loop_exact0[THEN conjunct1] scale_loop_exact0[THEN conjunct2]

end



(* Source: ScaleNative/Scale_Loop_Control.thy *)


type_synonym 's wscale_loop_state = "nat \<times> bool \<times> 's"

definition wscale_loop_cond :: "'s wscale_loop_state \<Rightarrow> (bool,ecost) nrest" where
  "wscale_loop_cond s = (case s of (j,b,d) \<Rightarrow> doN {
    nz \<leftarrow> SPECc2 ''icmp_slt'' (<) (0::nat) j;
    SPECc2 ''and'' (\<and>) nz b })"

definition wscale_loop ::
  "('s wscale_loop_state \<Rightarrow> ('s wscale_loop_state,ecost) nrest)
    \<Rightarrow> 's wscale_loop_state \<Rightarrow> ('s wscale_loop_state,ecost) nrest" where
  "wscale_loop bodyfn = monadic_WHILEIT (\<lambda>_. True) wscale_loop_cond bodyfn"

definition wscale_loop_rel ::
  "(nat \<Rightarrow> int list \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> int list option \<Rightarrow> bool)
       \<Rightarrow> 's wscale_loop_state \<Rightarrow> scale_loop_state \<Rightarrow> bool" where
  "wscale_loop_rel I R t s \<longleftrightarrow> (case t of (j,b,d) \<Rightarrow> case s of (k,q) \<Rightarrow>
    j = k \<and> b = (q \<noteq> None) \<and> R d q \<and> (\<forall>u. q = Some u \<longrightarrow> I j u))"

definition Kscale_cond :: "(char list,nat) acost" where
  "Kscale_cond = cost ''icmp_slt'' 1 + cost ''and'' 1"

lemma wscale_loop_cond_spec:
  assumes R: "wscale_loop_rel I A t s"
  shows "wscale_loop_cond t \<le> SPECT
    [scale_loop_cond s \<mapsto> lift_acost Kscale_cond]"
proof -
  obtain i a x j q where D: "t = (i,a,x)" "s = (j,q)" by (cases t; cases s) auto
  from R D have E: "i = j" "a = (q \<noteq> None)" by (simp_all add: wscale_loop_rel_def)
  show ?thesis unfolding D E wscale_loop_cond_def scale_loop_cond_def prod.case
    fst_conv snd_conv Kscale_cond_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    by (auto intro!: emb_leI simp: lift_acost_propagate lift_acost_cost one_enat_def)
qed

context band_scaling_ram
begin

lemma wscale_loop_program_spec:
  assumes R: "wscale_loop_rel I A t (j,Some q)"
    and body: "\<And>u s. wscale_loop_rel I A u s \<Longrightarrow> scale_loop_cond s
          \<Longrightarrow> simr (wscale_loop_rel I A) K (scale_loop_step s) (bodyfn u)"
    and cost: "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m K"
  shows "wscale_loop bodyfn t \<le> SPECT
    (emb (\<lambda>(k,b,x). b=(tval (rrun j q) \<noteq> None) \<and> A x (tval (rrun j q)))
       (lift_acost ((ttime (rrun j q) + 1) *m K)))"
proof -
  let ?t = "twhile 1 scale_loop_cond scale_loop_step (j,Some q)"
  have L: "simr (wscale_loop_rel I A) K ?t (wscale_loop bodyfn t)"
    unfolding wscale_loop_def
    by (rule twhile_simrel[OF scale_loop_run R wscale_loop_cond_spec body cost])
  show ?thesis
  proof (rule spec_postK[OF L[unfolded simr_def scale_loop_exact(2)]])
    fix v assume V: "wscale_loop_rel I A v (tval ?t)"
    obtain k b x where D: "v = (k,b,x)" by (cases v) auto
    obtain j' z where F: "tval ?t = (j',z)" by (cases "tval ?t")
    have E: "z = tval (rrun j q)" using scale_loop_exact(1)[of j q] unfolding F snd_conv .
    show "(case v of (k,b,x) \<Rightarrow> b = (tval (rrun j q) \<noteq> None) \<and> A x (tval (rrun j q)))"
      using V unfolding D F wscale_loop_rel_def prod.case E by blast
  qed
qed

end



(* Source: ScaleNative/Scale_Run_Spec.thy *)


lemma wscale_run_eq:
  "wscale_run TY fixed input = wscale_loop (wscale_round_machine TY fixed input)"
  unfolding wscale_run_def wscale_loop_def wscale_loop_cond_def by (rule refl)

context band_scaling_ram
begin

lemma wscale_run_spec:
  assumes R: "wscale_loop_rel I A t (j,Some q)"
    and body: "\<And>u s. wscale_loop_rel I A u s \<Longrightarrow> scale_loop_cond s
          \<Longrightarrow> simr (wscale_loop_rel I A) K (scale_loop_step s)
                (wscale_round_machine TYPE('l::len2) fixed input u)"
    and cost: "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m K"
  shows "wscale_run TYPE('l) fixed input t \<le> SPECT
    (emb (\<lambda>(k,b,x). b=(tval (rrun j q) \<noteq> None) \<and> A x (tval (rrun j q)))
       (lift_acost ((ttime (rrun j q) + 1) *m K)))"
  unfolding wscale_run_eq by (rule wscale_loop_program_spec[OF R body cost])

lemmas wscale_run_llvm = llvm_costed_refinement[
  OF wscale_run_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wscale_run_spec]

end

lemmas [mikan_word_checks] =
  wscale_run_eq band_scaling_ram.wscale_run_llvm



(* Source: ScaleNative/Scale_Release.thy *)
section \<open>Time and ownership of Scale scratch release\<close>


abbreviation "wscale_full n a \<equiv> (length a = n \<and> None \<notin> set a)"

definition wscale_release_shape :: "nat \<Rightarrow> nat \<Rightarrow> wb_workspace \<Rightarrow> bool" where
  "wscale_release_shape N cap W \<longleftrightarrow> (case W of
    (cfg,(ua,wa,pa,qa,bk,lab,seen,(qb,hk,hv,hn),epoch),(mb,ix,mm,sq)) \<Rightarrow>
      wscale_full N bk \<and> wscale_full N mm \<and> wscale_full cap qb)"

lemma wscale_clear_at_spec:
  assumes i: "i < length rows" "rows ! i \<noteq> None"
    and D: "\<And>x. dropf x = RETURNT ()"
  shows "wscale_clear_at dropf i rows \<le> SPECT
     (emb (\<lambda>x. x = rows[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wscale_clear_at_def
  by (rule spec_bind[OF extract_spec[OF i], where C=0, simplified]) (simp add: D ret_spec)

lemma wscale_clear_spec:
  assumes R: "wscale_full n rows" and n: "n < max_snat LENGTH('l::len2)"
    and D: "\<And>x. dropf x = RETURNT ()"
  shows "wscale_clear TYPE('l) dropf n rows \<le> SPECT
    (emb (\<lambda>x. x = ()) (lift_acost ((n+1) *m Kdown_free)))"
proof -
  let ?I = "\<lambda>i r. r = replicate i None @ drop i rows"
  let ?K = Kdown_free
  have F: "wfor TYPE('l) 0 n (wscale_clear_at dropf) rows \<le> SPECT
    (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I 0 rows" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m ?K"
      unfolding Kdown_free_def costmult_one by (rule acost_le_add_right_trans[OF acost_le_refl])
    show "for_exit_cost \<le> ?K" unfolding Kdown_free_def by (rule acost_le_add_left)
  next
    fix i a assume i: "0 \<le> i" "i < n" and a: "?I i a"
    have j: "i < length rows" using i R by simp
    have occupied: "rows ! i \<in> set rows" by (rule nth_mem[OF j])
    have empty_slot: "None \<notin> set rows" using R by simp
    have good: "rows ! i \<noteq> None"
    proof (rule notI)
      assume E: "rows ! i = None"
      have "None \<in> set rows" by (rule occupied[unfolded E])
      then show False by (rule notE[OF empty_slot])
    qed
    note E = rnone_step[OF j]
    have b: "i < length a" "a ! i \<noteq> None" using a E j good by simp_all
    show "wscale_clear_at dropf i a \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wscale_clear_at_spec[OF b D]]) (simp only: a E)
  qed
  have E: "set (replicate n None @ drop n rows) \<subseteq> {None}" using R by (simp add: set_replicate_conv_if)
  have G: "wfor TYPE('l) 0 n (wscale_clear_at dropf) rows \<le> SPECT
    (emb (?I n) (lift_acost ((n+1) *m ?K)))"
    using F by (simp add: sum_list_triv)
  have H: "wscale_clear TYPE('l) dropf n rows \<le> SPECT
    (emb (\<lambda>x. x = ()) (lift_acost (((n+1)+0) *m ?K)))"
    unfolding wscale_clear_def
    apply (rule spec_bindK[OF G], hypsubst)
    by (rule oarray_free_K[OF E])
  show ?thesis by (rule H[unfolded add_0_right])
qed

definition Kscale_release :: "(char list,nat) acost" where
  "Kscale_release = Kscale_ws + Kdown_free"

lemma Kscale_release_parts:
  "Kscale_ws \<le> Kscale_release" "Kdown_free \<le> Kscale_release"
  unfolding Kscale_release_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_release: "wfR2 Kscale_release"
  unfolding Kscale_release_def by (simp add: wfR2_Kscale_ws wfR2_Kdown_free)

lemma wscale_release_spec:
  assumes cfg: "fst W = (gr,revgr,tbl,(r,L,b,N),defs)"
    and F: "N < max_snat LENGTH('l::len2)" "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
      "Suc (k * 2^r) < max_snat LENGTH('l)"
    and shape: "wscale_release_shape N (Suc (k * 2^r)) W"
  shows "wscale_release TYPE('l) k W \<le> SPECT
    (emb (\<lambda>r. r = fst W) (lift_acost ((2 * N + Suc (k * 2^r) + 6) *m Kscale_release)))"
proof -
  let ?K = Kscale_release
  let ?cap = "Suc (k * 2^r)"
  obtain ua wa pa qa bk lab seen qb hk hv hn ep mb ix mm sq
    where X: "W = ((gr,revgr,tbl,(r,L,b,N),defs),
      (ua,wa,pa,qa,bk,lab,seen,(qb,hk,hv,hn),ep), (mb,ix,mm,sq))" using cfg
    by (cases W) auto
  have C: "wscale_capacity TYPE('l) k r \<le> SPECT (emb (\<lambda>x. x = ?cap) (lift_acost (3 *m ?K)))"
    by (rule spec_weaken[OF wscale_capacity_spec[OF F(2-4)] costmult_mono_right[OF Kscale_release_parts(1)]])
  have Y: "wscale_full N bk" "wscale_full N mm" "wscale_full ?cap qb"
    using shape unfolding X wscale_release_shape_def prod.case by simp_all
  have A: "wscale_clear_vs TYPE('l) N a \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost ((N+1) *m ?K)))"
    if a: "wscale_full N a" for a
    unfolding wscale_clear_vs_def
    by (rule spec_weaken[OF wscale_clear_spec[OF a F(1) vforget_ret_flat]
      costmult_mono_right[OF Kscale_release_parts(2)]])
  have B: "wscale_clear_pairs TYPE('l) ?cap qb \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost ((?cap+1) *m ?K)))"
    unfolding wscale_clear_pairs_def
    by (rule spec_weaken[OF wscale_clear_spec[OF Y(3) F(4) wforget_ret]
      costmult_mono_right[OF Kscale_release_parts(2)]])
  have T: "wscale_release TYPE('l) k W \<le> SPECT
    (emb (\<lambda>r. r = fst W) (lift_acost ((3+((N+1)+((N+1)+((?cap+1)+0)))) *m ?K)))"
    unfolding X wscale_release_def prod.case fst_conv
    apply (rule spec_bindK[OF C], hypsubst)
    apply (rule spec_bindK[OF A[OF Y(1)]])
    apply (rule spec_bindK[OF A[OF Y(2)]])
    apply (rule spec_bindK[OF B])
    unfolding mop_free_def nres_bind_left_identity
    by (rule spec_retK, rule refl)
  have E: "3+((N+1)+((N+1)+((c+1)+0))) = 2 * N + c + 6" for c :: nat by arith
  show ?thesis by (rule T[unfolded E])
qed

context band_word_ram
begin

lemma wbws_rel_release_shape:
  assumes ok: "bws_ok P" and R: "wbws_rel K cfg P W"
  shows "wscale_release_shape N (Suc RK.K) W"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  obtain ua wa pa qa bk ws mb ix mm sq where P: "P = ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    by (cases P) auto
  obtain wm where M: "W = (cfg,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)" "wsr K wm ws"
    by (rule wbws_view[OF R[unfolded P]]) blast
  obtain lab seen l rows hp ep where S: "ws = (lab,seen,(l,rows,hp),ep)" by (cases ws) auto
  obtain la' se' qb hk hv hn ep' where U: "wm = (la',se',(qb,hk,hv,hn),ep')" by (cases wm) auto
  have ws: "R0.ws_ok ws" and n: "length bk = N" "length mm = N"
    using ok unfolding P bws_ok_def prod.case R0.rws_ok_def emptied_def by simp_all
  have K: "length rows = Suc RK.K"
    using ws unfolding S R0.ws_ok_def prod.case RK.rq_inv_def RK.bk_ok_def by simp
  have Q: "qb = map (Some \<circ> rev) rows" using M(2) unfolding U S wsr_def brel_def prod.case by simp
  show ?thesis unfolding wscale_release_shape_def M(1) U Q prod.case using n K by (auto simp: comp_def)
qed

lemma wscale_release_simr:
  assumes cfg: "fst W = wb_config_of"
    and N: "N < max_snat LENGTH('l::len2)" and C: "Suc RK.K < max_snat LENGTH('l)"
    and S: "wscale_release_shape N (Suc RK.K) W"
  shows "simr (\<lambda>x _. x = wb_config_of) Kscale_release bws_init (wscale_release TYPE('l) k W)"
proof -
  obtain gr rg tb d where E: "wb_config_of = (gr,rg,tb,(r,bL,bb,N),d)"
    unfolding wb_config_of_def Let_def by (metis)
  have F: "fst W = (gr,rg,tb,(r,bL,bb,N),d)" unfolding cfg E by (rule refl)
  have R: "wscale_release TYPE('l) k W \<le> SPECT
    (emb (\<lambda>x. x = fst W) (lift_acost ((2 * N + Suc RK.K + 6) *m Kscale_release)))"
    by (rule wscale_release_spec[OF F N wscale_radix_fit[OF C] C S])
  have L: "2 * n + Suc q + 6 \<le> 13 * n + q + 12" for n q :: nat
    unfolding Suc_eq_plus1 by arith
  show ?thesis unfolding simr_def bws_init(2)
    by (rule spec_moreK[OF R[unfolded cfg] L])
qed

lemmas wscale_release_llvm = llvm_costed_refinement[
  OF wscale_release_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_release_simr[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  wscale_release_spec wfR2_Kscale_release
  band_word_ram.wbws_rel_release_shape band_word_ram.wscale_release_llvm



(* Source: ScaleNative/Scale_Release_Band.thy *)
section \<open>Maintaining the three scratch-table ownership shapes through Band failures\<close>


definition wbws_fail_full :: "nat \<Rightarrow> nat \<Rightarrow> wb_config \<Rightarrow> wb_workspace \<Rightarrow> bool" where
  "wbws_fail_full n cap cfg w \<longleftrightarrow> wbws_fail cfg w \<and> wscale_release_shape n cap w"

definition wb_exec_rel_full where
  "wb_exec_rel_full n cap K cfg m p \<longleftrightarrow> (case (m,p) of ((ok,ls,W),(s,S)) \<Rightarrow>
    mround_result (ok,ls) = s \<and> (if ok then wbws_rel K cfg S W else wbws_fail_full n cap cfg W))"

definition wb_band_rel_full where
  "wb_band_rel_full n cap K cfg vs m p \<longleftrightarrow> fst m = vs \<and> wb_exec_rel_full n cap K cfg (snd m) p"

lemma wb_exec_rel_full_old:
  "wb_exec_rel_full n cap K cfg m p \<Longrightarrow> wb_exec_rel K cfg m p"
  unfolding wb_exec_rel_full_def wb_exec_rel_def
  by (auto simp: wbws_fail_full_def split: prod.splits if_splits)

lemma wbex_finish_bad_exact_full:
  assumes I: "wbws_fail_full n0 cap cfg w"
    and n: "length outs < max_snat LENGTH('l::len2)"
  shows "wbex_finish TYPE('l) Ps np (nk,length outs,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full n0 cap K cfg r (NegCycle,W))
      (lift_acost ((length outs + 3) *m Kbfinish)))"
proof -
  obtain gr rgr tb sc defs xw mw where w: "w = ((gr,rgr,tb,sc,defs),xw,mw)" by (cases w) auto
  have g: "(gr,rgr,tb,sc,defs) = cfg" using I unfolding w by (simp add: wbws_fail_full_def wbws_fail_def)
  have U: "wscale_release_shape n0 cap (cfg,xw,mw)" using I unfolding w g wbws_fail_full_def by blast
  let ?m = "length outs"
  let ?a = "?m + 1"
  let ?C = Kbfinish
  have D: "wouter_drop TYPE('l) ?m (wb_outer_raw outs) \<le> SPECT (emb (\<lambda>r. r = ?m) (lift_acost (?a *m ?C)))"
  proof -
    have l: "?m = length (map (\<lambda>z. (wbout_tag (fst z), snd z)) outs)" by simp
    note drop = wouter_drop_spec[OF l n]
    show ?thesis using spec_weaken[OF drop costmult_mono_right[OF Kbfinish_parts(3)]] by (simp add: map_map comp_def)
  qed
  have A: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m ?C)))"
    using spec_oneK[OF wmsetup_labels_spec[where n=0] Kbfinish_parts(4)] by simp
  let ?E = "\<lambda>r. wb_exec_rel_full n0 cap K cfg r (NegCycle,W)"
  have V: "wbex_finish TYPE('l) Ps np (nk,?m,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb ?E (lift_acost (((?a + (0+(1+0))) + 1) *m ?C)))"
    unfolding w wbex_finish_def prod.case
    apply (rule mif_K[OF _ _ Kbfinish_parts(5)], simp)
    apply (rule spec_bindK[OF D])
    apply (rule spec_bindK[OF oarray_free_K], simp)
    apply (rule spec_bindK[OF A], hypsubst)
    by (rule spec_retK[where n=0]) (simp add: wb_exec_rel_full_def wb_exec_rel_def wbws_fail_full_def wbws_fail_def mround_result_def g U)
  show ?thesis by (rule spec_moreK[OF V]) presburger
qed

lemma wbex_finish_bad_full:
  assumes I: "wbws_fail_full n0 cap cfg w"
    and n: "length outs < max_snat LENGTH('l::len2)" "length outs \<le> 2 * nk + 1"
  shows "wbex_finish TYPE('l) Ps np (nk,length outs,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full n0 cap K cfg r (NegCycle,W))
      (lift_acost ((4 * (nk+1)) *m Kbfinish)))"
  by (rule spec_moreK[OF wbex_finish_bad_exact_full[OF I n(1)]]) (use n(2) in presburger)

context band_word_ram
begin

theorem wbex_finish_good_full:
  assumes cfg: "fst cfg = (st True,to True,eid True,cst)"
    and Ps: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    and os: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
       (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    and rs: "length rs = length ks"
      "\<forall>i<length ks. \<exists>ys. rs ! i = Return ys \<and>
         valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    and W: "bws_ok W" and R: "wbws_rel K cfg W xm"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
      "length outs < max_snat LENGTH('l)"
    and budget: "tok B W (ttime (rinner Ps ks bi outs bo rs W))"
  shows "wbex_finish TYPE('l) Ps (length Ps) (length ks,length outs,bi,bo)
       (True,cp_children_of (wbsk_children ks rs),wb_outer_raw outs) xm \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval (rinner Ps ks bi outs bo rs W)))
      (lift_acost ((4 * ttime (rinner Ps ks bi outs bo rs W)) *m Kbfinish)))"
proof -
  obtain ua wa pa qa bk ws mb ix mm sq where wd: "W = ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    by (cases W) auto
  obtain wm where xm: "xm = (cfg,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)"
    and wm: "wsr K wm ws" using wbws_view[OF R[unfolded wd]] by blast
  obtain gr rgr tb sc defs where cd: "cfg = (gr,rgr,tb,sc,defs)" by (cases cfg) auto
  have gr: "gr = (st True,to True,eid True,cst)" using cfg by (simp add: cd)
  let ?C = Kbfinish
  let ?T = "rinner Ps ks bi outs bo rs W"
  let ?u = "ttime (tmark_none True outs mb)"
  let ?t = "ttime ?T"
  let ?srcs = "wbsk_children ks rs"
  let ?wr = "(ua,wa,pa,qa,map Some bk,wm)"
  let ?R = "\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval ?T)"
  have rows: "length (snd z) < max_snat LENGTH('l)" if z: "z \<in> set outs" for z
  proof -
    have sub: "set (snd z) \<subseteq> {..<N}" using z os Ps(2) by blast
    have sort: "sorted_wrt (<) (snd z)" using z os by blast
    have dis: "distinct (snd z)" using sort by (simp add: strict_sorted_iff)
    have "length (snd z) = card (set (snd z))" using distinct_card[OF dis] by simp
    also have "\<dots> \<le> card {..<N}" by (rule card_mono[OF finite_lessThan sub])
    finally have "length (snd z) \<le> N" by simp
    then show ?thesis using fit(1,3) by linarith
  qed
  note F = spec_weaken[OF wflat_outer_simr[OF fit(4) rows, of True mb, unfolded simr_def]
    costmult_mono_right[OF Kbfinish_parts(1)]]
  have srcs: "?srcs = zip (map fst ks) (map ret_of rs)" by (rule wbsk_children_def)
  note S = spec_weaken[OF wb_inner_call_simr[OF Ps ks os rs srcs W[unfolded wd] fit(1-3) budget[unfolded wd],
    unfolded simr_def, folded wd] costmult_mono_right[OF Kbfinish_parts(2)]]
  have price: "1 \<le> ?u" "?u \<le> ?t"
    unfolding wd rinner_flat prod.case tmark_none_eq tick_simps by (presburger, presburger)
  have Wgood: "bws_ok (snd (tval ?T))" by (rule rinner_spec(2)[OF Ps ks os rs W])
  have post: "?R (ok,ls,(cfg,?wr,mw))"
    if good: "wb_router_result (ua,wa,pa,qa,bk,ws) (ok,ls,mw) (tval ?T)" for ok ls mw
  proof -
    have full: "wbws_rel K cfg (snd (tval ?T)) (cfg,?wr,mw)"
      using good wm by (cases mw; cases "tval ?T") (auto simp: wb_router_result_def wbws_rel_def split: prod.splits)
    have shape: "wscale_release_shape N (Suc RK.K) (cfg,?wr,mw)"
      by (rule wbws_rel_release_shape[OF Wgood full])
    show ?thesis using good full shape by (cases mw; cases "tval ?T")
      (auto simp: wb_router_result_def wb_exec_rel_full_def wbws_fail_full_def wbws_fail_def split: prod.splits)
  qed
  have V: "wbex_finish TYPE('l) Ps (length Ps) (length ks,length outs,bi,bo)
       (True,cp_children_of ?srcs,wb_outer_raw outs) xm \<le>
    SPECT (emb ?R (lift_acost (((?u+(?t+0))+1) *m ?C)))"
    unfolding xm wbex_finish_def cd prod.case gr
    apply (rule mif_K[OF _ _ Kbfinish_parts(5)])
     apply (rule spec_bindK[OF F], assumption)
     apply (hypsubst; simp only: prod.case)
     apply (rule spec_bindK[OF S])
    subgoal premises prems for unused y
    proof -
      obtain ok ls mw where y: "y = (ok,ls,mw)" by (cases y) auto
      show ?thesis unfolding y prod.case
        apply (rule spec_retK[where n=0])
        apply (rule post[unfolded cd gr])
        by (rule prems(2)[unfolded y])
    qed
    by simp
  show ?thesis by (rule spec_moreK[OF V]) (use price in presburger)
qed

lemma wb_execute_spec_full:
  assumes f: "0 < f" and C: "wfR2 C"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and Q0: "wbws_rel K cfg W m"
    and H: "wbsk_weighted (\<lambda>_. wbws_rel K cfg) (\<lambda>_. wbws_fail_full N (Suc RK.K) cfg)
      (rband f) H (\<lambda>i. wb_child_clock f ks W i *m C) ks W"
    and P: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set os. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
       (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and counts: "length ks < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)" "length os \<le> 2 * length ks + 1"
    and a: "a = tval (rsolve_kids (rband f) ks W)"
    and ready: "NegCycle \<notin> set (fst a) \<Longrightarrow> bws_ok (snd a)"
      "NegCycle \<notin> set (fst a) \<Longrightarrow> \<forall>i<length ks. \<exists>ys. fst a ! i = Return ys \<and>
         valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
      "NegCycle \<notin> set (fst a) \<Longrightarrow> tok B (snd a) (ttime (rinner Ps ks bi os bo (fst a) (snd a)))"
    and E: "E = rexec (rband f) (RNode Ps ks t bi os wd bo) W"
  shows "wb_execute TYPE('l) H Ps (length Ps)
       (length ks,length os,map Some ks,t,bi,wb_outer_raw os,wd,bo) m \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval E))
      (lift_acost (wb_child_clocks f ks W *m C + (ttime E - wb_child_clocks f ks W) *m Kbexec)))"
proof -
  let ?n = "length ks"
  let ?neg = "NegCycle \<in> set (fst a)"
  let ?inner = "rinner Ps ks bi os bo (fst a) (snd a)"
  let ?cc = "wb_child_clocks f ks W"
  let ?l = "sum_list (map (length \<circ> fst) ks)"
  let ?z = "if ?neg then 0 else ttime ?inner"
  let ?rest = "?l + 2 * ?n + 1 + ?z"
  let ?F = "if ?neg then ?n+1 else ttime ?inner"
  let ?out = "\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval E)"
  have V: "tval E = (if ?neg then (NegCycle,snd a) else tval ?inner)"
    unfolding E a by (rule rexec_counted_split(1))
  have tE: "ttime E = ?cc + ?rest"
  proof -
    note Split = rexec_counted_split(2)[where solve="rband f" and ks=ks and W=W and
      Ps=Ps and t=t and bi=bi and outs=os and wd=wd and bo=bo]
    note Net = wb_child_net_sum[OF f, where ks=ks and W=W]
    show ?thesis unfolding E a Split Net[symmetric] by (simp add: algebra_simps mult_2)
  qed
  have Vfit: "length (fst k) < max_snat LENGTH('l)" if "k \<in> set ks" for k
  proof -
    have d: "distinct (fst k)" and p: "set (fst k) \<subseteq> {..<N}" using ks P(2) that
      by (auto simp: strict_sorted_iff)
    have "length (fst k) \<le> N" using card_mono[OF _ p] distinct_card[OF d] by simp
    then show ?thesis using fit by linarith
  qed

  have A: "wflat_children TYPE('l) ?n (map Some ks) \<le> SPECT
    (emb (\<lambda>r. r = (?n,wbsolve_rows ks)) (lift_acost ((?l+?n+1) *m Kflat_all)))"
    using wflat_children_spec[OF counts(1) Vfit] by (simp add: wflat_kid_of_def comp_def)
  let ?Q = "\<lambda>_ . wbws_rel K cfg"
  let ?G = "\<lambda>_ . wbws_fail_full N (Suc RK.K) cfg"
  let ?cr = "wbsk_auth_result ?Q ?G (rband f) ks W"
  let ?ci = "\<lambda>i. wb_child_clock f ks W i *m C"
  have WF: "wfR2 (?ci i)" for i by (rule wfR2_costmult[OF C])
  have I0: "?Q 0 W m" by (rule Q0)
  note WB = wbsolve_kids_weighted[where Q="?Q" and F="?G" and solve="rband f" and H=H and cost_at="?ci",
    OF refl counts(1) WF I0 H]
  have B: "wbsolve_kids TYPE('l) H ?n (wbsolve_rows ks) m \<le> SPECT
    (emb ?cr (lift_acost (?cc *m C + (8*?n+5) *m Kbsolve)))"
    using WB by (simp only: sum_list_costmult)
  have Finish: "wbex_finish TYPE('l) Ps (length Ps) (?n,length os,bi,bo) (ok,cs,wb_outer_raw os) w
     \<le> SPECT (emb ?out (lift_acost ((4*?F) *m Kbfinish)))"
    if q: "?cr (ok,cs,w)" for ok cs w
  proof (cases ok)
    case True
    have rr: "\<not> ?neg \<and> cs = cp_children_of (wbsk_children ks (fst a)) \<and> wbws_rel K cfg (snd a) w"
      using q True unfolding wbsk_auth_result_def prod.case Let_def a[symmetric] by simp
    have r: "\<not> ?neg" "cs = cp_children_of (wbsk_children ks (fst a))" "wbws_rel K cfg (snd a) w"
      using rr by blast+
    have len: "length (fst a) = length ks" unfolding a by (rule rsolve_kids_len)
    note F = wbex_finish_good_full[where bi=bi and bo=bo, OF cfg P ks outs len ready(2)[OF r(1)] ready(1)[OF r(1)]
      r(3) fit counts(2) ready(3)[OF r(1)]]
    show ?thesis using F by (simp only: True r(2) V if_not_P[OF r(1)])
  next
    case False
    have r: "?neg" "cs = []" "wbws_fail_full N (Suc RK.K) cfg w"
      using q False unfolding wbsk_auth_result_def prod.case Let_def a[symmetric] by auto
    note F = wbex_finish_bad_full[where K=K and W="snd a" and Ps=Ps and np="length Ps"
      and bi=bi and bo=bo, OF r(3) counts(2,3)]
    show ?thesis using F by (simp only: False r(2) V if_P[OF r(1)])
  qed
  have alg: "wb_execute TYPE('l) H Ps (length Ps)
       (?n,length os,map Some ks,t,bi,wb_outer_raw os,wd,bo) m \<le> SPECT (emb ?out
       (lift_acost ((?l+?n+1) *m Kflat_all + ((?cc *m C + (8*?n+5) *m Kbsolve) +
        (4*?F) *m Kbfinish))))"
    unfolding wb_execute_def prod.case
    apply (rule spec_bind[OF A], hypsubst, simp only: prod.case)
    apply (rule spec_bind[OF B], simp only: split_paired_all prod.case)
    by (rule Finish; assumption)
  have d: "ttime E - ?cc = ?rest" unfolding tE by simp
  have FF: "?F \<le> ?rest" by (cases ?neg) (simp_all add: algebra_simps)
  have Rest: "?l+2*?n+1 \<le> ?rest" by simp
  have L1: "?l+?n+1 \<le> ?rest" by (rule order_trans[OF _ Rest]) (simp add: mult_2)
  have Small: "8 * ?n + 5 \<le> (2 * ?n + 1) * 8" by presburger
  have More: "2 * ?n + 1 \<le> ?rest" by (rule order_trans[OF _ Rest]) simp
  have L2: "8*?n+5 \<le> ?rest * 8" by (rule order_trans[OF Small mult_le_mono1[OF More]])
  have L3: "4*?F \<le> ?rest * 4" using mult_le_mono1[OF FF, of 4] by (simp only: mult.commute[of 4 ?F])
  have D: "(?l+?n+1) *m Kflat_all + ((8*?n+5) *m Kbsolve + (4*?F) *m Kbfinish)
      \<le> ?rest *m Kbexec"
    unfolding Kbexec_def costmult_add_distrib costmult_assoc
    by (intro acost_add_mono_nat costmult_mono_left L1 L2 L3)
  have D': "(?l+?n+1) *m Kflat_all + ((?cc *m C + (8*?n+5) *m Kbsolve) + (4*?F) *m Kbfinish)
      \<le> ?cc *m C + ?rest *m Kbexec"
    using acost_add_mono_nat[OF acost_le_refl D, of "?cc *m C"] by (simp add: add_ac)
  show ?thesis unfolding d by (rule spec_weaken[OF alg D'])
qed

lemmas wb_execute_llvm =
  llvm_costed_refinement[OF wb_execute_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF _ wb_execute_spec_full]

lemma wb_band_expanded_full:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and C: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and Pw: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> inc" "call_inv edges c (set vs) inc"
       "sum ((!) masses) (set vs) + inc < Suc f"
    and W: "bws_ok ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)" "bm B ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    and T: "tok B ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)
       (ttime (rband (Suc f) vs inc ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)))"
    and R: "wsr RK.K wm ws"
    and HX: "tval (rbex_head vs inc mb ix) = ((potential_ops.GMore,d,ddScale),mb',ix')"
    and Ec: "E = rbex_exec f vs d ddScale (ua,wa,pa,qa,bk,ws) mb' ix' mm sq"
    and Tc: "wfR2 C0" "Kbexec \<le> C0"
    and IH: "\<And>Ks e W x. sorted_wrt (<) Ks \<Longrightarrow> set Ks \<subseteq> V \<Longrightarrow> 1 \<le> e \<Longrightarrow>
      call_inv edges c (set Ks) e \<Longrightarrow> sum ((!) masses) (set Ks) + e < f \<Longrightarrow>
      bws_ok W \<Longrightarrow> bm B W \<Longrightarrow> tok B W (ttime (rband f Ks e W)) \<Longrightarrow>
      wbws_rel RK.K wb_config_of W x \<Longrightarrow>
      rec (Ks,length Ks,e,x) \<le> SPECT (emb
          (\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of Ks r (tval (rband f Ks e W)))
          (lift_acost ((ttime (rband f Ks e W) - length Ks) *m C0)))"
  shows "(doN {
     (node,xw') \<leftarrow> wbshape_run TYPE('l) wb_config_of vs (length vs) d ddScale (ua,wa,pa,qa,map Some bk,wm);
     (ok,ls,W') \<leftarrow> wb_execute TYPE('l) (wbb_call rec) vs (length vs) node (wb_config_of,xw',mb',ix',wmarked mm,sq);
     RETURN (vs,ok,ls,W') }) \<le>
     SPECT (emb (\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval E))
      (lift_acost (ttime (rbex_shape vs d ddScale (ua,wa,pa,qa,bk,ws)) *m Kwbshape + ttime E *m C0)))"
proof -
  let ?xw = "(ua,wa,pa,qa,bk,ws)"
  let ?s = "rbex_shape vs d ddScale ?xw"
  let ?sol = "rband f"
  let ?E = "\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval E)"
  note D = rband_expand_shape_ready[OF HX Pw(1,2) W C T]
  interpret Rd: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF D(4,5)])
  note SH = wbshape_run_simr[OF D(4,5) Pw(2,1) D(9) R D(10)[unfolded snd_conv] C wd bt ml
    D(12)[unfolded snd_conv D(6)]]
  have S: "wbshape_run TYPE('l) wb_config_of vs (length vs) d ddScale (ua,wa,pa,qa,map Some bk,wm) \<le> SPECT
        (emb (\<lambda>r. band_ram.shrel_full_sized RK.K vs r (tval ?s)) (lift_acost (ttime ?s *m Kwbshape)))"
    using SH unfolding simr_def D(6) .
  obtain nd xw where pair: "tval ?s = (nd,xw)" by (cases "tval ?s") blast
  obtain Ps ks t bi os dp bo where node: "nd = RNode Ps ks t bi os dp bo" by (cases nd) blast
  obtain va vb pa' qa' bk' ws' where ws: "xw = (va,vb,pa',qa',bk',ws')"
    by (cases xw rule: prod_cases6) blast
  note L = pair[unfolded node ws]
  let ?x1 = "(va,vb,pa',qa',bk',ws')"
  let ?W1 = "(?x1,mb',ix',mm,sq)"
  let ?k = "rsolve_kids ?sol ks ?W1"
  let ?f = "(\<lambda>Ks e. (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4 -
                           50 * sum ((!) masses) (set Ks))"
  note K = rband_expand_children[OF HX Pw(1,2,4,5) W C T L]
  have f0: "0 < f" using Pw(3,5) by linarith
  have Ev: "E = rexec ?sol (RNode Ps ks t bi os dp bo) ?W1" unfolding Ec L by simp
  have B: "2 * N \<le> B" "length (to True) \<le> B" "6 * B + 5 < max_snat LENGTH('l)"
  proof -
    have "4 * N \<le> B" using C by (simp add: BC_def)
    then show "2 * N \<le> B" by linarith
    show "length (to True) \<le> B" using C by (simp add: BC_def)
    show "6 * B + 5 < max_snat LENGTH('l)" by (rule shape_cube_fit(1)[OF wd(1)])
  qed
  have Wfit: "2 * B + 1 < max_snat LENGTH('l)" using B(3) by linarith
  have Wcounts: "length ks < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)"
    using K(9,10) D(2) B(1,3) by linarith+
  have cfg: "fst wb_config_of = (st True,to True,eid True,cst)" unfolding wb_config_of_def by (simp add: Let_def)

  have K0: "sorted_wrt (<) Ks" "set Ks \<subseteq> V" "1 \<le> e" "call_inv edges c (set Ks) e"
    "sum ((!) masses) (set Ks) + e < f" if "(Ks,e) \<in> set ks" for Ks e using K(6)[OF that] by blast+
  have KS: "fst (tval (?sol Ks e W')) = bsolve f (set Ks) e \<and>
      bws_ok (snd (tval (?sol Ks e W'))) \<and> ttime (?sol Ks e W') \<le> ?f Ks e"
    if z: "(Ks,e) \<in> set ks" "bws_ok W'" for Ks e W'
    using rband_counted_child_value[OF SQ K0[OF z(1)] z(2)] by blast
  have KV: "bws_ok (snd (tval (?sol Ks e W'))) \<and> mag (fst (tval (?sol Ks e W'))) \<le> 2 * N"
    if z: "(Ks,e) \<in> set ks" "bws_ok W'" for Ks e W'
    using rband_counted_child_value[OF SQ K0[OF z(1)] z(2)] by blast
  have Ans: "region_answer edges c (set Ks) Ks (bsolve f (set Ks) e)"
    if z: "(Ks,e) \<in> set ks" for Ks e by (rule rband_counted_child_answer[OF K0[OF z]])
  have KM: "tmag (?sol Ks e W') \<le> B \<and> bm B (snd (tval (?sol Ks e W'))) \<and>
       bep (snd (tval (?sol Ks e W'))) \<le> bep W' + ttime (?sol Ks e W')"
    if z: "(Ks,e) \<in> set ks" "bws_ok W'" "bm B W'" "tok B W' (ttime (?sol Ks e W'))" for Ks e W'
    by (rule rband_mag[OF SQ C K0[OF z(1)] z(2-4)])
  have Tk: "tok B ?W1 (ttime ?k)" by (rule rexec_counted_children_tok[OF K(14)])
  note Pb = wbsk_prefix_budget[where B=B and solve="?sol" and ks=ks and W="?W1",
    OF B(1) _ _ K(11,12) Tk]
  note Inner = rband_expand_inner[where A="bsolve f" and F="?f",
    OF B(1) _ _ _ _ K(11,12,14)]
  let ?a = "tval ?k"
  have In:
    "NegCycle \<notin> set (fst ?a) \<Longrightarrow> bws_ok (snd ?a)"
    "NegCycle \<notin> set (fst ?a) \<Longrightarrow> \<forall>i<length ks. \<exists>ys. fst ?a ! i = Return ys \<and>
      valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    "NegCycle \<notin> set (fst ?a) \<Longrightarrow> tok B (snd ?a) (ttime (rinner Ps ks bi os bo (fst ?a) (snd ?a)))"
    by (rule Inner(4,7,8); (rule KS Ans K0(2) KM | assumption)+)+
  let ?Q = "\<lambda>_ . wbws_rel RK.K wb_config_of"
  let ?G = "\<lambda>_ . wbws_fail_full N (Suc RK.K) wb_config_of"
  let ?ca = "\<lambda>i. wb_child_clock f ks ?W1 i *m C0"

  have H: "wbsk_weighted ?Q ?G ?sol (wbb_call rec) ?ca ks ?W1"
  proof (intro allI impI)
    fix i x assume i: "i < length ks"
      and "NegCycle \<notin> set (fst (wbsk_value ?sol ks ?W1 i))"
      and R': "wbws_rel RK.K wb_config_of (snd (wbsk_value ?sol ks ?W1 i)) x"
    let ?K = "fst (ks ! i)"
    let ?e = "snd (ks ! i)"
    let ?wk_pre = "snd (wbsk_value ?sol ks ?W1 i)"
    let ?a = "tval (wbsk_call ?sol ks ?W1 i)"
    have q: "(?K,?e) \<in> set ks" using i by simp
    have P0: "bws_ok ?wk_pre" "bm B ?wk_pre"
      by (rule Pb(1,2)[where i=i]; (rule KV KM; assumption))+
    have P1: "tok B ?wk_pre (ttime (wbsk_call ?sol ks ?W1 i))"
      by (rule Pb(5)[where i=i]; (rule KV KM i; assumption?))
    note I = IH[OF K0[OF q] P0 P1 R']
    have nx: "snd (wbsk_value ?sol ks ?W1 (Suc i)) = snd ?a" by (simp add: wbsk_value_suc[OF i])
    show "wbb_call rec ?K (length ?K) ?e x \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?K \<and> mround_result (ok,ls) = fst ?a \<and>
          (if ok then wbws_rel RK.K wb_config_of (snd (wbsk_value ?sol ks ?W1 (Suc i))) w'
            else wbws_fail_full N (Suc RK.K) wb_config_of w')) (lift_acost (?ca i)))"
      unfolding wbb_call_def nx
      by (rule spec_postK[OF I]) (auto simp: wb_band_rel_full_def wb_exec_rel_full_def wb_exec_rel_def split: prod.splits)
  qed
  have mass: "wb_child_clocks f ks ?W1 \<le> ttime E"
    using wb_child_net_sum[OF f0, of ks ?W1] unfolding Ev rexec_counted_split(2) by linarith
  have End: "wb_execute TYPE('l) (wbb_call rec) vs (length vs) node (wb_config_of,xw',mb',ix',wmarked mm,sq) \<le>
     SPECT (emb (\<lambda>r. wb_exec_rel_full N (Suc RK.K) RK.K wb_config_of r (tval E)) (lift_acost (ttime E *m C0)))"
    if Sh: "band_ram.shrel_full_sized RK.K vs (node,xw') (tval ?s)" for node xw'
  proof -
    obtain nk no nd mwa mua mp mq mk mw where M: "node = (nk,no,nd)" "xw' = (mua,mwa,mp,mq,mk,mw)"
      by (cases node; cases xw') auto
    note V = Rd.wb_band_shape_output[OF Sh[unfolded L M]]
    have N: "node = (length ks,length os,map Some ks,t,bi,wb_outer_raw os,dp,bo)"
      unfolding M V(2,3,5) ..
    have R1: "wbws_rel RK.K wb_config_of ?W1 (wb_config_of,xw',mb',ix',wmarked mm,sq)"
      unfolding M wbws_rel_def prod.case using V(6,7) by simp
    have n: "length os \<le> 2 * length ks + 1" using V(4) unfolding V(2,3) .
    have pv: "set vs \<subseteq> {..<N}" using Pw(2) by simp
    note Ex = wb_execute_spec_full[where f=f and C=C0 and K=RK.K and cfg=wb_config_of and W="?W1"
      and H="wbb_call rec" and ks=ks and Ps=vs and os=os
      and m="(wb_config_of,xw',mb',ix',wmarked mm,sq)" and a="?a" and E=E
      and B=B and t=t and wd=dp and bi=bi and bo=bo,
      OF f0 Tc(1) cfg R1 H Pw(1) pv K(7,8)[unfolded K(1)] B(1,2) Wfit
      Wcounts n refl In[unfolded K(1)] Ev[unfolded K(1)]]
    have B0: "(ttime E - wb_child_clocks f ks ?W1) *m Kbexec \<le> (ttime E - wb_child_clocks f ks ?W1) *m C0"
      by (rule costmult_mono_right[OF Tc(2)])
    have P: "wb_child_clocks f ks ?W1 *m C0 + (ttime E - wb_child_clocks f ks ?W1) *m Kbexec \<le> ttime E *m C0"
      using acost_add_mono_nat[OF acost_le_refl B0, of "wb_child_clocks f ks ?W1 *m C0"] mass
      by (simp add: costmult_add_left[symmetric])
    show ?thesis unfolding N using spec_weaken[OF Ex P] .
  qed

  have E': "(doN {
      (ok,ls,W') \<leftarrow> wb_execute TYPE('l) (wbb_call rec) vs (length vs) node
         (wb_config_of,xw',mb',ix',wmarked mm,sq);
      RETURN (vs,ok,ls,W') }) \<le> SPECT (emb ?E (lift_acost (ttime E *m C0)))"
    if Sh: "band_ram.shrel_full_sized RK.K vs (node,xw') (tval ?s)" for node xw'
  proof -
    have Z: "(doN {
        (ok,ls,W') \<leftarrow> wb_execute TYPE('l) (wbb_call rec) vs (length vs) node
           (wb_config_of,xw',mb',ix',wmarked mm,sq);
        RETURN (vs,ok,ls,W') }) \<le> SPECT (emb ?E (lift_acost ((ttime E + 0) *m C0)))"
      apply (rule spec_bindK[OF End[OF Sh], where b=0])
      apply (simp only: split_paired_all prod.case)
      by (rule spec_retK[where n=0]) (simp add: wb_band_rel_full_def)
    show ?thesis using Z by simp
  qed
  show ?thesis
    apply (rule spec_bind[OF S])
    apply (simp only: split_paired_all prod.case)
    by (rule E', assumption)
qed

theorem wb_band_net_spec_full:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
  shows "sorted_wrt (<) vs \<Longrightarrow> set vs \<subseteq> V \<Longrightarrow> 1 \<le> inc \<Longrightarrow> call_inv edges c (set vs) inc \<Longrightarrow>
    sum ((!) masses) (set vs) + inc < f \<Longrightarrow> bws_ok W \<Longrightarrow> bm B W \<Longrightarrow>
    tok B W (ttime (rband f vs inc W)) \<Longrightarrow> wbws_rel RK.K wb_config_of W x \<Longrightarrow>
    wb_band TYPE('l) (vs,length vs,inc,x) \<le> SPECT
      (emb (\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval (rband f vs inc W)))
       (lift_acost ((ttime (rband f vs inc W) - length vs) *m Kbband)))"
proof (induction f arbitrary: vs inc W x)
  case 0
  then show ?case by simp
next
  case (Suc f)
  note Ps = Suc.prems(1,2,3,4,5)
  obtain ua wa pa qa bk ws mb ix mm sq where Wd: "W = ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)" by (cases W) auto
  note Wb = Suc.prems(6,7)[unfolded Wd]
  note T = Suc.prems(8)[unfolded Wd]
  obtain wm where wx: "x = (wb_config_of,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)" "wsr RK.K wm ws"
    using wbws_view[OF Suc.prems(9)[unfolded Wd]] by blast
  obtain gr rgr tb sc defs where cfg: "wb_config_of = (gr,rgr,tb,sc,defs)" by (cases wb_config_of) auto
  have g: "gr = (st True,to True,eid True,cst)" using cfg unfolding wb_config_of_def by (simp add: Let_def)
  let ?xw = "(ua,wa,pa,qa,bk,ws)"
  let ?mx = "(ua,wa,pa,qa,map Some bk,wm)"
  let ?h = "rbex_head vs inc mb ix"
  let ?hn = "ttime ?h - length vs"
  let ?p = "rband (Suc f) vs inc W"
  let ?P = "\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval ?p)"
  obtain g hd hdd hm hi where hd: "tval ?h = ((g,hd,hdd),hm,hi)" by (cases "tval ?h") auto
  let ?S = "rbex_shape vs hd hdd ?xw"
  let ?E = "rbex_exec f vs hd hdd ?xw hm hi mm sq"
  let ?Exp = "if g = potential_ops.GMore then ttime ?S *m Kwbshape + ttime ?E *m Kbband else 0"
  let ?A = "ttime ?h *m Kbhead"
  have F: "2 * B + 1 < max_snat LENGTH('l)" "64 < max_snat LENGTH('l)"
    using shape_cube_fit[OF wd(1)] by linarith+
  have dis: "distinct vs" using Ps(1) by (simp add: strict_sorted_iff)
  have HC: "wbhead TYPE('l) gr vs (length vs) inc mb ix \<le> SPECT
       (emb (\<lambda>r. wbhead_obs r = tval ?h) (lift_acost ?A))"
    using wbhead_band_simr[OF B dis Ps(2) Wb(1) F T] unfolding g simr_def .

  have X: "wb_band TYPE('l) (vs,length vs,inc,x) \<le> SPECT
       (emb ?P (lift_acost (?A + ?Exp + Kbrec_dispatch)))"
    unfolding wx(1)
  proof (rule wb_band_budget[OF cfg HC])
    fix tag ls d ddScale m i assume h: "wbhead_obs (tag,ls,d,ddScale,m,i) = tval ?h" and u: "1 < tag"
    have M: "tval ?h = ((potential_ops.GMore,d,ddScale),m,i)" using h wbhead_obs_expand[OF u, of ls d ddScale m i] by simp
    have enter: "g = potential_ops.GMore" "d = hd" "ddScale = hdd" "m = hm" "i = hi" using M hd by simp_all
    have V: "tval ?p = tval ?E"
      unfolding Wd by (rule rband_expand_split(1)[OF M[unfolded enter]])
    show "(doN {
        (nd,xw') \<leftarrow> wbshape_run TYPE('l) wb_config_of vs (length vs) d ddScale ?mx;
        (ok,ls',W') \<leftarrow> wb_execute TYPE('l) (wbb_call (wb_band TYPE('l))) vs (length vs) nd
          (wb_config_of,xw',m,i,wmarked mm,sq);
        RETURN (vs,ok,ls',W') }) \<le> SPECT (emb ?P (lift_acost ?Exp))"
      unfolding V enter
      apply (simp only: if_True refl)
      by (rule wb_band_expanded_full[OF SQ B wd bt ml Ps Wb T wx(2) M[unfolded enter] refl wfR2_Kbband Kbband_parts(3) Suc.IH])
  next
    fix tag ls d ddScale m i assume h: "wbhead_obs (tag,ls,d,ddScale,m,i) = tval ?h" and u: "\<not>1 < tag"
    have V: "tval ?p = (mround_result (tag=1,ls),?xw,m,i,mm,sq)"
      unfolding Wd by (rule wb_band_leaf(1)[OF h u])
    have S: "wscale_release_shape N (Suc RK.K) (wb_config_of,?mx,m,i,wmarked mm,sq)"
      using wbws_rel_release_shape[OF Suc.prems(6) Suc.prems(9)]
      unfolding wx(1) wscale_release_shape_def prod.case .
    show "?P (vs,tag=1,ls,wb_config_of,?mx,m,i,wmarked mm,sq)"
      unfolding V wb_band_rel_full_def wb_exec_rel_full_def wb_exec_rel_def wbws_rel_def wbws_fail_full_def wbws_fail_def prod.case
      using wx(2) S by simp
  qed
  have tg: "length vs \<le> ttime ?h" by (cases vs) (simp_all add: tband_head_def tick_simps)
  have t: "?hn + length vs = ttime ?h" using tg by simp
  have U: "?A + Kbrec_dispatch \<le> ?hn *m Kbband"
  proof -
    have A: "?A \<le> ?hn *m (2 *m Kbhead)"
      unfolding costmult_assoc mult.commute[of _ 2]
      by (rule costmult_mono_left[OF wb_head_net])
    have U1: "1 \<le> ?hn" using wb_head_local[of vs inc mb ix] by linarith
    have B: "Kbrec_dispatch \<le> ?hn *m Kbrec_dispatch"
      using costmult_mono_left[OF U1, of Kbrec_dispatch] by (simp only: costmult_one)
    have "?A + Kbrec_dispatch \<le> ?hn *m ((2 *m Kbhead) + Kbrec_dispatch)"
      unfolding costmult_add_distrib by (rule acost_add_mono_nat[OF A B])
    also have "\<dots> \<le> ?hn *m Kbband" by (rule costmult_mono_right[OF Kbband_parts(1)])
    finally show ?thesis .
  qed

  have Ltime: "ttime ?p = ttime ?h" if ng: "g \<noteq> potential_ops.GMore"
  proof (cases g rule: potential_ops.gres.exhaust)
    case 1
    have z: "wbhead_obs (0,[],hd,hdd,hm,hi) = tval ?h" using hd 1 by (simp add: wbhead_obs_def)
    show ?thesis unfolding Wd by (rule wb_band_leaf(2)[OF z]) simp
  next
    case (2 ls)
    have z: "wbhead_obs (1,ls,hd,hdd,hm,hi) = tval ?h" using hd 2 by (simp add: wbhead_obs_def)
    show ?thesis unfolding Wd by (rule wb_band_leaf(2)[OF z]) simp
  next
    case 3 then show ?thesis using ng by simp
  qed
  have Y: "?A + ?Exp + Kbrec_dispatch \<le> (ttime ?p - length vs) *m Kbband"
  proof (cases "g = potential_ops.GMore")
    case False
    show ?thesis unfolding if_not_P[OF False] Ltime[OF False] add_0_right by (rule U)
  next
    case True
    have H: "tval ?h = ((potential_ops.GMore,hd,hdd),hm,hi)" using hd True by simp
    have pt: "ttime ?p = ttime ?h + ttime ?S + ttime ?E"
      unfolding Wd by (rule rband_expand_split(2)[OF H])
    have p0: "ttime ?p = length vs + (?hn + ttime ?S + ttime ?E)" using pt t by linarith
    have time: "ttime ?p - length vs = ?hn + ttime ?S + ttime ?E" unfolding p0 by simp
    have V: "ttime ?S *m Kwbshape \<le> ttime ?S *m Kbband" by (rule costmult_mono_right[OF Kbband_parts(2)])
    have J: "(?A + Kbrec_dispatch) + ttime ?S *m Kwbshape + ttime ?E *m Kbband
        \<le> ?hn *m Kbband + ttime ?S *m Kbband + ttime ?E *m Kbband"
      by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF U V] acost_le_refl])
    show ?thesis unfolding time
      using J by (simp only: True if_True refl costmult_add_left add_ac)
  qed
  show ?case by (rule spec_weaken[OF X Y])
qed

theorem wb_band_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and A: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> inc" "call_inv edges c (set vs) inc"
      "sum ((!) masses) (set vs) + inc < f" "bws_ok W" "bm B W" "tok B W (ttime (rband f vs inc W))"
      "wbws_rel RK.K wb_config_of W x"
  shows "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs) Kbband (rband f vs inc W) (wb_band TYPE('l) (vs,length vs,inc,x))"
  unfolding simr_def
  by (rule spec_moreK[OF wb_band_net_spec_full[OF SQ B wd bt ml A]]) simp

lemmas wb_band_llvm =
  llvm_costed_refinement[OF wb_band_refine[to_hnr, unfolded APP_def PR_CONST_def] wb_band_simr_full[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  band_word_ram.wb_band_simr_full wb_exec_rel_full_old



(* Source: ScaleNative/Scale_Band_Release_Ready.thy *)


definition wscale_band_full_result where
  "wscale_band_full_result N C K cfg x p \<longleftrightarrow>
     wb_exec_rel K cfg x p \<and> wscale_release_shape N C (snd (snd x))"

context band_word_ram
begin

lemma wb_exec_rel_full_workspace:
  assumes R: "wb_exec_rel_full N (Suc RK.K) K cfg m p" and O: "bws_ok (snd p)"
  shows "wscale_band_full_result N (Suc RK.K) K cfg m p"
proof -
  obtain ok ls x where M: "m = (ok,ls,x)" by (cases m rule: prod_cases3)
  obtain rr w where P: "p = (rr,w)" by (cases p)
  have D: "if ok then wbws_rel K cfg w x else wbws_fail_full N (Suc RK.K) cfg x"
    using R unfolding wb_exec_rel_full_def M P prod.case by simp
  have S: "wscale_release_shape N (Suc RK.K) x"
    using D O unfolding P by (cases ok) (auto simp: wbws_fail_full_def intro: wbws_rel_release_shape)
  show ?thesis unfolding wscale_band_full_result_def
    using wb_exec_rel_full_old[OF R] S by (simp add: M)
qed

lemma bscale_workspace_ok:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)"
  shows "bws_ok (snd (tval rband_initial))"
proof -
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have vv: "volume = vo" unfolding ms by (rule vo)
  have C: "set [0..<N] \<subseteq> V" by (simp only: sv subset_refl)
  have I: "call_inv edges c (set [0..<N]) (4*N)" unfolding sv by (rule inv)
  have F: "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (vo + 4 * N)"
    unfolding sv using fuel unfolding vv .
  show ?thesis using rband_spec[OF SQ so C inc I F bws_init(1)] by blast
qed

lemma wb_band_initial_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
    and initial: "wbws_rel RK.K wb_config_of (tval bws_init) x"
  shows "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have vv: "volume = vo" unfolding ms by (rule vo)
  have M0: "bm B (tval bws_init)" unfolding bws_init_val bm_def by (simp add: R0.wmag_def rq_empty_mag)
  have E0: "bep (tval bws_init) = 1" by (simp add: bws_init_val)
  have tx: "ttime bscale = (13 * N + k * 2^r + 12) + (N + 3) + ttime rband_initial"
    unfolding bscale_def tick_simps using bws_init(2) by (simp del: rband.simps)
  have T0: "tok B (tval bws_init) (ttime rband_initial)"
    using T tx E0 by simp
  have C: "set [0..<N] \<subseteq> V" by (simp only: sv subset_refl)
  have I: "call_inv edges c (set [0..<N]) (4*N)" unfolding sv by (rule inv)
  have F: "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (vo + 4 * N)"
    unfolding sv using fuel unfolding vv .
  have H: "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],length [0..<N],4 * N,x))"
    by (rule wb_band_simr_full[OF SQ B W tab mass_len so C inc I F bws_init(1) M0 T0 initial])
  show ?thesis using H by simp
qed


lemma wscale_band_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wscale_band_full_result N (Suc RK.K) RK.K wb_config_of) Kscale_band bscale (wscale_band TYPE('l) k wb_config_of)"
proof -
  let ?K = Kscale_band and ?M = "max_snat LENGTH('l)" and ?P = "wscale_band_full_result N (Suc RK.K) RK.K wb_config_of"
  have b: "B < ?M" using fit_B[OF W] by linarith
  have D: "4 * N \<le> B" "Suc RK.K \<le> B" using wscale_BC_capacity[OF B] by blast+
  have F: "4 * N < ?M" "Suc RK.K < ?M" using le_less_trans[OF D(1) b] le_less_trans[OF D(2) b] by simp_all
  have nB: "N \<le> 4 * N" by simp
  have N: "N < ?M" by (rule le_less_trans[OF nB F(1)])
  have four: "4 \<le> 4 * N" using npos by simp
  have q: "4 < ?M \<and> 4 * N < ?M" by (rule conjI[OF le_less_trans[OF four F(1)] F(1)])
  have r: "2^r < ?M" by (rule wscale_radix_fit(2)[OF F(2)])
  note A = simr_mono[OF wscale_workspace_simr_fit[OF N F(2)] Kscale_band_parts(1), unfolded simr_def]
  have V: "wscale_vertices TYPE('l) N \<le> SPECT (emb (\<lambda>x. x = [0..<N])
      (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF wscale_vertices_spec[OF N] costmult_mono_right[OF Kscale_band_parts(3)]])
  have E: "wb_band TYPE('l) ([0..<N],N,4 * N,x) \<le>
      SPECT (emb (\<lambda>z. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N] z (tval rband_initial))
       (lift_acost (ttime rband_initial *m ?K)))"
    if "wbws_rel RK.K wb_config_of (tval bws_init) x" for x
  proof -
    have E: "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N]) Kbband rband_initial
        (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
      by (rule wb_band_initial_simr_full[OF SQ B W r T tab mass_len that])
    show ?thesis by (rule simr_mono[OF E Kscale_band_parts(2), unfolded simr_def])
  qed
  have finish: "(case z of (vs',ok,ls,W') \<Rightarrow> doN { mop_free vs'; RETURN (ok,ls,W') })
      \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial)) (lift_acost (0 *m ?K)))"
    if z: "wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N] z (tval rband_initial)" for z
  proof -
    obtain vs ok ls ws where Z: "z = (vs,ok,ls,ws)" by (cases z rule: prod_cases4)
    have H: "wb_exec_rel_full N (Suc RK.K) RK.K wb_config_of (ok,ls,ws) (tval rband_initial)"
      using z unfolding Z by (simp add: wb_band_rel_full_def)
    have R: "?P (ok,ls,ws) (tval rband_initial)"
      by (rule wb_exec_rel_full_workspace[OF H bscale_workspace_ok[OF SQ]])
    show ?thesis unfolding Z prod.case mop_free_def nres_bind_left_identity
      by (rule spec_retK, rule R)
  qed
  have X: "wscale_band TYPE('l) k wb_config_of \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial))
      (lift_acost ((ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0)))) *m ?K)))"
    unfolding wscale_band_eq
    apply (rule spec_bindK[OF A])
    apply (rule spec_assertK[OF q])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_band_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF V], hypsubst)
    apply (rule spec_bindK[OF E], assumption)
    by (erule finish)
  have cost: "ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0))) \<le> ttime bscale"
    unfolding bscale_initial_eq(2) by simp
  show ?thesis unfolding simr_def bscale_initial_eq(1) by (rule spec_moreK[OF X cost])
qed

lemmas wscale_band_llvm_full =
  llvm_costed_refinement[OF wscale_band_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_simr_full[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  band_word_ram.wscale_band_llvm_full band_word_ram.wb_exec_rel_full_workspace



(* Source: ScaleNative/Scale_Band_Round_Full.thy *)


context band_word_ram
begin

lemma wscale_band_round_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wscale_band_full_result N (Suc RK.K) RK.K wb_config_of) Kscale_band_round bscale
    (wscale_band_round TYPE('l) k (st True,to True,eid True,cst)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  have cost: "ttime bws_init \<le> ttime bscale" unfolding bscale_initial_eq(2) by simp
  have CFG: "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
      (emb (\<lambda>x. x = wb_config_of) (lift_acost (ttime bscale *m Kscale_cfg)))"
    by (rule spec_moreK[OF wscale_config_charged[OF B W] cost])
  note EX = wscale_band_simr_full[OF SQ B W T tab mass_len, unfolded simr_def]
  show ?thesis unfolding simr_def wscale_band_round_def Kscale_band_round_def costmult_add_distrib
    by (rule spec_bind[OF CFG], hypsubst, rule EX)
qed

lemmas wscale_band_round_llvm_full =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_round_simr_full[unfolded simr_def]]

end

context band_scaling_ram
begin

lemma wscale_round_accepted_simr_full:
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  defines "cfg \<equiv> ((st True,to True,eid True,costs c),(st False,to False,eid False),
      (lt,ms,btab),(r,bL,bb,N),wscale_cfg_model bL bb)"
  shows "simr (wscale_band_full_result N (Suc RK.K) RK.K cfg) Kscale_band_round (band_call (costs c))
    (wscale_band_round TYPE('l) k (st True,to True,eid True,costs c)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF ok])
  note C = wscale_round_band_bounds[OF ok mc B]
  have E: "band_call (costs c) = Bw.bscale" unfolding band_call_def by (rule refl)
  have cfg': "cfg = Bw.wb_config_of"
    unfolding cfg_def Bw.wb_config_of_def wscale_cfg_model_def Let_def by (rule refl)
  show ?thesis unfolding E cfg'
    by (rule Bw.wscale_band_round_simr_full[OF C(2,1) W C(3)[unfolded E] tab mass_len])
qed

lemmas wscale_round_accepted_llvm_full =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_round_accepted_simr_full[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  band_word_ram.wscale_band_round_llvm_full
  band_scaling_ram.wscale_round_accepted_llvm_full



(* Source: ScaleNative/Scale_Round_Tail.thy *)


definition wscale_tail_price :: "nat \<Rightarrow> int list \<Rightarrow> mresult \<Rightarrow> int list" where
  "wscale_tail_price n q res = (case res of NegCycle \<Rightarrow> q
    | Return ys \<Rightarrow> map (\<lambda>i. 2 * q ! i + ys ! i) [0..<n])"

definition wscale_tail_cost :: "nat \<Rightarrow> mresult \<Rightarrow> nat" where
  "wscale_tail_cost n res = (case res of NegCycle \<Rightarrow> 0 | Return _ \<Rightarrow> 3 * n + 1)"

definition Kscale_tail_fixed :: "(char list,nat) acost" where
  "Kscale_tail_fixed = Kscale_release + cost ''if'' 1"

lemma wfR2_Kscale_tail_fixed: "wfR2 Kscale_tail_fixed"
  unfolding Kscale_tail_fixed_def by (simp add: wfR2_Kscale_release)

lemma wscale_tail_price_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and q: "length q = n" and ys: "ok \<Longrightarrow> length ys = n"
    and two: "ok \<Longrightarrow> (2::int) \<in> sints LENGTH('l)"
    and fit: "\<And>i. ok \<Longrightarrow> i < n \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)"
      "\<And>i. ok \<Longrightarrow> i < n \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)"
  shows "MIf ok (wscale_price TYPE('l) n ys q) (RETURNT q) \<le> SPECT
      (emb (\<lambda>r. r = wscale_tail_price n q (mround_result (ok,ys)))
       (lift_acost (cost ''if'' 1 + wscale_tail_cost n (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
proof (rule wb_mif_spec)
  assume ok: ok
  have M: "simr (=) (2 *m Kscale_price)
     (step (3 * n + 1) (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<n]))
     (wscale_price TYPE('l) n ys q)"
    by (rule wscale_price_simr[OF n q ys[OF ok] two[OF ok]]) (erule fit[OF ok])+
  show "wscale_price TYPE('l) n ys q \<le> SPECT
      (emb (\<lambda>r. r = wscale_tail_price n q (mround_result (ok,ys)))
       (lift_acost (wscale_tail_cost n (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
    unfolding mround_result_def prod.case if_P[OF ok] wscale_tail_price_def wscale_tail_cost_def mresult.case
    using M unfolding simr_def tick_simps .
next
  assume no: "\<not>ok"
  show "RETURNT q \<le> SPECT (emb (\<lambda>r. r = wscale_tail_price n q (mround_result (ok,ys)))
       (lift_acost (wscale_tail_cost n (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
    unfolding mround_result_def prod.case if_not_P[OF no] wscale_tail_price_def wscale_tail_cost_def mresult.case
    by (rule spec_retK) (rule refl)
qed

context band_scaling_ram
begin

lemma wscale_round_tail_spec:
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and q: "length q = N" "mag q + 2*N \<le> 2*N * 2^(jm-Suc j)"
    and j: "Suc j \<le> jm" and F: "scale_frame jm < max_snat LENGTH('l)"
  defines "cfg \<equiv> ((st True,to True,eid True,costs c),(st False,to False,eid False),
       (lt,ms,btab),(r,bL,bb,N),wscale_cfg_model bL bb)"
  assumes result: "wscale_band_full_result N (Suc RK.K) RK.K cfg x (tval (band_call (costs c)))"
  shows "wscale_round_tail TYPE('l) k N q x \<le> SPECT
    (emb (\<lambda>r. r = (fst (tval (band_call (costs c))) \<noteq> NegCycle,(st True,to True,eid True),
        (st False,to False,eid False),(lt,ms,btab),wscale_tail_price N q (fst (tval (band_call (costs c))))))
     (lift_acost (ttime (band_call (costs c)) *m Kscale_tail_fixed +
       wscale_tail_cost N (fst (tval (band_call (costs c)))) *m (2 *m Kscale_price))))"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF low])
  let ?b = "band_call (costs c)"
  let ?res = "fst (tval ?b)"
  let ?q = "wscale_tail_price N q ?res"
  let ?p = "wscale_tail_cost N ?res *m (2 *m Kscale_price)"
  let ?f = "cost ''if'' (1::nat)"
  let ?release = "ttime Bw.bws_init *m Kscale_release"
  let ?all = "\<lambda>r. r = (?res \<noteq> NegCycle,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),?q)"
  let ?M = "max_snat LENGTH('l)"
  have bE: "?b = Bw.bscale" unfolding band_call_def by (rule refl)
  have cfgE: "cfg = Bw.wb_config_of"
    unfolding cfg_def Bw.wb_config_of_def wscale_cfg_model_def Let_def by (rule refl)
  obtain ok ys ws where x: "x = (ok,ys,ws)" by (cases x rule: prod_cases3)
  have R: "wb_exec_rel RK.K cfg (ok,ys,ws) (tval ?b)" and S: "wscale_release_shape N (Suc RK.K) ws"
    using result unfolding wscale_band_full_result_def x snd_conv by simp_all
  note O = wb_exec_rel_view[OF R]
  have ok: "ok = (?res \<noteq> NegCycle)"
    unfolding O(1)[symmetric] mround_result_def prod.case by (cases ok) simp_all
  have y: "length ys = N" "mag ys \<le> 2 * N" if "ok"
  proof -
    have Y: "?res = Return ys" using O(1)[symmetric] unfolding mround_result_def prod.case if_P[OF that] .
    show "length ys = N" "mag ys \<le> 2 * N" by (rule wscale_round_band_result[OF low mc B Y])+
  qed
  have Bound: "Bw.BC B" by (rule wscale_round_band_bounds(1)[OF low mc B])
  have dims: "4 * N \<le> B" "Suc RK.K \<le> B" using Bw.wscale_BC_capacity[OF Bound] by simp_all
  have b: "B < ?M" using fit_B[OF W] by linarith
  have nn: "N \<le> 4 * N" by simp
  have N: "N < ?M" by (rule le_less_trans[OF le_trans[OF nn dims(1)] b])
  have cap: "Suc RK.K < ?M" by (rule le_less_trans[OF dims(2) b])
  note Bounds = wscale_round_price_bounds[OF q _ _ j F]
  have two: "(2::int) \<in> sints LENGTH('l)" if "ok"
    by (rule Bounds(1)[OF y(1)[OF that] y(2)[OF that]])
  have P: "2 * q ! i \<in> sints LENGTH('l)" "2 * q ! i + ys ! i \<in> sints LENGTH('l)"
    if "ok" "i<N" for i
    by (rule Bounds(2)[OF y(1)[OF that(1)] y(2)[OF that(1)] that(2)],
        rule Bounds(3)[OF y(1)[OF that(1)] y(2)[OF that(1)] that(2)])
  have U0: "MIf ok (wscale_price TYPE('l) N ys q) (RETURNT q) \<le> SPECT
      (emb (\<lambda>r. r = wscale_tail_price N q (mround_result (ok,ys)))
       (lift_acost (?f + wscale_tail_cost N (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
  proof (rule wscale_tail_price_spec[OF N q(1)])
    show "ok \<Longrightarrow> length ys = N" by (rule y(1))
    show "ok \<Longrightarrow> (2::int) \<in> sints LENGTH('l)" by (rule two)
    show "ok \<Longrightarrow> i<N \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)" for i by (rule P(1))
    show "ok \<Longrightarrow> i<N \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)" for i by (rule P(2))
  qed
  note U = U0[unfolded O(1)]
  have G: "wscale_release TYPE('l) k ws \<le> SPECT (emb (\<lambda>r. r = cfg) (lift_acost ?release))"
    using Bw.wscale_release_simr[OF O(2)[unfolded cfgE] N cap S, unfolded simr_def cfgE[symmetric]] .
  have Z: "(doN { mop_free ys; RETURN (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q') })
      \<le> SPECT (emb ?all (lift_acost (0::(char list,nat) acost)))" if "q' = ?q" for q'
  proof -
    have z: "?all (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q')" using ok that by simp
    have R0: "RETURNT (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q')
        \<le> SPECT (emb ?all (lift_acost (0 *m Kscale_tail_fixed)))"
      by (rule spec_retK, rule z)
    show ?thesis unfolding mop_free_def nres_bind_left_identity by (rule R0[unfolded costmult_zero_left])
  qed
  have J: "(doN { q' \<leftarrow> MIf ok (wscale_price TYPE('l) N ys q) (RETURN q);
     mop_free ys; RETURN (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q') })
    \<le> SPECT (emb ?all (lift_acost ((?f + ?p) + 0)))" by (rule spec_bind[OF U Z])
  have X: "wscale_round_tail TYPE('l) k N q x \<le> SPECT
    (emb ?all (lift_acost (?release + (?f + ?p))))"
    unfolding wscale_round_tail_def x prod.case
    apply (rule spec_bind[OF G], hypsubst)
    apply (simp only: cfg_def prod.case mop_free_def nres_bind_left_identity)
    by (rule J[unfolded add_0_right mop_free_def nres_bind_left_identity])
  have t: "ttime Bw.bws_init \<le> ttime ?b" "1 \<le> ttime ?b"
    unfolding bE Bw.bscale_initial_eq(2) by simp_all
  have A: "?release \<le> ttime ?b *m Kscale_release" by (rule costmult_mono_left[OF t(1)])
  have I: "?f \<le> ttime ?b *m ?f" by (rule acost_le_scale[OF t(2)])
  have total: "?release + (?f + ?p) \<le> ttime ?b *m Kscale_tail_fixed + ?p"
    unfolding Kscale_tail_fixed_def costmult_add_distrib add.assoc[symmetric]
    by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF A I] acost_le_refl])
  show ?thesis by (rule spec_weaken[OF X total])
qed

lemmas wscale_round_tail_llvm =
  llvm_costed_refinement[OF wscale_round_tail_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_round_tail_spec]

end

lemmas [mikan_word_checks] =
  wscale_tail_price_spec wfR2_Kscale_tail_fixed
  band_scaling_ram.wscale_round_tail_spec band_scaling_ram.wscale_round_tail_llvm



(* Source: ScaleNative/Scale_Step_Model.thy *)


context band_scaling_ram
begin

lemma scale_round_prefix_val:
  "tval (scale_round_prefix j q) =
    (j,list_all (\<lambda>z. -2 \<le> z) (costs (Sb.capped j ((!) q))),costs (Sb.capped j ((!) q)))"
  unfolding scale_round_prefix_def tall_eq tick_simps by (rule refl)

lemma scale_round_prefix_time: "ttime (scale_round_prefix j q) = 13 * length ef + 3"
  unfolding scale_round_prefix_def tall_eq tick_simps costs_def
  by (simp add: algebra_simps)

abbreviation "scale_capped j q \<equiv> costs (Sb.capped j ((!) q))"
abbreviation "scale_accepted j q \<equiv> list_all (\<lambda>z. -2 \<le> z) (scale_capped j q)"
abbreviation "scale_band_answer j q \<equiv> fst (tval (band_call (scale_capped j q)))"

lemma scale_round_rest_result:
  "tval (scale_round_rest j q) =
    (if scale_accepted j q then case scale_band_answer j q of
          NegCycle \<Rightarrow> None | Return ys \<Rightarrow> Some (map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N])
      else None)"
  unfolding scale_round_rest_def tall_eq tick_simps
  by (simp split: mresult.splits)

lemma scale_round_rest_time:
  "ttime (scale_round_rest j q) = ttime (scale_round_prefix j q)
     + (if scale_accepted j q then ttime (band_call (scale_capped j q)) +
          (case scale_band_answer j q of NegCycle \<Rightarrow> 0 | Return _ \<Rightarrow> 3*N+1)
        else 0)"
  unfolding scale_round_rest_def scale_round_prefix_def tall_eq tick_simps
  by (simp add: add.assoc split: mresult.splits)

lemma scale_loop_step_value:
  "tval (scale_loop_step (Suc j,Some q)) = (j,tval (scale_round_rest j q))"
  by (simp add: scale_loop_step_def)

lemma scale_loop_step_time:
  "ttime (scale_loop_step (Suc j,Some q)) = ttime (scale_round_rest j q)"
  by (simp add: scale_loop_step_def)

end



(* Source: ScaleNative/Scale_Round_Spec.thy *)


definition Kscale_round0 :: "(char list,nat) acost" where
  "Kscale_round0 = (Kscale_cond + cost ''if'' 1 + cost ''call'' 1)
    + (Kscale_prepare + (Kscale_band_round + (Kscale_tail_fixed + 2 *m Kscale_price)))"

lemma Kscale_round0_parts:
  "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> Kscale_round0"
  "cost ''if'' 1 \<le> Kscale_round0"
  "Kscale_prepare \<le> Kscale_round0" "Kscale_band_round \<le> Kscale_round0"
  "Kscale_tail_fixed \<le> Kscale_round0" "2 *m Kscale_price \<le> Kscale_round0"
  unfolding Kscale_round0_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_round0: "wfR2 Kscale_round0"
  unfolding Kscale_round0_def Kscale_cond_def
  by (simp add: wfR2_Kscale_prepare wfR2_Kscale_band_round wfR2_Kscale_tail_fixed wfR2_wscale_price)

definition Kscale_round :: "(char list,nat) acost" where
  "Kscale_round = 2 *m Kscale_round0"

lemma wfR2_Kscale_round: "wfR2 Kscale_round"
  unfolding Kscale_round_def by (rule wfR2_costmult[OF wfR2_Kscale_round0])

lemma Kscale_round_loop:
  "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m Kscale_round"
  unfolding costmult_one Kscale_round_def
  by (rule acost_le_trans_nat[OF Kscale_round0_parts(1) acost_le_scale]) simp

context band_scaling_ram
begin

abbreviation "scale_fwd \<equiv> (st True,to True,eid True)"
abbreviation "scale_bwd \<equiv> (st False,to False,eid False)"
abbreviation "scale_tbl \<equiv> (lt,ms,btab)"
abbreviation "scale_fixed \<equiv> ((2::int)^sh,4*int N+4,length ef,k,(r,bL,bb,N))"
abbreviation "scale_sources \<equiv> (wid,ef,et)"

definition scale_observe :: "wscale_round_data \<Rightarrow> int list option \<Rightarrow> bool" where
  "scale_observe d p \<longleftrightarrow> (case d of (fw,bw,tbl,q) \<Rightarrow>
    fw=scale_fwd \<and> bw=scale_bwd \<and> tbl=scale_tbl \<and> (\<forall>x. p=Some x \<longrightarrow> q=x))"

definition scale_live :: "nat \<Rightarrow> int list \<Rightarrow> bool" where
  "scale_live j q \<longleftrightarrow> j \<le> Jv \<and> length q = N \<and> mag q + 2*N \<le> 2*N * 2^(Jv-j)"

lemma wscale_round_machine_canonical_simr:
  assumes F: "scale_live (Suc j) q"
    and bud: "Bsc \<le> B" "B < max_snat LENGTH('l::len2)"
       "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    and ar: "length ef < max_snat LENGTH('l)" "Tm < length btab" "length ms = N"
  shows "simr (wscale_loop_rel scale_live scale_observe) Kscale_round
    (scale_loop_step (Suc j,Some q))
    (wscale_round_machine TYPE('l) scale_fixed scale_sources (Suc j,True,scale_fwd,scale_bwd,scale_tbl,q))"
proof -
  let ?K = Kscale_round0
  let ?p = "scale_round_prefix j q"
  let ?t = "scale_round_rest j q"
  let ?cs = "scale_capped j q"
  let ?ok = "scale_accepted j q"
  let ?bd = "band_call ?cs"
  let ?res = "fst (tval ?bd)"
  let ?b = "ttime ?bd"
  let ?price = "wscale_tail_cost N ?res"
  let ?u = "if ?ok then ?b + (?b + ?price) else 0"
  let ?cfg = "((st True,to True,eid True,?cs),scale_bwd,scale_tbl,(r,bL,bb,N),wscale_cfg_model bL bb)"
  let ?P = "\<lambda>out. wscale_loop_rel scale_live scale_observe out (j,tval ?t)"
  have IV: "Suc j \<le> Jv" "length q = N" "mag q + 2*N \<le> 2*N * 2^(Jv-Suc j)"
    using F unfolding scale_live_def by blast+
  note D = wscale_round_budget[OF bud(1,2)]
  have j: "j < LENGTH('l)" by (rule D(5)) (use IV(1) in simp)
  have prep: "wscale_round_prepare TYPE('l) (wid,ef,et,q) ((2::int)^sh,Suc j,4*int N+4) (length ef)
    \<le> SPECT (emb (\<lambda>x. x = (j,?ok,?cs)) (lift_acost (ttime ?p *m ?K)))"
    using simr_mono[OF wscale_round_prepare_simr[OF IV(2,3) IV(1) j D(4) ar(1)]
      Kscale_round0_parts(3)]
    unfolding simr_def scale_round_prefix_val .

  have accepted:
    "(doN {
       out \<leftarrow> wscale_band_round TYPE('l) k (st True,to True,eid True,?cs) scale_bwd scale_tbl (r,bL,bb,N);
       (ok,fw,bw,tbl,q') \<leftarrow> wscale_round_tail TYPE('l) k N q out;
       RETURN (j,ok,fw,bw,tbl,q') })
      \<le> SPECT (emb ?P (lift_acost (?u *m ?K)))" if a: "?ok"
  proof -
    have h: "mag ?cs \<le> 4*N+4" by (rule wscale_round_capped_mag[OF a])
    let ?H = "\<lambda>x. wscale_band_full_result N (Suc RK.K) RK.K ?cfg x (tval ?bd)"
    have Bcall: "wscale_band_round TYPE('l) k (st True,to True,eid True,?cs) scale_bwd scale_tbl (r,bL,bb,N)
      \<le> SPECT (emb ?H (lift_acost (?b *m ?K)))"
      using simr_mono[OF wscale_round_accepted_simr_full[OF a h D(1,2) bud(3) ar(2,3)]
        Kscale_round0_parts(4)] unfolding simr_def .
    have tail: "wscale_round_tail TYPE('l) k N q x \<le> SPECT
      (emb (\<lambda>y. y = (?res \<noteq> NegCycle,scale_fwd,scale_bwd,scale_tbl,wscale_tail_price N q ?res))
        (lift_acost ((?b+?price) *m ?K)))" if H: "?H x" for x
      unfolding costmult_add_left
      by (rule spec_weaken[OF wscale_round_tail_spec[OF a h D(1,2) bud(3) IV(2,3,1) D(4) H]])
         (rule acost_add_mono_nat; rule costmult_mono_right[OF Kscale_round0_parts(5)] costmult_mono_right[OF Kscale_round0_parts(6)])
    have O: "?P (j,?res \<noteq> NegCycle,scale_fwd,scale_bwd,scale_tbl,wscale_tail_price N q ?res)"
    proof (cases ?res)
      case NegCycle
      then show ?thesis unfolding scale_round_rest_result if_P[OF a] wscale_loop_rel_def
        scale_observe_def wscale_tail_price_def by simp
    next
      case (Return ys)
      have yes: "length ys = N" "mag ys \<le> 2*N"
        by (rule wscale_round_band_result[OF a h D(1,2) Return])+
      have live: "scale_live j (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<N])"
        unfolding scale_live_def
        using wscale_round_price_bounds(4)[OF IV(2,3) yes IV(1) D(4)] IV(1) by simp
      show ?thesis unfolding scale_round_rest_result if_P[OF a] wscale_loop_rel_def
        scale_observe_def wscale_tail_price_def Return using live by simp
    qed
    have eq: "?u = ?b + ((?b+?price)+0)" using a by simp
    show ?thesis unfolding eq
      apply (rule spec_bindK[OF Bcall])
      apply (rule spec_bindK[OF tail], assumption, hypsubst)
      by (simp only: prod.case) (rule spec_retK, rule O)
  qed
  have rej: "doN { mop_free ?cs; RETURN (j,False,scale_fwd,scale_bwd,scale_tbl,q) }
       \<le> SPECT (emb ?P (lift_acost (?u *m ?K)))" if a: "\<not> ?ok"
    unfolding if_not_P[OF a] mop_free_def nres_bind_left_identity
    by (rule spec_retK) (simp add: scale_round_rest_result a wscale_loop_rel_def scale_observe_def)
  have X: "wscale_round_machine TYPE('l) scale_fixed scale_sources (Suc j,True,scale_fwd,scale_bwd,scale_tbl,q)
     \<le> SPECT (emb ?P (lift_acost ((ttime ?p + (?u+1)) *m ?K)))"
    unfolding wscale_round_machine_def prod.case
    apply (rule spec_bindK[OF prep], hypsubst)
    by (simp only: prod.case) (rule mif_K[OF accepted rej Kscale_round0_parts(2)])
  have bound: "ttime ?p + (?u+1) \<le> ttime ?t * 2"
    unfolding scale_round_rest_time using scale_round_prefix_time[of j q]
    by (cases ?ok; cases ?res; simp add: wscale_tail_cost_def; presburger)
  show ?thesis unfolding simr_def Kscale_round_def costmult_assoc scale_loop_step_value scale_loop_step_time
    by (rule spec_moreK[OF X bound])
qed

lemma wscale_round_body_simr:
  assumes bud: "Bsc \<le> B" "B < max_snat LENGTH('l::len2)"
       "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    and ar: "length ef < max_snat LENGTH('l)" "Tm < length btab" "length ms = N"
    and X: "wscale_loop_rel scale_live scale_observe t s" "scale_loop_cond s"
  shows "simr (wscale_loop_rel scale_live scale_observe) Kscale_round (scale_loop_step s)
    (wscale_round_machine TYPE('l) scale_fixed scale_sources t)"
proof -
  obtain i z where S: "s = (i,z)" by (cases s)
  from X(2) S obtain j q where E: "i = Suc j" "z = Some q"
    by (cases i; cases z; auto simp: scale_loop_cond_def)
  from X(1) S E have live: "scale_live (Suc j) q"
    by (auto simp: wscale_loop_rel_def split: prod.splits)
  have T: "t = (Suc j,True,scale_fwd,scale_bwd,scale_tbl,q)"
    using X(1) unfolding S E wscale_loop_rel_def scale_observe_def
    by (cases t; auto split: prod.splits)
  show ?thesis unfolding S E T by (rule wscale_round_machine_canonical_simr[OF live bud ar])
qed

end



(* Source: ScaleNative/Scale_Result_Spec.thy *)


definition Kscale_result0 :: "(char list,nat) acost" where
  "Kscale_result0 = cost ''if'' 1 + (Kscale_start + Kscale_round)"

lemma Kscale_result0_parts:
  "cost ''if'' 1 \<le> Kscale_result0"
  "Kscale_start \<le> Kscale_result0" "Kscale_round \<le> Kscale_result0"
  unfolding Kscale_result0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kscale_result :: "(char list,nat) acost" where
  "Kscale_result = 2 *m Kscale_result0"

lemma wfR2_Kscale_result: "wfR2 Kscale_result"
  unfolding Kscale_result_def Kscale_result0_def
  by (simp add: wfR2_Kscale_start wfR2_Kscale_round wfR2_costmult)

context band_scaling_ram
begin

abbreviation "scale_res_fixed \<equiv> (sh,length ef,k,Jv,4*int N+4,(r,bL,bb,N))"
abbreviation "scale_res_graph \<equiv> (scale_fwd,scale_bwd,scale_tbl)"

definition scale_result_relation :: "wscale_result_out \<Rightarrow> int list option \<Rightarrow> bool" where
  "scale_result_relation x p \<longleftrightarrow> fst x = (p \<noteq> None) \<and> scale_observe (snd x) p"

lemma scale_result_observe:
  "scale_result_relation (ok,fw,bw,tbl,q) p \<Longrightarrow>
   fw = scale_fwd \<and> bw = scale_bwd \<and> tbl = scale_tbl \<and> (if ok then p = Some q else p = None)"
  by (cases p; auto simp: scale_result_relation_def scale_observe_def)

lemma wscale_result_simr:
  assumes bud: "Bsc \<le> B" "B < max_snat LENGTH('l::len2)"
       "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    and ar: "length ef < max_snat LENGTH('l)" "Tm < length btab" "length ms = N"
    and align: "length raw = length ef"
  shows "simr scale_result_relation Kscale_result rresult
    (wscale_result TYPE('l) scale_res_fixed scale_sources raw scale_res_graph)"
proof -
  let ?K = Kscale_result0
  let ?q = "replicate N (0::int)"
  let ?v = "tval (tcheck_rows ((2::int)^sh) (st True) raw 0 N)"
  let ?rr = "rrun Jv ?q"
  let ?c = "if ?v then 0 else ttime ?rr+1"
  let ?P = "\<lambda>x. scale_result_relation x (tval rresult)"
  note D = wscale_round_budget[OF bud(1,2)]
  have shJ: "sh \<le> Jv" by (simp only: Jv[symmetric])
  have shift: "sh < LENGTH('l)" by (rule D(5)[OF shJ])
  have ps: "(2::nat)^sh \<le> 2^Jv" by (rule power_increasing[OF shJ]) simp
  have pow: "(2::nat)^sh < max_snat LENGTH('l)" using ps D(3) bud(2) by linarith
  have zsign: "(-2::int) \<in> sints LENGTH('l)"
    by (rule scale_mag_fits[OF _ D(4)]) simp
  have Mr: "length raw < max_snat LENGTH('l)" using align ar(1) by simp
  have START: "wscale_start TYPE('l) sh N (length ef) raw \<le> SPECT
      (emb (\<lambda>x. x = ((2::int)^sh,?v,?q)) (lift_acost (ttime scale_start_counted *m ?K)))"
    using simr_mono[OF wscale_start_simr[OF shift pow D(6) Mr zsign] Kscale_result0_parts(2)]
    unfolding simr_def scale_start_counted_def tick_simps align .

  have val: "tval rresult = (if ?v then Some ?q else tval ?rr)"
    by (simp only: rresult_start_split(1) scale_start_counted_def tick_simps prod.case; cases "?v"; simp)
  have time: "ttime rresult = ttime scale_start_counted + ?c"
    by (simp only: rresult_start_split(2) scale_start_counted_def tick_simps prod.case; cases "?v"; simp add: add.assoc add.commute)
  have P: "RETURNT (True,scale_fwd,scale_bwd,scale_tbl,?q) \<le> SPECT (emb ?P (lift_acost (?c *m ?K)))"
    if v: "?v"
    unfolding if_P[OF v]
    by (rule spec_retK) (simp add: scale_result_relation_def val v scale_observe_def)
  have Q: "(doN { (jl,ok,out) \<leftarrow> wscale_run TYPE('l) scale_fixed scale_sources
                   (Jv,True,scale_fwd,scale_bwd,scale_tbl,?q); RETURN (ok,out) })
        \<le> SPECT (emb ?P (lift_acost (?c *m ?K)))" if v: "\<not> ?v"
  proof -
    have initial: "wscale_loop_rel scale_live scale_observe (Jv,True,scale_fwd,scale_bwd,scale_tbl,?q)
        (Jv,Some ?q)"
      by (simp add: wscale_loop_rel_def scale_live_def scale_observe_def mag_rep_int0)
    let ?F = "\<lambda>(k,b,x). b=(tval ?rr \<noteq> None) \<and> scale_observe x (tval ?rr)"
    have U: "wscale_run TYPE('l) scale_fixed scale_sources (Jv,True,scale_fwd,scale_bwd,scale_tbl,?q)
         \<le> SPECT (emb ?F (lift_acost ((ttime ?rr+1) *m ?K)))"
      by (rule spec_weaken[OF wscale_run_spec[OF initial wscale_round_body_simr[OF bud ar] Kscale_round_loop]
            costmult_mono_right[OF Kscale_result0_parts(3)]])
    have c: "?c = (ttime ?rr+1)+0" using v by simp
    show ?thesis unfolding c
      apply (rule spec_bindK[OF U])
      subgoal for x
        by (cases x rule: prod_cases3) (simp only: prod.case, intro spec_retK, simp add: scale_result_relation_def val v)
      done
  qed
  have X: "wscale_result TYPE('l) scale_res_fixed scale_sources raw scale_res_graph
     \<le> SPECT (emb ?P (lift_acost ((ttime scale_start_counted+(?c+1)) *m ?K)))"
    unfolding wscale_result_def prod.case
    apply (rule spec_bindK[OF START], hypsubst)
    by (simp only: prod.case) (rule mif_K[OF P Q Kscale_result0_parts(1)])
  have base: "1 \<le> ttime scale_start_counted" unfolding scale_start_counted_def tick_simps by simp
  have arith: "1 \<le> x \<Longrightarrow> x+(y+1) \<le> (x+y)*2" for x y :: nat by presburger
  have step: "ttime scale_start_counted+(?c+1) \<le> ttime rresult * 2"
    unfolding time by (rule arith[OF base])
  show ?thesis unfolding simr_def Kscale_result_def costmult_assoc
    by (rule spec_moreK[OF X step])
qed

lemmas wscale_result_llvm =
  llvm_costed_refinement[OF wscale_result_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_result_simr[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  band_scaling_ram.wscale_start_llvm band_scaling_ram.wscale_round_body_simr
  band_scaling_ram.wscale_run_llvm band_scaling_ram.wscale_result_simr
  band_scaling_ram.wscale_result_llvm



(* Source: CoreWork/Public_Core_Run_Concrete.thy *)


context band_scaling_ram
begin

lemma wcore_scale_result_rel:
  assumes "scale_result_relation x qo"
  shows "wcore_scale_rel scale_res_graph x qo"
proof -
  obtain ok fw bw tbl q where X: "x=(ok,fw,bw,tbl,q)" by (cases x) auto
  show ?thesis using scale_result_observe[OF assms[unfolded X]]
    unfolding wcore_scale_rel_def wpub_scale_opt_rel_def X prod.case by (cases ok) simp_all
qed

end

lemmas wpub_core_run_concrete_refine = wpub_core_run_impl.refine[OF wscale_result_impl.refine]

context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

lemma wpub_core_run_compact_simr:
  assumes W: "wpub_wide TYPE('l::len2) n A"
    and finish: "\<And>q. tval R.rresult = Some q \<Longrightarrow> wpub_finish_fit TYPE('l) (max R.Sd R.QJ)
      (rN,length C,rH-S.H.G.saved,S.H.G.saved) (rst True,rto True,rraw,map rT [0..<rN]) q"
  shows "simr (wpub_core_rel rN) (Kpub_core_run Kscale_result) (rcore_answer C rN)
     (wpub_core_run TYPE('l) (wscale_result TYPE('l)) rN (length C) C)"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?B = "wpub_budget n A"
  let ?sv = "S.H.G.saved"
  let ?sb = "rH-?sv"
  let ?J = "bits rW+?sb"
  let ?fw = "(rst True,rto True,rid True)"
  let ?bw = "(rst False,rto False,rid False)"
  let ?lt = "level_table rr (2^rkw)"
  let ?ms = "word_rows.masses rN rst"
  let ?bt = "btab_dp (Suc rvol)"
  let ?L = "band_levels rvol" and ?bb = "band_bits rvol"
  let ?Tl = "map rT [0..<rN]"
  let ?t = "tpub_core_init C rN"
  let ?u = "((tails C,targets C,weights C,?fw,?bw,rraw),
     (rW,rkw,?sv,?sb,?J,rr,?lt,?Tl),(?ms,rvol,?bt,?L,?bb))"
  let ?scale = "wscale_result TYPE('l)"
  let ?p = "R.rresult"
  let ?S = "wcore_scale_rel (?fw,?bw,(?lt,?ms,?bt))"
  let ?X = "wpub_size n A"
  note B = wpub_compact_scale_fit[OF W]
  note D = wpub_compact_init_width[OF B(4)]
  note I = wpub_core_init_compact_simr[OF D]
  have V: "tval ?t = ?u" by (rule tpub_core_init_compact_val[unfolded cert_saved])
  have n: "0<rN" using ns(2) by simp
  have len_fit: "length C < ?M"
  proof -
    let ?z = "length C+2*rN"
    have "length C \<le> ?z" by simp
    also have "\<dots> \<le> 2*?z" using mult_le_mono1[of "1::nat" 2 ?z] by simp
    also have "\<dots> \<le> 2*?z+1" by simp
    also have "\<dots> < ?M" by (rule D(1))
    finally show ?thesis .
  qed
  have E: "length (tails C) < ?M" using len_fit by simp
  have T: "rvol < length ?bt" using btab_dp[of "Suc rvol"] by simp
  have L: "length ?ms = rN" by (simp add: masses_kernel)
  have align: "length rraw = length (tails C)" using len_rid by simp
  have scale: "simr ?S Kscale_result ?p
      (?scale (?sb,length C,rr,?J,4*int rN+4,(rr,?L,?bb,rN))
        (weights C,tails C,targets C) rraw (?fw,?bw,(?lt,?ms,?bt)))"
    using simr_rel[OF R.wscale_result_simr[OF B(1,4,2) E T L align] R.wcore_scale_result_rel] by simp
  have cap0: "4*rN+4 \<le> 512*?X"
  proof -
    have X: "rN+1 \<le> ?X" using wpub_compact_input_sizes(1) by linarith
    have "4*rN+4 \<le> 4*?X"
      using mult_le_mono2[OF X, of "4::nat"] by (simp add: distrib_left)
    also have "\<dots> \<le> 512*?X" by (rule mult_le_mono1) simp
    finally show ?thesis .
  qed
  have cap: "4*rN+4 < ?M" by (rule le_less_trans[OF le_trans[OF cap0 wpub_budget_linear] B(4)])
  have F: "\<And>q. tval ?p = Some q \<Longrightarrow> wpub_finish_fit TYPE('l) (max R.Sd R.QJ)
      (rN,length C,?sb,?sv) (rst True,rto True,rraw,?Tl) q"
    by (rule finish)
  have st: "(\<lambda>out. if out then rst True else rst False) = rst" by (rule ext) auto
  have to: "(\<lambda>out. if out then rto True else rto False) = rto" by (rule ext) auto
  have eid: "(\<lambda>out. if out then rid True else rid False) = rid" by (rule ext) auto
  have C: "tpub_core_finish rN ?u = tbind ?p (tpub_finish rN (rst True) (rto True) rraw ?Tl ?sb ?sv)"
    unfolding tpub_core_finish_def prod.case fst_conv snd_conv st to eid by (rule R.rcore_after_scale)
  have A: "simr (wpub_core_rel rN) (6 *m Kcore_cont Kscale_result)
      (tpub_core_finish rN (tval ?t)) (wpub_after_init TYPE('l) ?scale rN (length C) (tval ?t))"
    unfolding V C
    by (rule wpub_after_init_simr[OF cap R.tpub_rresult_positive], rule scale, rule F, assumption)
  show ?thesis by (rule wpub_core_run_simr[OF I A])
qed

lemmas wpub_core_run_concrete_llvm =
  llvm_costed_refinement[OF wpub_core_run_concrete_refine[to_hnr, unfolded APP_def PR_CONST_def]
     wpub_core_run_compact_simr[unfolded simr_def]]

end

lemmas [mikan_word_checks] =
  unbounded_compaction.wpub_core_run_compact_simr
  unbounded_compaction.wpub_core_run_concrete_llvm wfR2_Kscale_result



(* Source: CoreWork/Public_Core_Finish_Fit.thy *)
section \<open>Deriving all final Dijkstra and decoding word fits\<close>



context band_scaling_ram
begin

lemma wpub_finish_fit_from_budget:
  assumes Q: "tval rresult = Some q"
    and Tl: "length Tl = N" "\<forall>v<N. \<bar>Tl ! v\<bar> \<le> int MT"
    and B: "Bcore MT \<le> B" "B < max_snat LENGTH('l::len2)"
    and Dp: "(N + 4) * (max Sd QJ + 2) < max_snat LENGTH('l)"
      "2 * (length (to True) + 2) < max_snat LENGTH('l)"
  shows "wpub_finish_fit TYPE('l) (max Sd QJ) (N,length raw,sb,sv) (st True,to True,raw,Tl) q"
proof -
  have Bs: "Bsc \<le> B" using B(1) unfolding Bcore_def by linarith
  note RM = rresult_mag[OF Bs]
  obtain p where run: "fst (H.G.result band_tagged) = Some p" and qp: "q = price p"
    using rresult_spec(1) Q by (cases "fst (H.G.result band_tagged)") auto
  have lq: "length q = N" using qp by simp
  have mq: "mag q + 2 * N \<le> QJ" using RM(2)[OF Q] unfolding QJ_def .
  have nz: "0\<le>z" if edge: "(u,v,z)\<in>set(map (residue_graph.tilt p H.G.a) H.input)" for u v z
    by (rule H.G.final_lengths[where correct=band_tagged]; (rule band_sound | rule band_complete | fact run | fact edge | assumption)+)
  have pre: "nonnegative_csr N (st True) (to True) H.scaled (H.price p)"
  proof -
    have csr: "csr N (st True) (to True) H.scaled" using H.rows by (simp add: csr_def)
    have nonneg: "0\<le>red (to True) H.scaled (H.price p) u e" if "u<N" "e\<in>set(out_edges (st True) u)" for u e
    proof -
      have "(u,(to True)!e,red (to True) H.scaled (H.price p) u e)\<in>set(rarcs N (st True) (to True) H.scaled (H.price p))"
        unfolding in_rarcs using that by blast
      then show ?thesis unfolding H.heap_lengths by (rule nz)
    qed
    show ?thesis using nonneg csr H.G.src by (simp add: nonnegative_csr_def)
  qed
  let ?a = "(2::int) ^ sb"
  let ?g = "(2::int) ^ sv"
  let ?sc = "map ((*) ?a) raw"
  have pre': "nonnegative_csr N (st True) (to True) ?sc q" using pre qp aE by simp
  have ma: "mag ?a = 2^sh" by (rule mag_pow2_int)
  have S: "\<forall>e<length (to True). \<bar>?sc ! e\<bar> \<le> int Sd"
  proof (intro allI impI)
    fix e assume e: "e < length (to True)"
    then have er: "e < length raw" using length_raw by simp
    have r: "mag (raw ! e) \<le> mag raw" by (rule mag_list_elem) (use er in simp)
    have "mag (?sc ! e) = 2^sh * mag (raw ! e)" using er ma mag_mult_int[of ?a "raw ! e"] by simp
    also have "\<dots> \<le> Sd" unfolding Sd_def by (rule mult_le_mono2[OF r])
    finally have "mag (?sc ! e) \<le> Sd" .
    then show "\<bar>?sc ! e\<bar> \<le> int Sd" unfolding mag_int_le abs_le_iff by linarith
  qed
  have P: "\<forall>v<N. \<bar>q ! v\<bar> \<le> int QJ"
  proof (intro allI impI)
    fix v assume v: "v < N"
    have "mag (q ! v) \<le> mag q" by (rule mag_list_elem) (use v lq in simp)
    then have "mag (q ! v) \<le> QJ" using mq by linarith
    then show "\<bar>q ! v\<bar> \<le> int QJ" unfolding mag_int_le abs_le_iff by linarith
  qed
  have BD: "N * (Sd + 2) + 4 * QJ \<le> Bd" "N \<le> Bd" "mag (st True) \<le> Bd" unfolding Bd_def by simp_all
  note D = tdrun_mag[OF pre' S P BD]
  let ?s = "tval (tdrun N (st True) (to True) ?sc q)"
  obtain lab fin where dr: "drun N (st True) (to True) ?sc q = Some (lab, fin, [])"
    and inv: "dinv N (st True) (to True) ?sc q (lab, fin, [])" by (rule drun_final_unbounded[OF pre'])
  have sres: "?s = (lab, fin, [])" using tdrun_spec(1)[OF pre'] dr by simp
  have ll: "length lab = N" using dinv_facts(1)[OF inv] .
  have g4: "mag ?g \<le> 4 * N"
  proof -
    have "(2::nat) ^ sv \<le> 2 ^ H.G.H" by (rule power_increasing[OF saved_le[unfolded sv]]) simp
    moreover have "(2::nat) ^ H.G.H \<le> 4 * N" by (rule bits_pow_le[OF npos])
    ultimately show ?thesis unfolding mag_pow2_int by linarith
  qed
  have J: "2^sh \<le> Bsc"
  proof -
    have "(2::nat) ^ sh \<le> 2 ^ Sb.J" by (rule power_increasing) (use shE in simp_all)
    then show ?thesis unfolding Bsc_def by linarith
  qed
  have msc: "mag ?sc \<le> Sd"
  proof (rule mag_map_le)
    fix x assume x: "x \<in> set raw"
    have "mag x \<le> mag raw" by (rule mag_list_elem[OF x])
    then have m2: "2^sh * mag x \<le> Sd" unfolding Sd_def by (rule mult_le_mono2)
    show "mag (?a * x) \<le> Sd" unfolding mag_mult_int ma by (rule m2)
  qed
  have SdB: "Sd \<le> Bd"
  proof -
    have b: "Sd + 2 \<le> N * (Sd + 2)" using mult_le_mono1[of 1 N "Sd + 2"] npos by simp
    have a: "Sd \<le> N * (Sd + 2)" by (rule le_trans[OF le_add1 b])
    show ?thesis unfolding Bd_def by (rule le_trans[OF a]) simp
  qed
  let ?M = "max_snat LENGTH('l)"
  let ?C = "max Sd QJ"
  have signed: "z \<in> sints LENGTH('l)" if "mag (z::int) \<le> B" for z
    by (rule wsints) (use le_less_trans[OF that B(2)] in simp)
  have b0: "0 < length q" "0 < length Tl" using npos lq Tl(1) by simp_all
  have Sa: "(2::nat)^sb < ?M" by (rule le_less_trans[OF le_trans[OF J Bs] B(2)])
  have Sg: "(2::nat)^sv < ?M" using g4 B unfolding mag_pow2_int Bcore_def by linarith
  have shift: "e < LENGTH('l)" if "(2::nat)^e < ?M" for e
  proof -
    have "(2::nat)^e < 2^(LENGTH('l)-1)" using that unfolding max_snat_def .
    then have "e < LENGTH('l)-1" by simp
    then show ?thesis by presburger
  qed
  have shf: "sb < LENGTH('l)" "sv < LENGTH('l)" by (rule shift[OF Sa], rule shift[OF Sg])
  have DP: "wdpre TYPE('l) ?C N (st True) (to True) ?sc q"
    unfolding wdpre_def using pre' S P Dp by auto
  have sraw: "?a * z \<in> sints LENGTH('l)" if z: "z \<in> set raw" for z
  proof -
    have u: "mag z \<le> mag raw" by (rule mag_list_elem[OF z])
    have d: "mag (?a*z) \<le> Sd" unfolding mag_mult_int ma Sd_def by (rule mult_le_mono2[OF u])
    have Sdb: "Sd \<le> B" using SdB B(1) unfolding Bcore_def by linarith
    show ?thesis by (rule signed[OF le_trans[OF d Sdb]])
  qed
  have dec: "wfinish_decode_fit TYPE('l) (fst ?s,q,Tl) (sb,sv,?g,q!0,Tl!0) i"
    if i: "i<N" for i
  proof -
    let ?tr = "Tl ! i - Tl ! 0"
    let ?sum_lq = "fst ?s ! i + q ! i"
    let ?d = "?sum_lq - q ! 0"
    let ?y = "scale_div_pow2 ?d sb - ?tr"
    let ?x = "?g*scale_div_pow2 ?y sv"
    have u: "mag (Tl!i) \<le> MT" "mag (Tl!0) \<le> MT" by (rule mag_absI, use Tl(2) i npos in blast)+
    have v: "mag (q!i) \<le> QJ" "mag (q!0) \<le> QJ" by (rule mag_absI, use P i npos in blast)+
    have dl: "mag (fst ?s!i) \<le> Bd"
    proof -
      have "mag (lab!i) \<le> mag lab" by (rule mag_list_elem) (use i ll in simp)
      moreover have "mag lab \<le> Bd" using D(2) sres by simp
      ultimately show ?thesis using sres by simp
    qed
    have d0: "mag ?sum_lq \<le> Bd + QJ" by (rule le_trans[OF mag_add_le add_mono[OF dl v(1)]])
    have d: "mag ?d \<le> Bd + 2*QJ"
      unfolding mult_2 add.assoc[symmetric] by (rule le_trans[OF mag_diff_le add_mono[OF d0 v(2)]])
    have tr: "mag ?tr \<le> 2*MT" unfolding mult_2
      by (rule le_trans[OF mag_diff_le add_mono[OF u(1) u(2)]])
    have shr: "mag (scale_div_pow2 ?d sb) \<le> mag ?d"
      unfolding scale_div_pow2_def by (rule mag_div_int) simp
    have y: "mag ?y \<le> Bd + 2*QJ + 2*MT"
      using mag_diff_le[of "scale_div_pow2 ?d sb" ?tr] shr d tr by linarith
    have gg: "0 < ?g" by simp
    have xm: "mag ?x \<le> mag ?y + mag ?g"
      unfolding scale_div_pow2_def by (rule mag_mult_div_int[OF gg])
    have x: "mag ?x \<le> Bd + 2*QJ + 2*MT + 4*N" using xm y g4 by linarith
    have r: "mag (?tr+?x) \<le> Bd + 2*QJ + 4*MT + 4*N" using mag_add_le[of ?tr ?x] tr x by linarith
    have bounds: "mag ?sum_lq \<le> B" "mag ?d \<le> B" "mag ?tr \<le> B"
      "mag ?y \<le> B" "mag ?x \<le> B" "mag (?tr+?x) \<le> B"
      using B(1) d0 d tr y x r unfolding Bcore_def by linarith+
    have ix: "i < length (fst ?s)" "i < length q" "i < length Tl" using sres ll lq Tl(1) i by simp_all
    show ?thesis unfolding wfinish_decode_fit_def prod.case Let_def
      using ix shf signed[OF bounds(1)] signed[OF bounds(2)] signed[OF bounds(3)]
        signed[OF bounds(4)] signed[OF bounds(5)] signed[OF bounds(6)] by blast
  qed
  show ?thesis unfolding wpub_finish_fit_def prod.case Let_def
    using dec sraw DP b0 Sa Sg shf by blast
qed

end

ML_val \<open>writeln "Generic Dijkstra and decoder fit checked";\<close>

context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

text \<open>With the tighter Dijkstra parameter \<open>max R.Sd R.QJ\<close>, the
  Dijkstra width and the decoder's intermediates fit under the original
  quartic envelope. This does not use the Band cube.\<close>

lemma wpub_compact_finish_fit:
  assumes W: "wpub_budget n A < max_snat LENGTH('l::len2)"
    and Q: "tval R.rresult = Some q"
  shows "wpub_finish_fit TYPE('l) (max R.Sd R.QJ)
    (rN,length C,rH - S.H.G.saved,S.H.G.saved) (rst True,rto True,rraw,map rT [0..<rN]) q"
proof -
  let ?Y = rY
  let ?X = "wpub_size n A"
  let ?B = "wpub_budget n A"
  let ?M = "max_snat LENGTH('l)"
  let ?C = "max R.Sd R.QJ"
  let ?Tl = "map rT [0..<rN]"
  have N: "0 < rN" using ns(2) by simp
  have MT: "R.Bcore (2^rH) \<le> ?B" by (rule wpub_compact_linear_budgets(2))
  have Y: "1 \<le> ?Y" by simp
  have Y3: "1 \<le> ?Y^3" by (rule one_le_power[OF Y])
  have Y23: "?Y^2 \<le> ?Y^3" by (rule power_increasing[OF _ Y]) simp
  have Sd: "4*?Y^2 \<le> 16*?Y^3" by (rule mult_le_mono[OF _ Y23]) simp_all
  have MC: "?C \<le> 16*?Y^3"
    by (rule max.boundedI[OF le_trans[OF rcore_compact_budgets(5) Sd] rcore_compact_budgets(4)])
  have nY: "rN \<le> ?Y" by simp
  have Y2: "2 \<le> ?Y" by simp
  have fY: "4 \<le> 2*?Y" using mult_le_mono2[OF Y2, of "2::nat"] by simp
  have k3: "u+2*u = 3*u" for u :: nat
  proof -
    have "(1+2)*u = 1*u + 2*u" by (rule distrib_right)
    then show ?thesis by simp
  qed
  have "rN+4 \<le> ?Y + 2*?Y" by (rule add_mono[OF nY fY])
  also have "\<dots> = 3*?Y^1" by (simp only: k3 power_one_right)
  finally have np: "rN+4 \<le> 3*?Y^1" .
  have tY: "2 \<le> 2*?Y^3" using mult_le_mono2[OF Y3, of "2::nat"] by simp
  have c18: "16+2 = (18::nat)" by simp
  have "?C+2 \<le> 16*?Y^3 + 2*?Y^3" by (rule add_mono[OF MC tY])
  also have "\<dots> = 18*?Y^3" by (simp only: distrib_right[symmetric] c18)
  finally have cp: "?C+2 \<le> 18*?Y^3" .
  have dp: "(rN+4)*(?C+2) \<le> 54*?Y^4" by (rule pmul[OF np cp]) simp_all
  have dy: "54*?Y^4 \<le> ?B"
    by (rule mult_le_mono[OF _ power_mono[OF wpub_compact_input_sizes(3)]]) simp_all
  have F: "(rN+4)*(?C+2) < ?M" by (rule le_less_trans[OF le_trans[OF dp dy] W])
  have tm: "length (rto True) \<le> length A" by (rule le_trans[OF len_to wpub_compact_input_sizes(2)])
  have ta: "length A + 2 \<le> ?X" by presburger
  have e: "2*(length (rto True)+2) \<le> 2*?X"
    by (rule mult_le_mono2[OF le_trans[OF add_right_mono[OF tm] ta]])
  have a: "2*?X \<le> 512*?X" by (rule mult_le_mono1) simp
  have E: "2*(length (rto True)+2) \<le> 512*?X" by (rule le_trans[OF e a])
  have G: "2*(length (rto True)+2) < ?M" by (rule le_less_trans[OF le_trans[OF E wpub_budget_linear] W])
  let ?es = "arcs rN (rst True) (rto True) rraw"
  let ?c = "tval (tcert rN rH ?es)"
  have CM: "mag ?c \<le> 2^rH" using tcert_mag[of rN rH ?es] by blast
  note Cc = tcert[OF cert_ends N, of rH]
  have T: "length ?Tl = rN" by simp
  have L: "\<forall>v<rN. \<bar>?Tl!v\<bar> \<le> int (2^rH)"
  proof (intro allI impI)
    fix v assume v: "v < rN"
    have m: "mag (snd (snd ?c)) \<le> 2^rH" by (rule mag_snd_le[OF mag_snd_le[OF CM]])
    have l: "v < length (snd (snd ?c))" using Cc(2) v by simp
    have mv: "mag (snd (snd ?c) ! v) \<le> 2^rH" by (rule mag_nth_le[OF m l])
    have eq: "snd (snd ?c) ! v = rT v" using Cc(3) v by blast
    have abs: "\<bar>rT v\<bar> \<le> int (2^rH)" using mv unfolding eq mag_int_le abs_le_iff by linarith
    show "\<bar>?Tl!v\<bar> \<le> int (2^rH)" using abs v by simp
  qed
  have len: "length rraw = length C" by (simp only: length_map len_rid)
  show ?thesis unfolding len[symmetric]
    by (rule R.wpub_finish_fit_from_budget[OF Q T L MT W F G])
qed

end

lemmas [mikan_word_checks] =
  band_scaling_ram.wpub_finish_fit_from_budget
  unbounded_compaction.wpub_compact_finish_fit



(* Source: PublicFinal/Mikan_Spec.thy *)


abbreviation "Kmikan \<equiv> Kpub_entry (Kpub_core_run Kscale_result)"

lemma wfR2_Kmikan: "wfR2 Kmikan"
  by (rule wfR2_Kpub_entry[OF wfR2_Kpub_core_run[OF wfR2_Kscale_result]])

theorem mikan_public_simr:
  assumes m: "m = length A"
    and wide: "wpub_wide TYPE('l::len2) n A"
  shows "simr (wpub_entry_rel n) Kmikan (rpublic n A s) (wpub_mikan TYPE('l) n m s A)"
proof -
  have B: "wpub_budget n A < max_snat LENGTH('l)" by (rule wpub_wide_linear[OF wide])
  have old: "2 ^ 62 * (n + length A + mag A + 2) ^ 4 < max_snat LENGTH('l)"
    by (rule B)
  show ?thesis unfolding wpub_mikan_def
  proof (rule wpub_entry_simr[OF m old])
    fix ns assume C: "unbounded_compaction n A s ns"
    interpret U: unbounded_compaction n A s ns by (rule C)
    show "simr (wpub_core_rel (length ns)) (Kpub_core_run Kscale_result)
      (rcore_answer (weighted_records A ns) (length ns))
      (wpub_mikan_core TYPE('l) (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
      unfolding wpub_mikan_core_def
      by (rule U.wpub_core_run_compact_simr[OF wide]) (rule U.wpub_compact_finish_fit[OF B], assumption)
  qed
qed

lemmas mikan_public_llvm =
  llvm_costed_refinement[OF mikan_verified_refine[to_hnr, unfolded APP_def PR_CONST_def]
    mikan_public_simr[unfolded simr_def]]

lemma mikan_public_credit_bound:
  assumes I: "valid_unbounded_input n A s"
  shows "real (Sum_any (the_acost (ttime (rpublic n A s) *m Kmikan)))
    \<le> public_bound n (length A) (weight_bound A) * real (Sum_any (the_acost Kmikan))"
  unfolding sum_credits_mult of_nat_mult
  by (rule mult_right_mono[OF rpublic_word_ram(3)[OF I]]) simp

lemma mikan_public_observe:
  assumes P: "wpub_entry_rel n x (tval (rpublic n A s))"
  shows "wpub_observe x = band_public n A s"
    "fst x = wpub_result_tag (band_public n A s)"
    "wpub_observe x = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
    "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n \<and> length (snd (snd x)) = n"
  by (rule wpub_entry_public_result[OF P]; assumption)+

lemmas [mikan_word_checks] =
  mikan_verified_refine mikan_public_simr mikan_public_llvm
  mikan_public_observe mikan_public_credit_bound wfR2_Kmikan



(* Source: FrontWork/Public_Word_1024.thy *)
section \<open>A fixed wide instantiation for ordinary 64-bit graph input\<close>


lemma wpub_wide_1024_of_bounds:
  fixes A :: "arc list"
  assumes n: "n \<le> (2::nat)^64" and m: "length A \<le> (2::nat)^64"
    and g: "mag A \<le> (2::nat)^64"
  shows "wpub_wide TYPE(1024) n A"
proof -
  have two: "(2::nat) \<le> 2^64" by simp
  have "wpub_size n A \<le> (2::nat)^64 + 2^64 + 2^64 + 2^64"
    by (intro add_mono n m g two)
  also have "\<dots> < (2::nat)^67" by simp
  finally have X: "wpub_size n A < (2::nat)^67" .
  have B: "bits (wpub_size n A) \<le> 67" by (rule bits_le_of_less[OF X])
  have "190 + 12 * bits (wpub_size n A) \<le> 190 + 12 * 67"
    by (rule add_left_mono[OF mult_le_mono2[OF B]])
  also have "\<dots> \<le> LENGTH(1024)" by simp
  finally show ?thesis by (rule wpub_wide_from_bits)
qed

lemma wpub_mag_int64_input:
  fixes A :: "arc list"
  assumes I: "valid_unbounded_input n A s" and n: "n \<le> (2::nat)^64"
    and z: "\<And>u v z. (u,v,z) \<in> set A \<Longrightarrow> fits_signed_64_bits z"
  shows "mag A \<le> (2::nat)^64"
proof (unfold mag_list_le, intro ballI)
  fix a assume a: "a \<in> set A"
  obtain u v w where E: "a = (u,v,w)" by (cases a rule: prod_cases3)
  have arc: "(u,v,w) \<in> set A" by (rule a[unfolded E])
  have U: "u < n" "v < n" using I arc by (auto simp: valid_unbounded_input_def list_all_iff)
  have uv: "u \<le> (2::nat)^64" "v \<le> (2::nat)^64"
    using le_trans[OF less_imp_le[OF U(1)] n] le_trans[OF less_imp_le[OF U(2)] n] by simp_all
  have Z: "\<bar>w\<bar> \<le> (2::int)^63"
    using z[OF arc] by (simp add: fits_signed_64_bits_def abs_le_iff)
  have "mag w \<le> (2::nat)^63"
    unfolding mag_simps(2) using nat_mono[OF Z] by simp
  also have "\<dots> \<le> (2::nat)^64" by simp
  finally show "mag a \<le> (2::nat)^64" unfolding E using uv by simp
qed

lemma wpub_wide_1024_of_int64:
  fixes A :: "arc list"
  assumes I: "valid_unbounded_input n A s"
    and n: "n \<le> (2::nat)^64" and m: "length A \<le> (2::nat)^64"
    and z: "\<And>u v z. (u,v,z) \<in> set A \<Longrightarrow> fits_signed_64_bits z"
  shows "wpub_wide TYPE(1024) n A"
  by (rule wpub_wide_1024_of_bounds[OF n m wpub_mag_int64_input[OF I n z]])

lemmas [mikan_word_checks] =
  wpub_wide_1024_of_bounds wpub_wide_1024_of_int64



(* Source: PublicFinal/Mikan_1024.thy *)


lemma mikan_arc64_mag:
  fixes A :: "arc list"
  assumes W: "\<And>u v w. (u,v,w) \<in> set A \<Longrightarrow>
      u \<le> (2::nat)^64 \<and> v \<le> 2^64 \<and> fits_signed_64_bits w"
  shows "mag A \<le> (2::nat)^64"
proof (unfold mag_list_le, intro ballI)
  fix a assume a: "a \<in> set A"
  obtain u v w where E: "a = (u,v,w)" by (cases a rule: prod_cases3)
  have Z: "\<bar>w\<bar> \<le> (2::int)^63"
    using W[OF a[unfolded E]] by (simp add: fits_signed_64_bits_def abs_le_iff)
  have "mag w \<le> (2::nat)^63"
    unfolding mag_simps(2) using nat_mono[OF Z] by simp
  also have "\<dots> \<le> (2::nat)^64" by simp
  finally show "mag a \<le> (2::nat)^64" unfolding E using W[OF a[unfolded E]] by simp
qed

theorem mikan_public_1024_simr:
  assumes n: "n \<le> (2::nat)^64" and m: "m = length A" "m \<le> (2::nat)^64"
    and W: "\<And>u v w. (u,v,w) \<in> set A \<Longrightarrow>
      u \<le> (2::nat)^64 \<and> v \<le> 2^64 \<and> fits_signed_64_bits w"
  shows "simr (wpub_entry_rel n) Kmikan (rpublic n A src) (wpub_mikan TYPE(1024) n m src A)"
proof -
  have A: "length A \<le> (2::nat)^64" using m(2) unfolding m(1) .
  show ?thesis
    by (rule mikan_public_simr[OF m(1) wpub_wide_1024_of_bounds[OF n A mikan_arc64_mag[OF W]]])
qed

lemmas mikan_public_1024_llvm =
  llvm_costed_refinement[OF mikan_verified_refine[to_hnr, unfolded APP_def PR_CONST_def]
    mikan_public_1024_simr[unfolded simr_def]]

lemmas [mikan_word_checks] =
  mikan_public_1024_llvm



(* Source: PublicFinal/Mikan_Export_Word.thy *)


text \<open>The right-associated aggregate expected by the LLVM caller.
  This adapter adds no operations to the monadic solver.\<close>

definition mikan_word_abi where
  "mikan_word_abi p = (case p of (n,m,src,es) \<Rightarrow> mikan_verified_impl n m src es)"

lemma mikan_word_abi_apply:
  "mikan_word_abi (n,m,src,es) = mikan_verified_impl n m src es"
  by (simp only: mikan_word_abi_def prod.case)



(* Source: PublicFinal/Mikan_Export_ABI.thy *)


lemmas mikan_export_llvm = mikan_public_1024_llvm[
  unfolded uncurry_def prod.case, folded mikan_word_abi_apply]

ML_val \<open>
  val thm = @{thm mikan_export_llvm};
  val (_, command) = dest_comb (fst (dest_comb (HOLogic.dest_Trueprop (Thm.concl_of thm))));
  val _ =
    (case strip_comb command of
      (Const (c, _), [_]) =>
        if c = @{const_name mikan_word_abi} andalso null (Thm_Deps.all_oracles [thm])
        then writeln "The concrete 1024-bit export ABI correctness and time theorem is oracle-free"
        else error "Unexpected command or oracle dependency in export ABI theorem"
    | _ => error "Unexpected command form in export ABI theorem");
\<close>

text \<open>Check the listed results together so that intermediate checks do not
  force Isabelle to wait for the preceding proofs.\<close>

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms mikan_word_checks}) then ()
  else error "Oracle dependency in mikan_word_checks"
\<close>

end
