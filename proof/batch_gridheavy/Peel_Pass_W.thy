section \<open>Scanning a range of shell indices\<close>
theory Peel_Pass_W
  imports "Mikan_Word_Ops.Trial_W"
begin

lemma ret_spec: "RETURNT a \<le> SPECT (emb (\<lambda>r. r = a) (lift_acost 0))"
  unfolding RETURNT_alt by (auto simp: le_fun_def emb'_def lift_acost_zero)

subsection \<open>Scanning for a small step of mass\<close>

text \<open>The radius \<open>hvr D hs i\<close>, and the scan \<open>gpass\<close> with the radii \<open>hvr D hs (m * i)\<close>. The
  scan state is \<open>(i, p, s, f)\<close>: the answer is \<open>Some i\<close> once the flag \<open>f\<close> is set.\<close>

definition whvr :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "whvr TY D hs i = doN {
     ASSERT (hs + i < max_snat LENGTH('l) \<and> D * (hs + i) < max_snat LENGTH('l));
     a \<leftarrow> SPECc2 ''add'' (+) hs i;
     x \<leftarrow> SPECc2 ''mul'' (*) D a;
     wdivz x hs }"

type_synonym wgs = "nat \<times> nat \<times> nat \<times> bool"

definition wgcond :: "nat \<Rightarrow> wgs \<Rightarrow> (bool, ecost) nrest" where
  "wgcond e x = (case x of (i, p, s, f) \<Rightarrow> doN {
     nf \<leftarrow> SPECc1 ''add'' Not f;
     c \<leftarrow> SPECc2 ''icmp_slt'' (<) i e;
     SPECc2 ''and'' (\<and>) nf c })"

definition wgrad :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat, ecost) nrest" where
  "wgrad TY D hs m i = doN {
     ASSERT (i + 1 < max_snat LENGTH('l) \<and> m * (i + 1) < max_snat LENGTH('l));
     i1 \<leftarrow> SPECc2 ''add'' (+) i 1;
     mi \<leftarrow> SPECc2 ''mul'' (*) m i1;
     rr \<leftarrow> whvr TY D hs mi;
     RETURN (i1, rr) }"

definition wghit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wgs, ecost) nrest" where
  "wghit th i i1 s p' s' = doN {
     d \<leftarrow> wsubz s' s;
     hit \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) d th;
     MIf hit (RETURN (i, p', s', True)) (RETURN (i1, p', s', False)) }"

definition wgbody :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wgs
    \<Rightarrow> (wgs, ecost) nrest" where
  "wgbody TY mass pts D hs m th x = (case x of (i, p, s, f) \<Rightarrow> doN {
     (i1, rr) \<leftarrow> wgrad TY D hs m i;
     (p', s') \<leftarrow> wadv TY mass pts rr (p, s);
     wghit th i i1 s p' s' })"

definition wgpass :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wgs \<Rightarrow> (wgs, ecost) nrest" where
  "wgpass TY mass pts D hs m th e x = monadic_WHILEIT (\<lambda>_. True) (wgcond e) (wgbody TY mass pts D hs m th) x"

sepref_register "whvr TYPE('l::len2)" wgcond "wgrad TYPE('l::len2)" wghit "wgbody TYPE('l::len2)" "wgpass TYPE('l::len2)"

abbreviation wgs_assn :: "'l::len2 itself \<Rightarrow> wgs \<Rightarrow> _ \<Rightarrow> assn" where
  "wgs_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a bool1_assn"

sepref_def whvr_impl is "uncurry2 (PR_CONST (whvr TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def whvr_def
  by sepref

sepref_def wgcond_impl is "uncurry wgcond"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wgs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wgcond_def
  by sepref

sepref_def wgrad_impl is "uncurry3 (PR_CONST (wgrad TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wgrad_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wghit_impl is "uncurry5 wghit"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wgs_assn TYPE('l)"
  unfolding wghit_def
  by sepref

sepref_def wgbody_impl is "uncurry6 (PR_CONST (wgbody TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wgs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wgs_assn TYPE('l)"
  unfolding PR_CONST_def wgbody_def
  by sepref

sepref_def wgpass_impl is "uncurry7 (PR_CONST (wgpass TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wgs_assn TYPE('l)"
  unfolding PR_CONST_def wgpass_def
  by sepref

subsection \<open>The scan for a small step of mass\<close>

definition gab :: "wgs \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option" where
  "gab x = (case x of (i, p, s, f) \<Rightarrow> (i, p, s, if f then Some i else None))"

text \<open>One step of \<open>gpass\<close> keeps \<open>GI\<close> and lowers the measure; the proof is the one inside
  \<open>gpass_spec\<close>.\<close>

lemma gbody_val:
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and I: "GI mass ps \<rho> \<theta> a e (i, p, s, None)"
  shows "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)))"
    "tval (gbody mass ps \<rho> \<theta> (i, p, s, None)) = (if prefix_weight mass ps (\<rho> (Suc i)) - s \<le> \<theta>
       then (i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), Some i)
       else (Suc i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), None))"
    "ttime (gbody mass ps \<rho> \<theta> (i, p, s, None)) = 13 + ttime (adv mass ps (\<rho> (Suc i)) (p, s))"
    "p \<le> length ps" "s = vol_pts mass (take p ps)" "p = cnt ps (\<rho> i)" "s = prefix_weight mass ps (\<rho> i)"
proof -
  have pk: "p = cnt ps (\<rho> i)" "s = prefix_weight mass ps (\<rho> i)" using I by (simp_all add: GI_def)
  have pc: "p \<le> cnt ps (\<rho> (Suc i))" using pk(1) cnt_mono[OF mono[of i]] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) prefix_weight_cnt by simp
  have cu: "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)))"
    using adv_spec(1)[OF pc sc] by simp
  show "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)))" by (rule cu)
  show "tval (gbody mass ps \<rho> \<theta> (i, p, s, None)) = (if prefix_weight mass ps (\<rho> (Suc i)) - s \<le> \<theta>
       then (i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), Some i)
       else (Suc i, cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)), None))"
    by (simp add: gbody_def cu)
  show "ttime (gbody mass ps \<rho> \<theta> (i, p, s, None)) = 13 + ttime (adv mass ps (\<rho> (Suc i)) (p, s))"
    by (simp add: gbody_def cu)
  show "p \<le> length ps" using pk(1) cnt_le by simp
  show "s = vol_pts mass (take p ps)" by (rule sc)
  show "p = cnt ps (\<rho> i)" "s = prefix_weight mass ps (\<rho> i)" by (rule pk(1), rule pk(2))
qed

lemma gbody_step:
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and I: "GI mass ps \<rho> \<theta> a e x" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) x"
  shows "GI mass ps \<rho> \<theta> a e (tval (gbody mass ps \<rho> \<theta> x)) \<and>
    (\<lambda>(i, p, s, res). (e - i) + (if res = None then 1 else 0 :: nat)) (tval (gbody mass ps \<rho> \<theta> x))
      < (\<lambda>(i, p, s, res). (e - i) + (if res = None then 1 else 0)) x"
proof -
  obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
  have rn: "res = None" "i < e" using live by (simp_all add: x)
  let ?wt = "\<lambda>i. prefix_weight mass ps (\<rho> i)" and ?ct = "\<lambda>i. cnt ps (\<rho> i)"
  let ?t = "\<lambda>i. ?wt (Suc i) - ?wt i \<le> \<theta>"
  have I': "GI mass ps \<rho> \<theta> a e (i, p, s, None)" using I by (simp add: x rn)
  note G = gbody_val[OF mono I']
  have pk: "a \<le> i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j" using I' by (simp_all add: GI_def)
  have ql: "?ct (Suc i) \<le> length ps" by (rule cnt_le)
  show ?thesis
  proof (cases "?t i")
    case True
    have v: "tval (gbody mass ps \<rho> \<theta> x) = (i, ?ct (Suc i), ?wt (Suc i), Some i)" using G(2) G(7) True by (simp add: x rn)
    show ?thesis unfolding v using pk rn(2) True ql by (simp add: GI_def x rn)
  next
    case False
    have v: "tval (gbody mass ps \<rho> \<theta> x) = (Suc i, ?ct (Suc i), ?wt (Suc i), None)" using G(2) G(7) False by (simp add: x rn)
    show ?thesis unfolding v using pk rn(2) False ql by (simp add: GI_def x rn(1) less_Suc_eq Suc_le_eq Suc_diff_Suc rn(2))
  qed
qed

lemma gpass_run:
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and I0: "GI mass ps \<rho> \<theta> a e x0"
  shows "while_option (\<lambda>(i, p, s, res). res = None \<and> i < e) (\<lambda>s. tval (gbody mass ps \<rho> \<theta> s)) x0 \<noteq> None"
proof -
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  let ?I = "GI mass ps \<rho> \<theta> a e"
  have "\<exists>s'. while_option ?b (\<lambda>s. tval (gbody mass ps \<rho> \<theta> s)) x0 = Some s'"
  proof (rule wf_while_option_Some[where P = ?I])
    show "wf {(t, s). (?I s \<and> ?b s) \<and> t = tval (gbody mass ps \<rho> \<theta> s)}"
      by (rule wf_subset[OF wf_measure[of "\<lambda>(i, p, s, res). (e - i) + (if res = None then 1 else 0)"]])
        (auto dest: gbody_step[where \<rho> = \<rho>, OF mono])
    show "?I (tval (gbody mass ps \<rho> \<theta> s))" if "?I s" "?b s" for s using gbody_step[where \<rho> = \<rho>, OF mono that] by blast
  qed (rule I0)
  then show ?thesis by auto
qed

definition blk_wr :: "(char list, nat) acost" where "blk_wr = cost ''add'' 1 + cost ''mul'' 1 + blk_dz"
definition blk_gr :: "(char list, nat) acost" where "blk_gr = cost ''add'' 1 + cost ''mul'' 1 + blk_wr"
definition blk_gh :: "(char list, nat) acost" where "blk_gh = blk_sz + cost ''icmp_sle'' 1 + cost ''if'' 1"
definition blk_gc :: "(char list, nat) acost" where "blk_gc = cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1"

lemma whvr_spec:
  assumes "hs + i < max_snat LENGTH('l::len2)" "D * (hs + i) < max_snat LENGTH('l)"
  shows "whvr TYPE('l) D hs i \<le> SPECT (emb (\<lambda>r. r = hvr D hs i) (lift_acost blk_wr))"
  unfolding whvr_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  subgoal
    apply (rule emb_leI)
    subgoal by (simp add: hvr_def)
    unfolding blk_wr_def blk_dz_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  using assms by simp_all

lemma wgrad_spec:
  assumes "Suc i < max_snat LENGTH('l::len2)" "m * Suc i < max_snat LENGTH('l)" "hs + m * Suc i < max_snat LENGTH('l)"
    "D * (hs + m * Suc i) < max_snat LENGTH('l)"
  shows "wgrad TYPE('l) D hs m i \<le> SPECT (emb (\<lambda>r. r = (Suc i, hvr D hs (m * Suc i))) (lift_acost blk_gr))"
proof -
  have W: "whvr TYPE('l) D hs (m * (i + 1)) \<le> SPECT (emb (\<lambda>r. r = hvr D hs (m * Suc i)) (lift_acost blk_wr))"
    using whvr_spec[of hs "m * Suc i" D] assms by simp
  show ?thesis
    unfolding wgrad_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF W])
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule emb_leI)
      subgoal by simp
      unfolding blk_gr_def blk_wr_def blk_dz_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    using assms by simp_all
qed

lemma wghit_spec:
  "wghit th i i1 s p' s' \<le> SPECT (emb (\<lambda>r. r = (if s' - s \<le> th then (i, p', s', True) else (i1, p', s', False))) (lift_acost blk_gh))"
  unfolding wghit_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wsubz_spec])
  apply hypsubst
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_gh_def blk_sz_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (simp; fail))+
  done

lemma wgcond_spec:
  "wgcond e (i, p, s, f) \<le> SPECT [(\<not> f \<and> i < e) \<mapsto> lift_acost blk_gc]"
  unfolding wgcond_def SPECc1_def SPECc2_def prod.case blk_gc_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma emb_pred_mono: "m \<le> SPECT (emb P c) \<Longrightarrow> (\<And>r. P r \<Longrightarrow> Q r) \<Longrightarrow> m \<le> SPECT (emb Q c)"
  by (erule order_trans) (auto simp: le_fun_def emb'_def)

lemma hvr_mono: "hvr D hs (m * i) \<le> hvr D hs (m * Suc i)"
  unfolding hvr_def by (intro div_le_mono mult_le_mono2) simp

text \<open>The word-size premises of a scan over the radii \<open>hvr D hs (m i)\<close>, \<open>i \<le> e\<close>: they hold
  when \<open>m e \<le> hs\<close> and \<open>D (hs + hs)\<close> fits.\<close>

lemma wgbody_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and m: "1 \<le> m" "m * e \<le> hs" and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K"
    and I: "GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t)" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) (gab t)"
  shows "simr (\<lambda>t' s'. s' = gab t' \<and> GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t')) K
     (gbody mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> (gab t)) (wgbody TYPE('l) mass pts D hs m \<theta> t)"
proof -
  let ?\<rho> = "\<lambda>i. hvr D hs (m * i)"
  have mono: "\<And>i. ?\<rho> i \<le> ?\<rho> (Suc i)" by (rule hvr_mono)
  obtain i p s f where t: "t = (i, p, s, f)" by (metis prod_cases4)
  have h0: "\<not> f" "i < e" using live by (simp_all add: t gab_def split: if_splits)
  have gt: "gab t = (i, p, s, None)" using h0 by (simp add: t gab_def)
  have I': "GI mass ps ?\<rho> \<theta> a e (i, p, s, None)" using I gt by simp
  note G = gbody_val[where \<rho> = ?\<rho>, OF mono I']
  let ?r = "hvr D hs (m * Suc i)"
  let ?c = "cnt ps ?r" and ?w = "prefix_weight mass ps ?r"
  have mi: "m * Suc i \<le> hs" using h0(2) m(2) mult_le_mono2[of "Suc i" e m] by simp
  have im: "Suc i \<le> m * Suc i" using mult_le_mono1[OF m(1), of "Suc i"] by simp
  have f1: "Suc i < max_snat LENGTH('l)" "m * Suc i < max_snat LENGTH('l)" "hs + m * Suc i < max_snat LENGTH('l)"
    using mi im F(2) by linarith+
  have "D * (hs + m * Suc i) \<le> D * (hs + hs)" using mi by (intro mult_le_mono2) simp
  then have f2: "D * (hs + m * Suc i) < max_snat LENGTH('l)" using F(1) by linarith
  note GR = wgrad_spec[OF f1 f2]
  let ?Ta = "ttime (adv mass ps ?r (p, s))"
  have AS: "wadv TYPE('l) mass pts ?r (p, s) \<le> SPECT (emb (\<lambda>y. y = (?c, ?w)) (lift_acost (?Ta *m Ka)))"
    using wadv_simr[OF P V G(4) G(5) B, where r = ?r] G(1) by (simp add: simr_def)
  note GH = wghit_spec[of \<theta> i "Suc i" s ?c ?w]
  let ?v = "if ?w - s \<le> \<theta> then (i, ?c, ?w, True) else (Suc i, ?c, ?w, False)"
  have W: "wgbody TYPE('l) mass pts D hs m \<theta> t \<le> SPECT (emb (\<lambda>r. r = ?v) (lift_acost (blk_gr + (?Ta *m Ka + blk_gh))))"
    unfolding t wgbody_def prod.case
    apply (rule spec_bind[OF GR])
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule spec_bind[OF AS])
    apply hypsubst
    apply (simp only: prod.case)
    by (rule GH)
  have post: "tval (gbody mass ps ?\<rho> \<theta> (gab t)) = gab r \<and> GI mass ps ?\<rho> \<theta> a e (gab r)" if r: "r = ?v" for r
  proof -
    have "tval (gbody mass ps ?\<rho> \<theta> (gab t)) = gab r" using G(2) r gt by (simp add: gab_def)
    moreover have "GI mass ps ?\<rho> \<theta> a e (tval (gbody mass ps ?\<rho> \<theta> (gab t)))"
      using gbody_step[where \<rho> = ?\<rho>, OF mono I live] by blast
    ultimately show ?thesis by simp
  qed
  have W2: "wgbody TYPE('l) mass pts D hs m \<theta> t \<le> SPECT (emb (\<lambda>r. tval (gbody mass ps ?\<rho> \<theta> (gab t)) = gab r
      \<and> GI mass ps ?\<rho> \<theta> a e (gab r)) (lift_acost (blk_gr + (?Ta *m Ka + blk_gh))))"
    by (rule emb_pred_mono[OF W post])
  have Cst: "blk_gr + (?Ta *m Ka + blk_gh) \<le> ttime (gbody mass ps ?\<rho> \<theta> (gab t)) *m K"
  proof -
    have "blk_gr + (?Ta *m Ka + blk_gh) \<le> 8 *m K + (?Ta *m K + 5 *m K)"
      by (intro acost_add_mono_nat costmult_mono_right le_nK K) simp_all
    also have "\<dots> = (8 + (?Ta + 5)) *m K" by (simp only: costmult_add_left)
    also have "\<dots> = ttime (gbody mass ps ?\<rho> \<theta> (gab t)) *m K" using G(3) gt by (intro arg_cong[where f = "\<lambda>x. x *m K"]) simp
    finally show ?thesis .
  qed
  show ?thesis unfolding simr_def by (rule spec_weaken[OF W2 Cst])
qed

lemma wgpass_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
    and m: "1 \<le> m" "m * e \<le> hs" and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K" "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> K" and wfK: "wfR2 K"
    and I0: "GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t0)"
  shows "simr (\<lambda>t s. s = gab t \<and> GI mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> a e (gab t)) K
     (gpass mass ps (\<lambda>i. hvr D hs (m * i)) \<theta> e (gab t0)) (wgpass TYPE('l) mass pts D hs m \<theta> e t0)"
proof -
  let ?\<rho> = "\<lambda>i. hvr D hs (m * i)"
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  have run: "while_option ?b (\<lambda>s. tval (gbody mass ps ?\<rho> \<theta> s)) (gab t0) \<noteq> None"
    by (rule gpass_run[where \<rho> = ?\<rho>, OF hvr_mono I0])
  have cond: "wgcond e t \<le> SPECT [?b (gab t) \<mapsto> lift_acost blk_gc]" for t
  proof -
    obtain i p s f where t: "t = (i, p, s, f)" by (metis prod_cases4)
    have eq: "?b (gab (i, p, s, f)) = (\<not> f \<and> i < e)" by (simp add: gab_def)
    show ?thesis unfolding t eq by (rule wgcond_spec)
  qed
  have cost: "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m K" by (rule le_nK[OF K(4)]) simp
  note T = twhile_simr[where \<alpha> = gab and W = "\<lambda>t. GI mass ps ?\<rho> \<theta> a e (gab t)" and c = 3 and b = ?b
      and f = "gbody mass ps ?\<rho> \<theta>" and cq = "wgcond e" and fq = "wgbody TYPE('l) mass pts D hs m \<theta>" and K = K,
      OF run I0 wfK cond wgbody_simr[OF P V B m F K(1-3)] cost]
  show ?thesis unfolding gpass_def wgpass_def by (rule T)
qed

lemma K_le_if: "(K :: (char list, nat) acost) \<le> K + cost ''if'' 1"
  by (rule acost_le_add_right_trans[OF acost_le_refl])

end
