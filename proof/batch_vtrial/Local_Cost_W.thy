section \<open>Budget doubling for a single centre\<close>
theory Local_Cost_W
  imports "Mikan_Batch_Vside.Veb_Pair_W" "Mikan_Batch_Grids.Capped_Geometry"
begin

hide_const (open) Correctness.cost

type_synonym vtrial_state = "nat \<times> nat \<times> wtr \<times> vworkspace"
abbreviation "vtrial_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a vdecision_assn TY"

definition wvtest :: "vtrial_state \<Rightarrow> (bool,ecost) nrest" where
  "wvtest state = (case state of (j,bud,(f,tail),X) \<Rightarrow> vtest j f)"

sepref_register wvtest
sepref_def wvtest_impl is "wvtest"
  :: "(vtrial_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wvtest_def by sepref_solver

definition wvretry :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> bool list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vtrial_state \<Rightarrow> (vtrial_state,ecost) nrest" where
  "wvretry TY cfg f g ua wa T s state = (case state of (j,bud,x,X) \<Rightarrow> doN {
     vdrop x;
     ((found,rest),Y) \<leftarrow> wvattempt TY cfg f g ua wa T s bud X;
     (i,next) \<leftarrow> vnext TY T j bud found;
     RETURN (i,next,(found,rest),Y) })"

sepref_register "wvretry TYPE('l::len2)"
sepref_def wvretry_impl is "uncurry7 (PR_CONST (wvretry TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vtrial_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vtrial_assn TYPE('l)"
  unfolding PR_CONST_def wvretry_def
  by sepref_solver

definition wvloop :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> bool list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vtrial_state \<Rightarrow> (vtrial_state,ecost) nrest" where
  "wvloop TY cfg f g ua wa T s state =
    monadic_WHILEIT (\<lambda>_. True) wvtest (wvretry TY cfg f g ua wa T s) state"

sepref_register "wvloop TYPE('l::len2)"
sepref_def wvloop_impl is "uncurry7 (PR_CONST (wvloop TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vtrial_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vtrial_assn TYPE('l)"
  unfolding PR_CONST_def wvloop_def
  by sepref_solver

definition wvstart :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wvstart TY cfg T s =
    (case cfg of (z,bits_key,cst,mass,bt,L,D,cap,gc) \<Rightarrow> doN {
       d \<leftarrow> mop_array_nth bt T;
       ASSERT (d+1 < max_snat LENGTH('l));
       j \<leftarrow> SPECc2 ''add'' (+) d 1;
       bud \<leftarrow> mop_array_nth mass s;
       RETURN (j,bud) })"

sepref_register "wvstart TYPE('l::len2)"
sepref_def wvstart_impl is "uncurry2 (PR_CONST (wvstart TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpair_assn TYPE('l)"
  unfolding PR_CONST_def wvstart_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wvtrial :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> bool list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vworkspace \<Rightarrow> (vdecision,ecost) nrest" where
  "wvtrial TY cfg f g ua wa T s X = doN {
       (j,bud) \<leftarrow> wvstart TY cfg T s;
       e \<leftarrow> mop_dempty (wpair_assn TY) TY;
       (k,i,x,Y) \<leftarrow> wvloop TY cfg f g ua wa T s
            (j,bud,(False,False,False,e,0,0,0,0),X);
       RETURN (x,Y) }"

sepref_register "wvtrial TYPE('l::len2)"
sepref_def wvtrial_impl is "uncurry7 (PR_CONST (wvtrial TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vdecision_assn TYPE('l)"
  unfolding PR_CONST_def wvtrial_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kvtrial :: "(char list,nat) acost" where
  "Kvtrial = Kvside + (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1) +
    (cost ''if'' 2 + cost ''mul'' 1 + cost ''sub'' 1 + cost ''icmp_sle'' 1) +
    cost ''call'' 1 + cost ''if'' 1 + mop_array_nth_cost + cost ''add'' 1 + cost'_narray_new 0"

lemma wfR2_Kvtrial: "wfR2 Kvtrial" by (simp add: Kvtrial_def wfR2_Kvside)

lemma Kvtrial_ops:
  "Kvside \<le> Kvtrial"
  "cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 \<le> Kvtrial"
  "cost ''if'' 2 + cost ''mul'' 1 + cost ''sub'' 1 + cost ''icmp_sle'' 1 \<le> Kvtrial"
  "cost ''call'' 1 \<le> Kvtrial" "cost ''if'' 1 \<le> Kvtrial" "mop_array_nth_cost \<le> Kvtrial"
  "cost ''add'' 1 \<le> Kvtrial" "cost'_narray_new 0 \<le> Kvtrial"
  unfolding Kvtrial_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "trial_cost P n \<equiv> SPECT (emb P (lift_acost (n *m Kvtrial)))"

subsection \<open>Accounting for the tests and the next budget\<close>

definition updated_trial where
  "updated_trial T j bud x Y = (if fst x then (j,bud,x,Y) else (j-1,min (2*bud) T,x,Y))"

lemma update_trial_spec:
  assumes fit: "2 < max_snat LENGTH('l::len2)" "2*bud < max_snat LENGTH('l)" "1 \<le> j"
    and post: "Q (updated_trial T j bud x Y)"
  shows "(case (x,Y) of ((found,rest),Z) \<Rightarrow> doN {
     (i,next) \<leftarrow> vnext TYPE('l) T j bud found;
     RETURN (i,next,(found,rest),Z) }) \<le> trial_cost Q (1+0)"
proof -
  obtain f r where x: "x=(f,r)" by (cases x)
  show ?thesis unfolding x prod.case
    apply (rule spec_bindK[OF spec_oneK[OF vnext_spec[OF fit] Kvtrial_ops(3)]], hypsubst)
    apply (cases f, simp only: if_True prod.case, rule spec_retK)
     apply (use post in \<open>simp add: x updated_trial_def\<close>)
    apply (simp only: if_False prod.case, rule spec_retK)
    by (use post in \<open>simp add: x updated_trial_def\<close>)
qed

context local_grid_ram
begin

abbreviation "vloop TY0 ua wa P s \<equiv>
  wvloop TY0 side_params (side_row True) (side_row False) ua wa (G.vol P) s"
abbreviation "vretry TY0 ua wa P s \<equiv>
  wvretry TY0 side_params (side_row True) (side_row False) ua wa (G.vol P) s"

definition step_post where
  "step_post P t U W s j bud state \<longleftrightarrow>
    (\<exists>x Y. pair_post P t U W s bud (x,Y) \<and> state = updated_trial (G.vol P) j bud x Y)"

lemma wvretry_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N"
    and bud: "bud \<le> G.vol P" and epoch: "t+2 < max_snat LENGTH('l)" and ok: "vq_local m t X"
    and j: "1 \<le> j"
  shows "vretry TYPE('l) ua wa P s (j,bud,old,X) \<le> trial_cost (step_post P t U W s j bud) (0+(pair_rate bud+(1+0)))"
proof -
  have size: "Suc (G.vol P) \<le> H" by (rule bconst_TB[OF bounds(1) order_trans[OF G.vol_mono[OF P subset_refl] Tm]])
  have fit: "2 < max_snat LENGTH('l)" "2*bud < max_snat LENGTH('l)" using shape_cube_fit(1)[OF word(1)] bud size by arith+
  note pair = wvattempt_spec[OF P U s ua wa bud epoch ok]
  show ?thesis unfolding wvretry_def prod.case
    apply (rule spec_bindK[OF vdrop_spec], hypsubst)
    apply (rule spec_bindK[OF spec_weaken[OF pair costmult_mono_right[OF Kvtrial_ops(1)]]])
    subgoal premises hit for _ y
    proof -
      obtain x Y where y: "y=(x,Y)" by (cases y)
      have q: "step_post P t U W s j bud (updated_trial (G.vol P) j bud x Y)"
        unfolding step_post_def by (rule exI[of _ x], rule exI[of _ Y], rule conjI[OF hit[unfolded y] refl])
      note step = update_trial_spec[where Q="step_post P t U W s j bud", OF fit j q]
      show ?thesis unfolding y using step by (cases x) (simp only: prod.case)
    qed
    done
qed

lemma local_loop_rule:
  assumes step: "\<not>fst x \<and> 0<j \<Longrightarrow> bindT (vretry TYPE('l) ua wa P s (j,bud,x,X)) (vloop TYPE('l) ua wa P s)
      \<le> trial_cost Q n"
    and exit: "\<not>(\<not>fst x \<and> 0<j) \<Longrightarrow> Q (j,bud,x,X)"
  shows "vloop TYPE('l) ua wa P s (j,bud,x,X) \<le> trial_cost Q (1+(1+(n+1)))"
proof -
  have test: "wvtest (j,bud,x,X) \<le> trial_cost (\<lambda>r. r = (\<not>fst x \<and> 0<j)) 1"
    by (cases x, simp only: wvtest_def prod.case fst_conv, rule spec_oneK[OF vtest_spec Kvtrial_ops(2)])
  have call: "SPECT [() \<mapsto> cost ''call'' 1] \<le> trial_cost (\<lambda>x. x=()) 1"
    by (rule spec_oneK[OF _ Kvtrial_ops(4)]) (simp add: lift_acost_cost one_enat_def SPECT_single_emb')
  show ?thesis unfolding wvloop_def
    apply (subst monadic_WHILEIT_unfold)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_assertK, simp)
    apply (rule spec_bindK[OF test], hypsubst)
    apply (rule mif_K[OF _ _ Kvtrial_ops(5)])
     apply (rule step[unfolded wvloop_def], assumption)
    by (rule spec_retK, rule exit, assumption)
qed

lemma local_step_price:
  fixes bud n :: nat
  assumes bud: "1 \<le> bud"
  shows "1+(1+((0+(pair_rate bud+(1+0)))+n+1)) \<le> 7900*(2*bud)+n"
  using bud by (simp only: algebra_simps; linarith)

end

subsection \<open>The sum over the unsuccessful budgets\<close>

lemma vdecision_expand:
  assumes "vdecision_ok P n answer x" "n \<le> n'"
  shows "vdecision_ok P n' answer x"
  using assms unfolding vdecision_ok_def by (meson order_trans)

context local_grid_ram
begin

definition trial_post where
  "trial_post P t bill0 answer result \<longleftrightarrow> (case result of (x,Y) \<Rightarrow>
    vdecision_ok P (bill0 div 2) (Some answer) x \<and>
    (\<exists>u. t \<le> u \<and> u \<le> t+bill0 \<and> vq_local m u Y))"

definition loop_post where
  "loop_post P t bill0 answer state \<longleftrightarrow> (case state of (j,bud,x,Y) \<Rightarrow>
    trial_post P t bill0 answer (x,Y))"

lemma loop_post_extend:
  assumes old: "loop_post P (t+2) rest answer state" and bud: "1 \<le> bud"
  shows "loop_post P t (2*bud+rest) answer state"
proof -
  obtain j v x Y where state: "state=(j,v,x,Y)" by (cases state)
  note post = old[unfolded state loop_post_def trial_post_def prod.case]
  have size: "rest div 2 \<le> (2*bud+rest) div 2" by (rule div_le_mono) simp
  obtain u where u: "t+2 \<le> u" "u \<le> t+2+rest" "vq_local m u Y" using post by blast
  show ?thesis unfolding state loop_post_def trial_post_def prod.case
    by (rule conjI[OF vdecision_expand[OF conjunct1[OF post] size]], rule exI[of _ u])
       (use u bud in auto)
qed

lemma stop_on_hit:
  assumes f: "fst x" and post: "Q (j,bud,x,X)"
  shows "vloop TYPE('l) ua wa P s (j,bud,x,X) \<le> trial_cost Q 3"
  by (rule spec_moreK, rule local_loop_rule[where n=0]) (use f post in auto)

lemma local_loop_budget:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N"
    and bud: "1 \<le> bud" "bud \<le> G.vol P"
    and epoch: "t+bill0 < max_snat LENGTH('l)" and ok: "vq_local m t X"
    and old: "\<not>fst x"
    and run: "double_until (G.vol P) ((\<lambda>n. vattempt P U W s n)) j bud = (Some answer,bfinal,bill0)"
  shows "vloop TYPE('l) ua wa P s (j,bud,x,X) \<le>
    trial_cost (loop_post P t bill0 answer) (7900*bill0+3)"
  using bud epoch ok old run
proof (induction j arbitrary: bud t bill0 X x bfinal)
  case 0 then show ?case by simp
next
  case (Suc j)
  note bud = Suc.prems(1,2)
  note run = Suc.prems(6)
  let ?T = "G.vol P"
  let ?a = "\<lambda>n. vattempt P U W s n"
  let ?new = "min (2*bud) ?T"
  let ?rest = "bill0-2*bud"
  have bill0: "2*bud \<le> bill0" using run by (simp split: option.splits prod.splits)
  have time: "t+2 < max_snat LENGTH('l)" using Suc.prems(3) bill0 bud(1) by arith
  note step = wvretry_spec[OF P U s ua wa bud(2) time Suc.prems(4), where j="Suc j" and old=x]
  let ?goal = "loop_post P t bill0 answer"
  have cont: "vloop TYPE('l) ua wa P s state \<le> trial_cost ?goal (7900*?rest+3)"
    if branch: "step_post P t U W s (Suc j) bud state" for state
  proof -
    obtain y Y where pair: "pair_post P t U W s bud (y,Y)"
      and update: "state=updated_trial ?T (Suc j) bud y Y" using branch unfolding step_post_def by blast
    note dec = conjunct1[OF pair[unfolded pair_post_def prod.case]]
    note mem = conjunct2[OF pair[unfolded pair_post_def prod.case]]
    note flag = vdecision_flag[OF dec]
    show ?thesis
    proof (cases "?a bud")
      case hit: (Some r)
      have yes: "fst y" using flag hit by simp
      have eq: "r=answer" "bill0=2*bud" using run hit by simp_all
      have state: "state=(Suc j,bud,y,Y)" by (simp only: update updated_trial_def if_P[OF yes])
      have post: "?goal (Suc j,bud,y,Y)"
        unfolding loop_post_def trial_post_def prod.case
        apply (rule conjI)
         apply (use dec in \<open>simp add: hit eq\<close>)
        by (rule exI[of _ "t+2"], use mem bud(1) eq(2) in auto)
      show ?thesis unfolding state by (rule spec_moreK[OF stop_on_hit[where Q="?goal", OF yes post]]) simp
    next
      case miss: None
      have no: "\<not>fst y" using flag miss by simp
      have state: "state=(j,?new,y,Y)" unfolding update updated_trial_def using no by simp
      obtain a l n where rec: "double_until ?T ?a j ?new = (a,l,n)" by (cases "double_until ?T ?a j ?new")
      have a: "a=Some answer" "l=bfinal" "bill0=2*bud+n" using run miss rec by simp_all
      have size: "1 \<le> ?new" "?new \<le> ?T" using bud by arith+
      have room: "t+2+n < max_snat LENGTH('l)" using a(3) bud(1) Suc.prems(3) by arith
      note rec' = Suc.IH[OF size room mem no rec[unfolded a(1,2)]]
      have rest: "?rest=n" using a(3) by arith
      show ?thesis unfolding state rest unfolding a(3)
        by (rule spec_postK[OF rec'], rule loop_post_extend[OF _ bud(1)], assumption)
    qed
  qed

  let ?n = "7900*?rest+3"
  have total: "7900*(2*bud)+?n = 7900*bill0+3"
  proof -
    have eq: "2*bud+?rest=bill0" using bill0 by arith
    show ?thesis by (simp only: add.assoc[symmetric] distrib_left[symmetric] eq)
  qed
  note price = local_step_price[OF bud(1),where n="?n", unfolded total]
  show ?case
    apply (rule spec_moreK[OF _ price])
    apply (rule local_loop_rule)
     apply (rule spec_bindK[OF step], simp, rule cont, assumption)
    using Suc.prems(5) by simp
qed

lemma wvstart_spec:
  assumes P: "P \<subseteq> V" and s: "s \<in> P"
  shows "wvstart TYPE('l) side_params (G.vol P) s \<le>
    trial_cost (\<lambda>r. r=(Suc (bits (G.vol P)),G.vol {s})) (1+(1+(1+0)))"
proof -
  have T: "G.vol P \<le> Tm" by (rule order_trans[OF G.vol_mono[OF P subset_refl] Tm])
  have bt: "G.vol P < length btab" using T table by arith
  have one: "s < length mass" using s P region by (auto simp: mass_len)
  have fit: "bits (G.vol P)+1 < max_snat LENGTH('l)"
    using bits_le[of "G.vol P"] bconst_TB[OF bounds(1) T] shape_cube_fit(1)[OF word(1)] by arith
  show ?thesis unfolding wvstart_def prod.case
    apply (rule spec_bindK[OF nth_K[OF bt Kvtrial_ops(6), unfolded btab[OF T]]], hypsubst)
    apply (rule spec_assertK, rule fit)
    apply (rule spec_bindK[OF specc2_K[OF Kvtrial_ops(7)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF one Kvtrial_ops(6)]], hypsubst)
    by (rule spec_retK, simp add: G.vol_def)
qed

lemma local_run_eq:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
  shows "double_until (G.vol P) (\<lambda>n. vattempt P U W s n) (Suc (bits (G.vol P))) (G.vol {s}) =
    (Some (cap_budget_trial P U W s),fst (snd (cap_run P U W s)),cap_spent P U W s)"
proof -
  interpret C: band_doubling "G.vol P" "at_cap_grid P U W s" "\<lambda>A _. settled_limit P A" by (rule cap_budget_instance[OF P U s])
  let ?v = "G.vol {s}"
  let ?T = "G.vol P"
  have one: "1 \<le> ?v" by (rule G.vol_pos) (use U s P in blast)+
  have whole: "?v \<le> ?T" by (rule G.vol_mono[OF _ P]) (use U s in blast)
  have fuel: "?T \<le> ?v*2^bits ?T"
    using less_two_power_bits[of ?T] mult_le_mono1[OF one, of "2^bits ?T"]
    by (simp only: mult_1; arith)
  have same: "cap_run P U W s = C.run (Suc (bits ?T)) ?v" by (simp add: cap_run_def C.run_def)
  obtain r last n where run: "cap_run P U W s = (Some r,last,n)"
    using C.run_post[OF one whole fuel] unfolding same[symmetric] by blast
  show ?thesis by (simp only: cap_run_def[symmetric] cap_budget_trial_def run fst_conv snd_conv option.case)
qed

text \<open>The budget charged here includes both directions on every attempt.
  Its half bounds the number of retained records. The epoch advances on
  both searches, so even a failed attempt is covered by the same sum.\<close>

theorem wvtrial_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N"
    and epoch: "t + cap_spent P U W s < max_snat LENGTH('l)" and ok: "vq_local m t X"
  shows "wvtrial TYPE('l) side_params (side_row True) (side_row False) ua wa (G.vol P) s X \<le>
    trial_cost (trial_post P t (cap_spent P U W s) (cap_budget_trial P U W s))
      (7900*cap_spent P U W s + 7)"
proof -
  let ?pay = "cap_spent P U W s"
  let ?x = "(False,False,False,[],0,0,0,0)::wtr"
  have single: "{s} \<subseteq> P" using U s by blast
  have head: "s \<in> P" using single by simp
  have bud: "1 \<le> G.vol {s}" "G.vol {s} \<le> G.vol P"
    by (rule G.vol_pos[OF subset_trans[OF single P]], simp, rule G.vol_mono[OF single P])
  have miss: "\<not> fst ?x" by simp
  have empty: "mop_dempty (wpair_assn TYPE('l)) TYPE('l) \<le> trial_cost (\<lambda>r. r=[]) 1"
    by (rule spec_oneK[OF _ Kvtrial_ops(8)]) (simp add: mop_dempty_def)
  note run = local_loop_budget[OF P U s ua wa bud epoch ok miss local_run_eq[OF P U s]]
  have total: "7900*?pay + 7 = (1+(1+(1+0))) + (1+((7900*?pay+3)+0))" by arith
  show ?thesis unfolding wvtrial_def total
    apply (rule spec_bindK[OF wvstart_spec[OF P head]], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF empty], hypsubst)
    apply (rule spec_bindK[OF run])
    apply (simp only: case_prod_unfold loop_post_def, rule spec_retK, assumption)
    done
qed

lemmas wvtrial_llvm =
  llvm_costed_refinement[OF wvtrial_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvtrial_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms local_grid_ram.wvattempt_llvm local_grid_ram.local_loop_budget
      local_grid_ram.wvstart_spec local_grid_ram.local_run_eq local_grid_ram.wvtrial_llvm})
  then () else error "Unexpected oracle in Local_Cost_W"
\<close>

end
