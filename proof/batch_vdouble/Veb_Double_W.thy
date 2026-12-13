section \<open>One doubling trial on two seeded traces\<close>
theory Veb_Double_W
  imports "Mikan_Batch_Vseed.Veb_Rows_W"
begin

type_synonym wvtrial = "wvote \<times> nat \<times> nat \<times> vworkspace"
abbreviation "wvtrial_assn TY \<equiv> vote_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a vworkspace_assn TY"

definition wvretry :: "wvtrial \<Rightarrow> (bool,ecost) nrest" where
  "wvretry x = (case x of ((again,h,o'),b,j,ws) \<Rightarrow> RETURN again)"

definition wvround :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wvtrial \<Rightarrow> (wvtrial,ecost) nrest" where
  "wvround TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua x = (case x of (a,b,j,ws) \<Rightarrow> doN {
    ((u,xs),(y,ys),w') \<leftarrow> wvreplay TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id b ua ws;
    wforget xs;
    wforget ys;
    v \<leftarrow> wbatch_vote u y;
    nb \<leftarrow> wbudget TY b T;
    RETURN (v,nb,b,w') })"

definition wvloop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wvtrial \<Rightarrow> (wvtrial,ecost) nrest" where
  "wvloop TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua x =
    monadic_WHILEIT (\<lambda>_. True) wvretry (wvround TY z w st1 to1 eid1 st2 to2 eid2 cst mass reader_mass bt params src_id T ua) x"

sepref_register wvretry "wvround TYPE('l::len2)" "wvloop TYPE('l::len2)"

sepref_def wvretry_impl is "wvretry" :: "(wvtrial_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wvretry_def by sepref

sepref_def wvround_impl is "uncurry16 (PR_CONST (wvround TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wvtrial_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wvtrial_assn TYPE('l)"
  unfolding PR_CONST_def wvround_def
  by sepref_solver

sepref_def wvloop_impl is "uncurry16 (PR_CONST (wvloop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k
    *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wvtrial_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wvtrial_assn TYPE('l)"
  unfolding PR_CONST_def wvloop_def
  by sepref_solver

abbreviation "Kvtrial \<equiv> Kvs (Kvprobe + Kvote)"
abbreviation "trial_spec P n \<equiv> vspec (Kvprobe + Kvote) P n"

lemma wfR2_Kvtrial: "wfR2 Kvtrial"
  by (rule wfR2_Kvs, simp add: wfR2_Kvprobe wfR2_Kvote)

lemma Kvtrial_parts: "Kvprobe \<le> Kvtrial" "Kvote \<le> Kvtrial" "cost ''icmp_sle'' 1 \<le> Kvtrial"
  by (rule acost_le_trans_nat[OF acost_le_add_nat Kvs_ops(1)],
      rule acost_le_trans_nat[OF acost_le_add_left Kvs_ops(1)],
      rule acost_le_trans_nat[OF _ Kvs_ops(1)], unfold Kvote_def,
      fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)

lemma vbudget:
  assumes fit: "h+h < max_snat LENGTH('l::len2)"
  shows "wbudget TYPE('l) h T \<le> trial_spec (\<lambda>x. x = min (h+h) T) 3"
proof -
  have n: "(3::nat) = 1+(1+(0+1))" by simp
  show ?thesis unfolding wbudget_def n
    apply (rule spec_assertK[OF fit])
    apply (rule spec_bindK[OF vsadd], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kvtrial_parts(3)]], hypsubst)
    by (rule vsif) (rule spec_retK; simp add: min_def)+
qed

context vseed_rows
begin

abbreviation "start_mass \<equiv> G.vol seed_ids"
abbreviation "pool_mass \<equiv> G.vol U"
abbreviation "win \<equiv> selected (S.choice True) (S.end_mass True) (S.choice False) (S.end_mass False)"
abbreviation "charge \<equiv> needed (S.choice True) (S.end_mass True) (S.choice False) (S.end_mass False)"
abbreviation "attempt h \<equiv> if charge \<le> h then Some win else None"
abbreviation "round_price \<equiv> (3722*b+126)*8"
abbreviation "args f TY \<equiv> f TY (vq_sentinel N) (bits N)
    (aug_offsets True) (aug_dest True) (aug_indices True)
    (aug_offsets False) (aug_dest False) (aug_indices False)
    (cst@[0]) aug_mass read_weights btab vparams N pool_mass ua"
abbreviation "run_trial TY \<equiv> args wvround TY"
abbreviation "run_loop TY \<equiv> args wvloop TY"

lemma mass_interval: "0 < start_mass" "start_mass \<le> charge" "charge \<le> pool_mass"
proof -
  have ends: "start_mass \<le> S.end_mass out" "S.end_mass out \<le> pool_mass" for out
    by (rule S.mass_bounds[unfolded original_volume[OF seeds] original_volume[OF subset_refl]])+
  show "0 < start_mass" using survive by (cases start_mass) auto
  show "start_mass \<le> charge" "charge \<le> pool_mass"
    by (rule needed_between[OF ends(1) ends(1) ends(2) ends(2)])+
qed

lemma trial_vote:
  assumes a: "record_ok True h x" and d: "record_ok False h y"
  shows "wbatch_vote (fst x) (fst y) \<le> trial_spec (\<lambda>r. vote_abs r = attempt h) 9"
  by (rule spec_weaken[OF wbatch_vote_spec[of "fst x" "fst y",
      unfolded a[THEN conjunct1] d[THEN conjunct1] batch_vote_at] costmult_mono_right[OF Kvtrial_parts(2)]])

lemma wvround_spec:
  assumes state: "vstate m t ws" and C: "vseed_const B m" and h: "start_mass \<le> h" "h \<le> pool_mass"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "t+2 < max_snat LENGTH('l)"
  shows "run_trial TYPE('l) (v,h,j',ws) \<le> trial_spec (\<lambda>s. vote_abs (fst s) = attempt h \<and>
    fst (snd s) = min (h+h) pool_mass \<and> fst (snd (snd s)) = h \<and>
    vstate m (Suc (Suc t)) (snd (snd (snd s)))) (round_price*h+12)"
proof -
  note scan = spec_weaken[OF wvreplay_spec[OF state C h fit] costmult_mono_right[OF Kvtrial_parts(1)]]
  have fits: "h+h < max_snat LENGTH('l)" using vseed_budget(1)[OF C h] cube_fit(3)[OF fit(1)] by arith
  have price: "round_price*h+12 = ((3722*b+126)*(8*h)) + (9+(3+0))" by (simp add: mult.assoc)
  show ?thesis unfolding wvround_def prod.case case_prod_unfold fst_conv snd_conv wforget_ret nres_bind_left_identity price
    apply (rule spec_bindK[OF scan])
    apply (elim conjE)
    apply (rule spec_bindK, rule trial_vote, (rule conjI; assumption)+)
    apply (rule spec_bindK[OF vbudget[OF fits]], hypsubst)
    apply (rule spec_retK)
    by (simp only: fst_conv snd_conv; blast)
qed

lemmas wvround_llvm =
  llvm_costed_refinement[OF wvround_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvround_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vseed_rows.wvround_llvm vseed_rows.wvreplay_llvm
      vswide.retained_block vswide.retained_light vswide.retained_full wfR2_Kvtrial})
  then () else error "Unexpected oracle in paired seeded searches"
\<close>

subsection \<open>The cost of doubling up to the first answer\<close>

lemma reserve_retry:
  fixes a b q T :: nat
  assumes ab: "a \<le> b" and small: "b < q" and cap: "q \<le> T"
  defines "j \<equiv> min (b+b) T"
  shows "a \<le> j" "j \<le> T" "j \<le> 2*q"
    "2*b + (if j < q then 8*q-2*j else 2*j) \<le> 8*q-2*b"
proof -
  have jb: "b \<le> j" and hi: "j \<le> b+b" unfolding j_def using small cap by simp_all
  show "a \<le> j" "j \<le> 2*q" using ab jb hi small by arith+
  show "j \<le> T" unfolding j_def by simp
  show "2*b + (if j < q then 8*q-2*j else 2*j) \<le> 8*q-2*b"
  proof (cases "j < q")
    case True
    then have eq: "j = b+b" using cap unfolding j_def by (simp add: min_def split: if_splits)
    have sum: "8*q-2*j+2*j = 8*q" by (use True in arith)
    have target: "2*b + (8*q-2*j) + 2*b = 8*q" using sum unfolding eq by (simp add: algebra_simps)
    show ?thesis unfolding if_P[OF True] by (subst le_diff_conv2, use small in arith) (simp only: target order_refl)
  next
    case False
    show ?thesis unfolding if_not_P[OF False] by (subst le_diff_conv2, use small in arith) (use hi small in arith)
  qed
qed

text \<open>Each iteration tries budget h in both directions. It spends
  two epochs and uses at most p times h plus a fixed number of
  instructions. The same reserve bounds the number of epochs and
  the sum of the budgets, including the final successful trial.\<close>

lemma vtrial_price:
  fixes p h x y :: nat
  assumes pos: "0 < h" and pay: "2*h+y \<le> x"
  shows "1+(0+((p*h+12+((p+7)*y+2))+1)) \<le> (p+7)*x+2"
proof -
  have "1+(0+((p*h+12+((p+7)*y+2))+1)) \<le> (p+7)*(2*h+y)+2"
    using pos by (simp only: distrib_left distrib_right mult.left_commute[of p 2]; arith)
  also have "\<dots> \<le> (p+7)*x+2" by (rule add_le_mono1[OF mult_le_mono2[OF pay]])
  finally show ?thesis .
qed

lemma wvretry_spec:
  "wvretry s \<le> trial_spec (\<lambda>x. x = (vote_abs (fst s) = None)) 0"
proof -
  obtain a h o' j k ws where s: "s=((a,h,o'),j,k,ws)" by (cases s) auto
  show ?thesis unfolding s wvretry_def prod.case
    by (rule spec_retK) (simp add: vote_abs_def split: if_splits)
qed

lemma wvexit:
  assumes ended: "vote_abs (fst s) \<noteq> None" and post: "P s"
  shows "monadic_WHILEIT (\<lambda>_. True) wvretry f s \<le> trial_spec P 2"
proof -
  have check: "wvretry s \<le> trial_spec (\<lambda>x. x = False) 0"
    using wvretry_spec[of s] by (simp only: ended simp_thms)
  have eq: "(2::nat) = 1+(0+(0+1))" by simp
  show ?thesis unfolding eq by (rule vsloop_step[where c=wvretry and s=s and go=False, OF check]) (simp_all add: post)
qed

lemma vtrial_steps:
  fixes h y n t W :: nat
  assumes "0 < h" "2*h+y \<le> n" "t+n < W"
  shows "t+2 < W" "y < n" "Suc (Suc t)+y \<le> t+n"
  using assms by arith+

context vseed_rows
begin

abbreviation "reserve h \<equiv> if h < charge then 8*charge-2*h else 2*h"
abbreviation "budget (s::wvtrial) \<equiv> fst (snd (snd s))"
abbreviation "scratch (s::wvtrial) \<equiv> snd (snd (snd s))"

definition complete :: "nat \<Rightarrow> nat \<Rightarrow> wvtrial \<Rightarrow> bool" where
  "complete m stamp s \<longleftrightarrow> vote_abs (fst s) = Some win \<and>
    charge \<le> budget s \<and> budget s \<le> pool_mass \<and> budget s \<le> 2*charge \<and>
    (\<exists>u\<le> stamp. vstate m u (scratch s))"

lemma complete_mono:
  "complete m x s \<Longrightarrow> x \<le> y \<Longrightarrow> complete m y s"
  unfolding complete_def by (meson order_trans)

lemma wvloop_bound:
  assumes C: "vseed_const B m" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and h: "start_mass \<le> h" "h \<le> pool_mass" "h \<le> 2*charge"
    and state: "vstate m t ws" "vote_abs v = None"
    and rem: "reserve h = n" "t+n < max_snat LENGTH('l)"
  shows "run_loop TYPE('l) (v,h,a,ws) \<le> trial_spec (complete m (t+n)) ((round_price+7)*n+2)"
  using h state rem
proof (induction n arbitrary: v h a t ws rule: less_induct)
  case (less n)
  let ?g = "min (h+h) pool_mass"
  let ?y = "if h < charge then reserve ?g else 0"
  have pos: "0 < h" by (rule less_le_trans[OF mass_interval(1) less.prems(1)])
  have pay: "2*h+?y \<le> n"
  proof (cases "h < charge")
    case True show ?thesis unfolding less.prems(6)[symmetric] if_P[OF True] by (rule reserve_retry(4)[OF less.prems(1) True mass_interval(3)])
  next
    case False show ?thesis unfolding less.prems(6)[symmetric] if_not_P[OF False] add_0_right by (rule order_refl)
  qed
  have small: "t+2 < max_snat LENGTH('l)" and smaller: "?y < n" "Suc (Suc t)+?y \<le> t+n"
    by (rule vtrial_steps[OF pos pay less.prems(7)])+
  note step = wvround_spec[OF less.prems(4) C less.prems(1,2) fit small, where v=v and j'=a]
  have further: "run_loop TYPE('l) s \<le> trial_spec (complete m (t+n)) ((round_price+7)*?y+2)"
    if result: "vote_abs (fst s) = attempt h \<and> fst (snd s) = ?g \<and>
         budget s = h \<and> vstate m (Suc (Suc t)) (scratch s)" for s
  proof -
    have st: "vstate m (Suc (Suc t)) (scratch s)" and vote: "vote_abs (fst s) = attempt h"
      and g: "fst (snd s) = ?g" and old: "budget s = h" using result by blast+
    show ?thesis
    proof (cases "h < charge")
      case retry: True
      have go: "vote_abs (fst s) = None" unfolding vote if_not_P[OF not_le[THEN iffD2, OF retry]] by (rule refl)
      note facts = reserve_retry[OF less.prems(1) retry mass_interval(3)]
      have space: "Suc (Suc t)+?y < max_snat LENGTH('l)"
        by (rule le_less_trans[OF smaller(2) less.prems(7)])
      have y: "reserve ?g = ?y" by (simp only: retry if_True)
      note call = less.IH[OF smaller(1) facts(1-3) st go y space, of "budget s"]
      have eq: "(fst s,?g,budget s,scratch s) = s" unfolding g[symmetric] by (simp only: prod.collapse)
      show ?thesis by (rule spec_postK[OF call[unfolded eq]]) (rule complete_mono[OF _ smaller(2)], assumption)
    next
      case ended: False
      have won: "vote_abs (fst s) = Some win" unfolding vote if_P[OF leI[OF ended]] by (rule refl)
      have post: "complete m (t+n) s" unfolding complete_def old
        by (intro conjI won leI[OF ended] less.prems(2,3) exI[of _ "Suc (Suc t)"] st)
          (use smaller(2) in arith)
      have stop: "vote_abs (fst s) \<noteq> None" unfolding won by simp
      show ?thesis unfolding wvloop_def if_not_P[OF ended] mult_zero_right add_0_left
        by (rule wvexit[where P="complete m (t+n)" and s=s, OF stop post])
    qed
  qed
  have check: "wvretry (v,h,a,ws) \<le> trial_spec (\<lambda>x. x = True) 0"
    using wvretry_spec[of "(v,h,a,ws)"] by (simp only: fst_conv less.prems(5) simp_thms)
  show ?case unfolding wvloop_def
    apply (rule spec_moreK[OF _ vtrial_price[OF pos pay]])
    apply (rule vsloop_step[where c=wvretry and s="(v,h,a,ws)" and go=True, OF check])
     apply (rule spec_bindK[OF step])
     apply (rule further[unfolded wvloop_def], assumption)
    by simp
qed

abbreviation "initial_trial ws \<equiv> ((True,False,False), start_mass, 0::nat, ws) :: wvtrial"

theorem wvloop_spec:
  assumes state: "vstate m t ws" and C: "vseed_const B m"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "t+8*charge < max_snat LENGTH('l)"
  shows "run_loop TYPE('l) (initial_trial ws) \<le>
    trial_spec (complete m (t+8*charge)) ((round_price+7)*(8*charge)+2)"
proof -
  have r: "reserve start_mass \<le> 8*charge" and lim: "start_mass \<le> 2*charge"
    using mass_interval(2) by (simp only: split: if_splits; arith)+
  have room: "t + reserve start_mass < max_snat LENGTH('l)"
    by (rule le_less_trans[OF add_le_mono[OF order_refl r] fit(2)])
  have go: "vote_abs (True,False,False) = None" by (simp add: vote_abs_def)
  note call = wvloop_bound[OF C fit(1) order_refl order_trans[OF mass_interval(2,3)] lim state go refl room, where a=0]
  show ?thesis by (rule spec_postK[OF spec_moreK[OF call add_le_mono1[OF mult_le_mono2[OF r]]]])
    (rule complete_mono[OF _ add_le_mono[OF order_refl r]], assumption)
qed

lemmas wvloop_llvm =
  llvm_costed_refinement[OF wvloop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvloop_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms vseed_rows.wvloop_llvm})
  then () else error "Unexpected oracle in the wide-search doubling loop"
\<close>

end
