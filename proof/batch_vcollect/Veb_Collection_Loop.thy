section \<open>All local trials with one workspace\<close>
theory Veb_Collection_Loop
  imports Veb_Collection "Mikan_Batch_Vtrial.Local_Cost_W"
begin

text \<open>The prefix contains cuts from both directions. Its length is
  the number of used slots. All its records are charged even when
  the other direction wins or a later centre is heavy.\<close>

lemma cuts_ok_length:
  "cuts_ok nc cs zs \<Longrightarrow> length zs = nc"
  by (simp add: cuts_ok_def min_def)

context local_grid_ram
begin

abbreviation "vc_run TY0 P Ps \<equiv> vcloop TY0 (wvtrial TY0) P Ps"
abbreviation "vc_acc zs a \<equiv> map_option (fold vcjoin zs) a"

lemma vc_terminal:
  assumes sub: "U \<subseteq> P" "W \<subseteq> P" and rr: "vcreg U W regs"
    and epoch: "t0 \<le> t" "t \<le> t0+al" "vq_local m t X"
    and cuts: "cuts_ok nc cs zs" "nc \<le> n"
    and good: "\<forall>z\<in>set zs. rgood P z" "2*sum_list (map rsize zs) \<le> al"
    and fk: "fkab fk sc = Some base" "fk \<le> 4"
    and heavy: "\<And>s. base = Some (RCenter s) \<Longrightarrow> s \<in> P \<and> 2*G.vol P \<le> al"
    and ans: "\<And>ua wa. marked ua = U \<Longrightarrow> marked wa = W \<Longrightarrow> map_option (rcabs ua wa) base = result"
  shows "vc_final P al n (length cs) t0 (vc_acc zs result) (i,regs,X,cs,nc,fk,sc)"
proof -
  obtain ua wa where rr': "regs=(ua,wa,G.vol U,G.vol W)" "marked ua=U" "marked wa=W"
    "length ua=N" "length wa=N" using rr by (cases regs) (auto simp: vcreg_def)
  have len: "length zs \<le> n" by (simp add: cuts_ok_length[OF cuts(1)] cuts(2))
  have more: "collect_more P al n P P (map_option (fold rj zs) base)"
  proof (cases base)
    case None then show ?thesis by (simp add: collect_more_def)
  next
    case (Some y)
    show ?thesis
    proof (cases y)
      case (RCenter s)
      have "s \<in> P \<and> 2*G.vol P \<le> al" by (rule heavy) (simp only: Some RCenter)
      then show ?thesis by (simp add: Some RCenter fold_rj_center collect_more_def)
    next
      case (RSide side xs)
      have "xs=[]" using fk(1) unfolding Some RSide fkab_def by (auto split: if_splits)
      then show ?thesis using vc_more[OF good len, where sd=side] unfolding Some RSide by simp
    qed
  qed
  show ?thesis unfolding vc_final_def
    apply (rule exI[of _ i], rule exI[of _ ua], rule exI[of _ wa], rule exI[of _ X],
      rule exI[of _ cs], rule exI[of _ nc], rule exI[of _ fk], rule exI[of _ sc], rule exI[of _ t],
      rule exI[of _ zs], rule exI[of _ base])
    using epoch cuts good fk sub more
    by (simp add: rr' vc_fold ans[OF rr'(2,3)])
qed

lemma vc_finish:
  assumes sub: "U \<subseteq> P" "W \<subseteq> P" and rr: "vcreg U W regs"
    and epoch: "t0 \<le> t" "t \<le> t0+al" "vq_local m t X"
    and cuts: "cuts_ok nc cs zs" "nc \<le> n"
    and good: "\<forall>z\<in>set zs. rgood P z" "2*sum_list (map rsize zs) \<le> al"
    and it: "i+length ss=n"
    and gate: "vcgate (G.vol P) n i (G.vol U) (G.vol W) = z" "z \<noteq> 0"
  shows "vc_final P al n (length cs) t0 (vc_acc zs (vc_answer P ss U W)) (i,regs,X,cs,nc,z,0)"
proof -
  note finish = vc_terminal[OF sub rr epoch cuts good, where fk=z and sc=0]
  consider (left) "4*G.vol U \<le> 3*G.vol P" "z=3"
    | (right) "\<not>4*G.vol U \<le> 3*G.vol P" "4*G.vol W \<le> 3*G.vol P" "z=4"
    | (last) "\<not>4*G.vol U \<le> 3*G.vol P" "\<not>4*G.vol W \<le> 3*G.vol P" "ss=[]" "z=1"
  proof (cases "4*G.vol U \<le> 3*G.vol P")
    case True
    show thesis by (rule left[OF True]) (use True gate(1) in \<open>simp add: vcgate_def\<close>)
  next
    case False
    note no = False
    show thesis
    proof (cases "4*G.vol W \<le> 3*G.vol P")
      case True
      show thesis by (rule right[OF no True]) (use no True gate(1) in \<open>simp add: vcgate_def\<close>)
    next
      case False
      have n: "n \<le> i" using gate no False by (simp add: vcgate_def split: if_splits)
      have "length ss = 0" using n it by arith
      then have empty: "ss=[]" by simp
      show thesis by (rule last[OF no False empty]) (use no False n gate(1) in \<open>simp add: vcgate_def\<close>)
    qed
  qed
  then show ?thesis
  proof cases
    case left
    show ?thesis
      by (rule finish[where base="Some (RSide True [])"]; cases ss; simp add: left fkab_def rcabs_def)
  next
    case right
    show ?thesis
      by (rule finish[where base="Some (RSide False [])"]; cases ss; simp add: right fkab_def rcabs_def)
  next
    case last
    show ?thesis
      by (rule finish[where base=None]; simp add: last fkab_def)
  qed
qed

end

subsection \<open>One step, including the call to the timed trial\<close>

context local_grid_ram
begin

abbreviation "vc_after TY0 P Ps Q later \<equiv> \<lambda>y. vc_run TY0 P Ps y \<le> vc_spec Kvtrial Q later"

lemma vc_next:
  assumes P: "P \<subseteq> V" "set Ps \<subseteq> P" "length Ps < max_snat LENGTH('l)"
    and sub: "U \<subseteq> P" "W \<subseteq> P" and rr: "vcreg U W regs"
    and gate: "vcgate (G.vol P) (length Ps) i (G.vol U) (G.vol W) = z"
    and stop: "z \<noteq> 0 \<Longrightarrow> vc_after TYPE('l) P Ps Q later (i,regs,X,cs,nc,z,0)"
    and skip: "z=0 \<Longrightarrow> Ps!i \<notin> U \<inter> W \<Longrightarrow> vc_after TYPE('l) P Ps Q later (Suc i,regs,X,cs,nc,0,0)"
    and hit: "\<And>ua wa. z=0 \<Longrightarrow> Ps!i \<in> U \<inter> W \<Longrightarrow> marked ua=U \<Longrightarrow> length ua=N \<Longrightarrow>
       marked wa=W \<Longrightarrow> length wa=N \<Longrightarrow>
       bindT (wvtrial TYPE('l) side_params (side_row True) (side_row False) ua wa (G.vol P) (Ps!i) X)
        (wvcput TYPE('l) N side_params (Suc i) (Ps!i) regs cs nc) \<le> vc_spec Kvtrial (vc_after TYPE('l) P Ps Q later) p"
    and price: "3 + (17+p) + later \<le> fee"
  shows "vc_run TYPE('l) P Ps (i,regs,X,cs,nc,0,0) \<le> vc_spec Kvtrial Q fee"
  apply (rule spec_moreK[OF _ price])
  apply (rule vc_step[where R="vc_after TYPE('l) P Ps Q later"])
   apply (rule wvcbody_spec[OF P sub rr gate])
     apply (rule stop, assumption)
    apply (rule skip; assumption)
   apply (rule hit; assumption)
  by assumption

lemma vc_trial_call:
  assumes P: "P \<subseteq> V" and sub: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and ua: "marked ua=U" "length ua=N" and wa: "marked wa=W" "length wa=N"
    and rr: "vcreg U W regs" and cuts: "cuts_ok nc cs zs" "nc < length cs" "length cs < max_snat LENGTH('l)"
    and pay: "cap_spent P U W s = pay" and epoch: "t+pay < max_snat LENGTH('l)" "vq_local m t X"
    and heavy: "\<And>Y u. cap_budget_trial P U W s = Band_Heavy \<Longrightarrow> t \<le> u \<Longrightarrow> u \<le> t+pay \<Longrightarrow>
         vq_local m u Y \<Longrightarrow> Q (j,regs,Y,cs,nc,2,s)"
    and light: "\<And>Y u out A B Z y. cap_budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> t \<le> u \<Longrightarrow> u \<le> t+pay \<Longrightarrow>
         vq_local m u Y \<Longrightarrow> stored P (pay div 2) out A B Z U W j nc cs zs Y y \<Longrightarrow> Q y"
  shows "bindT (wvtrial TYPE('l) side_params (side_row True) (side_row False) ua wa (G.vol P) s X)
        (wvcput TYPE('l) N side_params j s regs cs nc) \<le> vc_spec Kvtrial Q ((8000+10)*pay+12)"
proof -
  note tr = wvtrial_spec[OF P sub s ua wa, unfolded pay, OF epoch]
  note call = spec_weaken[OF tr costmult_mono_right[OF vccost[OF vccost_parts(1)]]]
  have pp: "pay div 2 < max_snat LENGTH('l)" using epoch(1) by arith
  have budget: "7900*pay+7+(10*(pay div 2)+5) \<le> (8000+10)*pay+12"
    by (simp only: distrib_right mult.assoc; linarith)
  show ?thesis
    apply (rule spec_moreK[OF _ budget], rule spec_bindK[OF call])
    subgoal for y
    proof -
      assume ans: "trial_post P t pay (cap_budget_trial P U W s) y"
      obtain x Y where a: "y = (x,Y)" by (cases y)
      obtain u where u: "t \<le> u" "u \<le> t+pay" "vq_local m u Y"
        and hit: "vdecision_ok P (pay div 2) (Some (cap_budget_trial P U W s)) x"
        using ans unfolding a trial_post_def prod.case by blast
      show ?thesis
      proof (cases "cap_budget_trial P U W s")
        case Band_Heavy
        show ?thesis unfolding a
          apply (rule spec_moreK, rule spec_postK[OF wvcput_heavy[OF hit[unfolded Band_Heavy]]])
           apply (use heavy[OF Band_Heavy u] in auto)
          done
      next
        case (Band_Cut out A B Z)
        show ?thesis unfolding a
          by (rule spec_postK[OF wvcput_cut[OF hit[unfolded Band_Cut] rr cuts pp] light[OF Band_Cut u]])
      qed
    qed
    done
qed

end

subsection \<open>Forward induction on the remaining centres\<close>

context local_grid_ram
begin

lemma vc_loop_all:
  assumes P: "P \<subseteq> V" "set Ps \<subseteq> P" "length Ps < max_snat LENGTH('l)"
    and epoch: "t0+al < max_snat LENGTH('l)"
    and tail: "drop i Ps = ss" "i+length ss = length Ps"
    and sub: "U \<subseteq> P" "W \<subseteq> P" "vcreg U W regs"
    and cuts: "cuts_ok nc cs zs" "nc \<le> i" "length Ps \<le> length cs" "length cs < max_snat LENGTH('l)"
    and work: "t0 \<le> t" "vq_local m t X" "t+cap_allowance P ss U W \<le> t0+al"
    and saved: "\<forall>z\<in>set zs. rgood P z" "2*sum_list (map rsize zs)+cap_allowance P ss U W \<le> al"
  shows "vc_run TYPE('l) P Ps (i,regs,X,cs,nc,0,0) \<le>
    vc_spec Kvtrial (vc_final P al (length Ps) (length cs) t0 (vc_acc zs (vc_answer P ss U W)))
      (vc_price ss (cap_allowance P ss U W))"
  using tail sub cuts work saved
proof (induction ss arbitrary: i U W regs nc cs zs t X rule: length_induct)
  case (1 ss)
  note tail = "1.prems"(1,2) and sub = "1.prems"(3,4) and rr = "1.prems"(5)
  note cuts = "1.prems"(6-9) and work = "1.prems"(10-12) and saved = "1.prems"(13,14)
  let ?a = "cap_allowance P ss U W"
  let ?z = "vcgate (G.vol P) (length Ps) i (G.vol U) (G.vol W)"
  let ?Q = "vc_final P al (length Ps) (length cs) t0 (vc_acc zs (vc_answer P ss U W))"
  show ?case
  proof (cases "?z = 0")
    case False
    have time_limit: "t \<le> t0+al" and nc: "nc \<le> length Ps" and size: "2*sum_list (map rsize zs) \<le> al"
      using work cuts tail saved by arith+
    have end_state: "?Q (i,regs,X,cs,nc,?z,0)"
      by (rule vc_finish[OF sub rr work(1) time_limit work(2) cuts(1) nc saved(1) size tail(2) refl False])
    show ?thesis
      apply (rule vc_next[OF P sub rr refl, where p=0 and later=3])
         apply (rule vc_exit[OF False], rule end_state)
        apply (use False in blast)
       apply (use False in blast)
      by (simp only: distrib_left mult_1_right; linarith)
  next
    case True
    note opens = True
    have go: "\<not>4*G.vol U \<le> 3*G.vol P" "\<not>4*G.vol W \<le> 3*G.vol P" "i < length Ps"
      using True by (auto simp: vcgate_def split: if_splits)
    let ?s = "Ps!i" and ?rest = "drop (Suc i) Ps"
    have ss: "ss = ?s # ?rest" unfolding tail(1)[symmetric] by (rule Cons_nth_drop_Suc[symmetric, OF go(3)])
    have next_index: "Suc i+length ?rest = length Ps" using tail(2) unfolding ss by simp
    have shorter: "length ?rest < length ss" using ss by simp
    note IH = "1.IH"[rule_format(no_asm), OF shorter refl next_index]
    show ?thesis
    proof (cases "?s \<in> U \<inter> W")
      case False
      have ans: "vc_answer P ss U W = vc_answer P ?rest U W" by (simp add: ss go False del: Int_iff)
      have eq: "?a = cap_allowance P ?rest U W"
        unfolding cap_allowance_def ss by (subst trial_allowance.simps, simp add: go False del: Int_iff)
      have head: "nc \<le> Suc i" using cuts(2) by simp
      note rec = IH[OF sub rr cuts(1) head cuts(3,4) work(1,2) work(3)[unfolded eq] saved(1) saved(2)[unfolded eq]]
      show ?thesis
        apply (rule vc_next[OF P sub rr True, where p=0 and later="vc_price ?rest ?a"])
           apply simp
          apply (simp only: ans eq, rule rec)
         apply (use False in blast)
        unfolding ss by (simp only: list.size; (simp only: distrib_left mult_1_right; linarith))
    next
      case True
      note hit = True
      let ?pay = "cap_spent P U W ?s"
      let ?trial = "cap_budget_trial P U W ?s"
      let ?rate = "8000+10"
      let ?later = "vc_price ?rest (?a-?pay)"
      have al: "?a = ?pay + (case ?trial of Band_Heavy \<Rightarrow> 2*G.vol P
          | Band_Cut out A B Z \<Rightarrow> cap_allowance P ?rest (vcU out U A) (vcW out W A))"
        unfolding cap_allowance_def ss
        by (subst trial_allowance.simps, cases ?trial; simp add: go hit del: Int_iff split: if_splits)
      have pay: "?pay \<le> ?a" by (subst al) simp
      have fit: "t+?pay < max_snat LENGTH('l)" using epoch pay work(3) by arith
      have slot: "nc < length cs" using cuts go by arith
      have price: "3+(17+(?rate*?pay+12))+?later \<le> vc_price ss ?a"
      proof -
        have "?rate*?a = ?rate*?pay + ?rate*(?a-?pay)"
          unfolding distrib_left[symmetric] using pay by simp
        then show ?thesis using shorter by (simp only: distrib_left mult_1_right; linarith)
      qed
      show ?thesis
        apply (rule vc_next[OF P sub rr opens _ _ _ price])
          apply simp
         apply (use hit in blast)
        apply (rule vc_trial_call[OF P(1) sub hit _ _ _ _ rr cuts(1) slot cuts(4) refl fit work(2)],
            assumption, assumption, assumption, assumption)
        subgoal for ua wa Y u
        proof -
          assume hv: "?trial = Band_Heavy" and step: "t \<le> u" "u \<le> t+?pay" "vq_local m u Y"
          have ans: "vc_answer P ss U W = Some (Band_Center ?s)" by (simp add: ss go hit hv del: Int_iff)
          have cost: "2*G.vol P \<le> al" using al saved(2) by (simp only: hv band_trial.case; arith)
          have t: "t0 \<le> u" "u \<le> t0+al" using work pay step by arith+
          have z: "?Q (Suc i,regs,Y,cs,nc,2,?s)"
            unfolding ans
            apply (rule vc_terminal[OF sub rr t step(3) cuts(1) _ saved(1), where base="Some (RCenter ?s)"])
                 apply (use cuts go in arith)
                apply (use saved in arith)
               apply (simp add: fkab_def)
              apply simp
             apply (use cost hit sub in auto)
            by (simp add: rcabs_def)
          show ?thesis by (rule spec_moreK, rule vc_exit, simp, rule z) (simp only: distrib_left mult_1_right; linarith)
        qed
        subgoal for ua wa Y u out A B Z y
        proof -
          assume light: "?trial = Band_Cut out A B Z" and step: "t \<le> u" "u \<le> t+?pay" "vq_local m u Y"
            and st: "stored P (?pay div 2) out A B Z U W (Suc i) nc cs zs Y y"
          let ?u = "vcU out U A" and ?w = "vcW out W A"
          let ?r = "cap_allowance P ?rest ?u ?w"
          obtain r cs' z where data: "y = (Suc i,r,Y,cs',Suc nc,0,0)" "vcreg ?u ?w r"
            "length cs'=length cs" "cuts_ok (Suc nc) cs' (z#zs)" "rgood P z"
            "rsize z \<le> ?pay div 2" "rtabs z = Band_Cut out A B Z"
            using st unfolding stored_def by blast
          have ans: "vc_answer P ss U W = map_option (join_cut out (A,B,Z)) (vc_answer P ?rest ?u ?w)"
            by (cases out; simp add: ss go hit light del: Int_iff)
          have eq: "?a = ?pay + ?r" using al by (simp only: light band_trial.case)
          have rem: "?a-?pay = ?r" by (simp add: eq)
          have subs: "?u \<subseteq> P" "?w \<subseteq> P" using sub by auto
          have slots: "Suc nc \<le> Suc i" "length Ps \<le> length cs'" "length cs' < max_snat LENGTH('l)"
            using cuts data(3) by arith+
          have time: "t0 \<le> u" "u+?r \<le> t0+al" using eq work step by arith+
          have good: "\<forall>z\<in>set (z#zs). rgood P z" using saved(1) data(5) by simp
          have rz: "2*rsize z \<le> ?pay"
            by (rule order_trans[OF mult_le_mono2[OF data(6)]]) simp
          have paid: "2*sum_list (map rsize (z#zs))+?r \<le> al"
            apply (rule order_trans[OF _ saved(2)])
            unfolding eq
            by (simp add: distrib_left; use rz in linarith)
          show ?thesis
            unfolding data(1,3) rem ans vcmap_cut[OF data(7), symmetric]
            using IH[OF subs data(2,4) slots time(1) step(3) time(2) good paid] by (simp only: data(3))
        qed
        done
    qed
  qed
qed

end

subsection \<open>A fresh collection on one piece\<close>

lemmas wvcloop_local_refine = wvcloop_impl.refine[OF wvtrial_impl.refine]

context local_grid_ram
begin

theorem wvcloop_spec:
  assumes P: "P \<subseteq> V" "set Ps \<subseteq> P" "length Ps < max_snat LENGTH('l)"
    and rr: "vcreg P P regs" and ok: "vq_local m t X"
    and epoch: "t+cap_allowance P Ps P P < max_snat LENGTH('l)"
  shows "vc_run TYPE('l) P Ps (0,regs,X,replicate (length Ps) None,0,0,0) \<le>
    vc_spec Kvtrial (vc_final P (cap_allowance P Ps P P) (length Ps) (length Ps) t
       (vc_answer P Ps P P)) (vc_price Ps (cap_allowance P Ps P P))"
proof -
  let ?cs = "replicate (length Ps) (None::wcut option)"
  have cs: "cuts_ok 0 ?cs []" by (auto simp: cuts_ok_def)
  have id: "vc_acc [] a = a" for a by (cases a) simp_all
  have n: "length ?cs = length Ps" by simp
  show ?thesis
    using vc_loop_all[OF P epoch _ _ subset_refl subset_refl rr cs _ _ _ order_refl ok,
      where i=0 and ss=Ps] P(3)
    by (simp only: id n; simp)
qed

lemmas wvcloop_llvm =
  llvm_costed_refinement[OF wvcloop_local_refine[to_hnr, unfolded APP_def PR_CONST_def] wvcloop_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms local_grid_ram.wvcloop_llvm})
  then () else error "Unexpected oracle in the local collection loop"
\<close>

end
