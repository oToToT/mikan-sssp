section \<open>All local trials with one workspace\<close>
theory Veb_Collection_Loop
  imports Veb_Collection "Mikan_Batch_Vtrial.Local_Cost_W"
begin

text \<open>The prefix contains cuts from both directions. Its length is
  the number of used slots. All its records are charged even when
  a later centre is heavy.\<close>

lemma cuts_ok_length:
  "cuts_ok nc cs zs \<Longrightarrow> length zs = nc"
  by (simp add: cuts_ok_def min_def)

context local_grid_ram
begin

abbreviation "vc_run TY0 P Ps \<equiv> vcloop TY0 (wvtrial TY0) P Ps"

lemma vc_terminal:
  assumes sub: "U \<subseteq> P" and rr: "vcreg U U regs"
    and epoch: "t0 \<le> t" "t \<le> t0+al" "vq_local m t X"
    and cuts: "cuts_ok nc cs zs" "nc \<le> n"
    and good: "\<forall>z\<in>set zs. rgood P z" "2*sum_list (map rsize zs) \<le> al"
    and fk: "fk \<le> 4" "fk=2 \<Longrightarrow> sc\<in>U \<and> 2*G.vol P \<le> al"
  shows "vc_final P al n (length cs) t0 (vc_acc zs (Local_Stop U (if fk=2 then Some sc else None)))
        (i,regs,X,cs,nc,fk,sc)"
proof -
  obtain ua wa where rr': "regs=(ua,wa,G.vol U,G.vol U)" "marked ua=U" "marked wa=U"
    "length ua=N" "length wa=N" using rr by (cases regs) (auto simp: vcreg_def)
  show ?thesis unfolding vc_final_def
    apply (rule exI[of _ i], rule exI[of _ ua], rule exI[of _ wa], rule exI[of _ X],
      rule exI[of _ cs], rule exI[of _ nc], rule exI[of _ fk], rule exI[of _ sc], rule exI[of _ t],
      rule exI[of _ zs])
    using epoch cuts good fk sub by (simp add: rr')
qed

lemma vc_finish:
  assumes sub: "U \<subseteq> P" and rr: "vcreg U U regs"
    and epoch: "t0 \<le> t" "t \<le> t0+al" "vq_local m t X"
    and cuts: "cuts_ok nc cs zs" "nc \<le> n"
    and good: "\<forall>z\<in>set zs. rgood P z" "2*sum_list (map rsize zs) \<le> al"
    and it: "i+length ss=n"
    and gate: "vcgate (G.vol P) n i (G.vol U) (G.vol U) = z" "z \<noteq> 0"
  shows "vc_final P al n (length cs) t0 (vc_acc zs (cap_sweep P ss U)) (i,regs,X,cs,nc,z,0)"
proof -
  have halted: "z\<le>4" "z\<noteq>2" "ss=[] \<or> 4*G.vol U \<le> 3*G.vol P"
    using gate it by (auto simp: vcgate_def split: if_splits)
  have eq: "cap_sweep P ss U = Local_Stop U (if z=2 then Some 0 else None)"
    using halted by (cases ss) auto
  show ?thesis unfolding eq
    by (rule vc_terminal[OF sub rr epoch cuts good halted(1)]) (use halted(2) in blast)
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
  have budget: "7900*pay+7+(20*(pay div 2)+5) \<le> (8000+10)*pay+12"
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
    and sub: "U \<subseteq> P" "vcreg U U regs"
    and cuts: "cuts_ok nc cs zs" "nc \<le> i" "length Ps \<le> length cs" "length cs < max_snat LENGTH('l)"
    and work: "t0 \<le> t" "vq_local m t X" "t+cap_allowance P ss U \<le> t0+al"
    and saved: "\<forall>z\<in>set zs. rgood P z" "2*sum_list (map rsize zs)+cap_allowance P ss U \<le> al"
  shows "vc_run TYPE('l) P Ps (i,regs,X,cs,nc,0,0) \<le>
    vc_spec Kvtrial (vc_final P al (length Ps) (length cs) t0 (vc_acc zs (cap_sweep P ss U)))
      (vc_price ss (cap_allowance P ss U))"
  using tail sub cuts work saved
proof (induction ss arbitrary: i U regs nc cs zs t X rule: length_induct)
  case (1 ss)
  note tail = "1.prems"(1,2) and sub = "1.prems"(3) and rr = "1.prems"(4)
  note cuts = "1.prems"(5-8) and work = "1.prems"(9-11) and saved = "1.prems"(12,13)
  let ?a = "cap_allowance P ss U"
  let ?z = "vcgate (G.vol P) (length Ps) i (G.vol U) (G.vol U)"
  let ?Q = "vc_final P al (length Ps) (length cs) t0 (vc_acc zs (cap_sweep P ss U))"
  show ?case
  proof (cases "?z = 0")
    case False
    have time_limit: "t \<le> t0+al" and nc: "nc \<le> length Ps" and size: "2*sum_list (map rsize zs) \<le> al"
      using work cuts tail saved by arith+
    have end_state: "?Q (i,regs,X,cs,nc,?z,0)"
      by (rule vc_finish[OF sub rr work(1) time_limit work(2) cuts(1) nc saved(1) size tail(2) refl False])
    show ?thesis
      apply (rule vc_next[OF P sub sub rr refl, where p=0 and later=3])
         apply (rule vc_exit[OF False], rule end_state)
        apply (use False in blast)
       apply (use False in blast)
      by (simp only: distrib_left mult_1_right; linarith)
  next
    case True
    note opens = True
    have go: "\<not>4*G.vol U \<le> 3*G.vol P" "\<not>4*G.vol U \<le> 3*G.vol P" "i < length Ps"
      using True by (auto simp: vcgate_def split: if_splits)
    let ?s = "Ps!i" and ?rest = "drop (Suc i) Ps"
    have ss: "ss = ?s # ?rest" unfolding tail(1)[symmetric] by (rule Cons_nth_drop_Suc[symmetric, OF go(3)])
    have next_index: "Suc i+length ?rest = length Ps" using tail(2) unfolding ss by simp
    have shorter: "length ?rest < length ss" using ss by simp
    note IH = "1.IH"[rule_format(no_asm), OF shorter refl next_index]
    show ?thesis
    proof (cases "?s \<in> U")
      case False
      have ans: "cap_sweep P ss U = cap_sweep P ?rest U" by (simp add: ss go False)
      have eq: "?a = cap_allowance P ?rest U"
        unfolding cap_allowance_def ss by (simp add: go False)
      have head: "nc \<le> Suc i" using cuts(2) by simp
      note rec = IH[OF sub rr cuts(1) head cuts(3,4) work(1,2) work(3)[unfolded eq] saved(1) saved(2)[unfolded eq]]
      show ?thesis
        apply (rule vc_next[OF P sub sub rr True, where p=0 and later="vc_price ?rest ?a"])
           apply simp
          apply (simp only: ans eq, rule rec)
         apply (use False in blast)
        unfolding ss by (simp only: list.size; (simp only: distrib_left mult_1_right; linarith))
    next
      case True
      have hit: "?s \<in> U \<inter> U" using True by simp
      let ?pay = "cap_spent P U U ?s"
      let ?trial = "cap_budget_trial P U U ?s"
      let ?rate = "8000+10"
      let ?later = "vc_price ?rest (?a-?pay)"
      have al: "?a = ?pay + (case ?trial of Band_Heavy \<Rightarrow> 2*G.vol P
          | Band_Cut out A B Z \<Rightarrow> cap_allowance P ?rest (U-A))"
        unfolding cap_allowance_def ss
        by (cases ?trial; simp add: go True)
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
        apply (rule vc_next[OF P sub sub rr opens _ _ _ price])
          apply simp
         apply (use hit in blast)
        apply (rule vc_trial_call[OF P(1) sub sub hit _ _ _ _ rr cuts(1) slot cuts(4) refl fit work(2)],
            assumption, assumption, assumption, assumption)
        subgoal for ua wa Y u
        proof -
          assume hv: "?trial = Band_Heavy" and step: "t \<le> u" "u \<le> t+?pay" "vq_local m u Y"
          have ans: "cap_sweep P ss U = Local_Stop U (Some ?s)" by (simp add: ss go True hv)
          have cost: "2*G.vol P \<le> al" using al saved(2) by (simp only: hv band_trial.case; arith)
          have t: "t0 \<le> u" "u \<le> t0+al" using work pay step by arith+
          have z: "?Q (Suc i,regs,Y,cs,nc,2,?s)"
            using vc_terminal[OF sub rr t step(3) cuts(1) _ saved(1), where fk=2 and sc="?s" and i="Suc i"]
              cuts(2) go(3) saved(2) cost True
            by (simp only: ans; simp; arith)
          show ?thesis by (rule spec_moreK, rule vc_exit, simp, rule z) (simp only: distrib_left mult_1_right; linarith)
        qed
        subgoal for ua wa Y u out A B Z y
        proof -
          assume light: "?trial = Band_Cut out A B Z" and step: "t \<le> u" "u \<le> t+?pay" "vq_local m u Y"
            and st: "stored P (?pay div 2) out A B Z U U (Suc i) nc cs zs Y y"
          let ?u = "U-A"
          let ?r = "cap_allowance P ?rest ?u"
          obtain r cs' z where data: "y = (Suc i,r,Y,cs',Suc nc,0,0)" "vcreg ?u ?u r"
            "length cs'=length cs" "cuts_ok (Suc nc) cs' (z#zs)" "rgood P z"
            "rsize z \<le> ?pay div 2" "rtabs z = Band_Cut out A B Z"
            using st unfolding stored_def by blast
          have ans: "cap_sweep P ss U = Local_Cut ?s out A B Z (cap_sweep P ?rest ?u)"
            by (simp add: ss go True light)
          have eq: "?a = ?pay + ?r" using al by (simp only: light band_trial.case)
          have rem: "?a-?pay = ?r" by (simp add: eq)
          have subs: "?u \<subseteq> P" using sub by auto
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
            unfolding data(1,3) rem ans vcmap_cut[OF data(7)]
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
    and epoch: "t+cap_allowance P Ps P < max_snat LENGTH('l)"
  shows "vc_run TYPE('l) P Ps (0,regs,X,replicate (length Ps) None,0,0,0) \<le>
    vc_spec Kvtrial (vc_final P (cap_allowance P Ps P) (length Ps) (length Ps) t
       (vc_acc [] (cap_sweep P Ps P))) (vc_price Ps (cap_allowance P Ps P))"
proof -
  let ?cs = "replicate (length Ps) (None::wcut option)"
  have cs: "cuts_ok 0 ?cs []" by (auto simp: cuts_ok_def)
  have n: "length ?cs = length Ps" by simp
  show ?thesis
    using vc_loop_all[OF P epoch _ _ subset_refl rr cs _ _ _ order_refl ok,
      where i=0 and ss=Ps] P(3)
    by (simp only: n; simp)
qed

lemmas wvcloop_llvm =
  llvm_costed_refinement[OF wvcloop_local_refine[to_hnr, unfolded APP_def PR_CONST_def] wvcloop_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms local_grid_ram.wvcloop_llvm})
  then () else error "Unexpected oracle in the local collection loop"
\<close>

end
