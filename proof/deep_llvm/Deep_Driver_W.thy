section \<open>The loop over saved centers\<close>
theory Deep_Driver_W
  imports Deep_Turn_W
begin

type_synonym drive_in = "wide_sizes \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat list \<times> nat \<times>
    bool list \<times> wwide_table \<times> seek_ws"
type_synonym drive_out = "bool \<times> wnode \<times> nat \<times> wwide_output \<times> nat list \<times> bool list \<times> seek_ws"

abbreviation "drive_in_assn TY \<equiv> wide_sizes_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY
    \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a array_assn bool1_assn
    \<times>\<^sub>a wwide_table_assn TY \<times>\<^sub>a seek_ws_assn TY"
abbreviation "drive_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a wnode_assn TY \<times>\<^sub>a wbcw TY
    \<times>\<^sub>a wwide_output_assn TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a seek_ws_assn TY"

definition wdrop_node :: "'l::len2 itself \<Rightarrow> wnode \<Rightarrow> (unit,ecost) nrest" where
  "wdrop_node TY nd = (case nd of (ks,_,_,os,_,_) \<Rightarrow> doN {
     mop_oarray_free ks;
     mop_oarray_free os })"

sepref_register "wdrop_node TYPE('l::len2)"

sepref_def wdrop_node_impl is "PR_CONST (wdrop_node TYPE('l::len2))"
  :: "(wnode_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wdrop_node_def
  by sepref

lemma wdrop_node_spec:
  "wdrop_node TY vacant_node \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding wdrop_node_def prod.case
  by (rule spec_bindK[where a=0 and b=0, unfolded add_0_right])
     (rule oarray_free_K, simp)+

text \<open>On a light decision, save the new center and discard this pass.
  At either terminal decision, release the saved centers and keep
  the records of the final pass for the caller.\<close>

definition wdrive_body :: "'l::len2 itself \<Rightarrow> (drive_in \<Rightarrow> (drive_out,ecost) nrest)
    \<Rightarrow> drive_in \<Rightarrow> (drive_out,ecost) nrest" where
  "wdrive_body TY H x = (case x of (sizes,d,D,fuel,base,num,Ps,np,a,table,m) \<Rightarrow> doN {
     (seen,lit,out,pts,nd,m,a,cs,rs) \<leftarrow> wturn TY sizes d base num Ps np a table m;
     MIf lit (doN {
        wdrop_node TY nd;
        (j,k,cs) \<leftarrow> wretry TY D base num out pts cs rs;
        H (sizes,d,D,fuel,j,k,Ps,np,a,cs,m) })
       (doN {
        wforget pts;
        wclear_saved TY base fuel cs;
        RETURN (seen,nd,num,rs,Ps,a,m) }) })"

context
  fixes H :: "drive_in \<Rightarrow> (drive_out,ecost) nrest" and HI
  assumes H_rule [sepref_fr_rules]: "(HI, PR_CONST H) \<in>
    (drive_in_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a drive_out_assn TYPE('l)"
begin

sepref_register "PR_CONST H" "wdrive_body TYPE('l::len2) H"

sepref_def wdrive_body_impl is "PR_CONST (wdrive_body TYPE('l::len2) H)"
  :: "(drive_in_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a drive_out_assn TYPE('l)"
  unfolding PR_CONST_def wdrive_body_def
  apply (subst PR_CONST_def[of H, symmetric])
  by sepref_solver

end

text \<open>As for the band recursion, prove monotonicity from the
  defining equations of the generated functions. This step has no
  hypothesis about a supplied implementation of the recursive call.\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of lthy
    fun expose (name, binding) ctxt =
      let
        val d = Thm.axiom thy (name ^ "_def_raw")
        val (lhs, _) = Logic.dest_equals (Thm.prop_of d)
        val (c, _) = Term.dest_Const (Term.head_of lhs)
        val _ = if c = name then () else error "Not a defining equation"
      in snd (Local_Theory.note ((binding, []), [d]) ctxt) end
  in fold expose [(@{const_name wdrive_body_impl}, @{binding wdrive_body_impl_raw})] lthy end\<close>

lemma wdrive_body_impl_mono:
  "M.mono_body (\<lambda>rec. wdrive_body_impl rec x)"
  unfolding wdrive_body_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wdrive_body_mono: "mono2 (wdrive_body TYPE('l::len2))"
  unfolding wdrive_body_def
  by refine_mono

definition wdrive :: "'l::len2 itself \<Rightarrow> drive_in \<Rightarrow> (drive_out,ecost) nrest" where
  "wdrive TY = RECT' (wdrive_body TY)"

definition wdrive_impl where
  "wdrive_impl x = (ll_call (REC' wdrive_body_impl x) :: _ llM)"

lemma wdrive_unfold:
  "wdrive TYPE('l::len2) x = consume (wdrive_body TYPE('l) (wdrive TYPE('l)) x) (cost ''call'' 1)"
  unfolding wdrive_def by (rule RECT'_unfold[OF wdrive_body_mono])

lemma wdrive_hnr:
  fixes AI AO
  defines "AI \<equiv> drive_in_assn TYPE('l::len2)" and "AO \<equiv> drive_out_assn TYPE('l)"
  shows "hn_refine (hn_ctxt AI ax px) (wdrive_impl px)
      (hn_invalid AI ax px) AO (wdrive TYPE('l) ax)"
proof -
  have P: "hn_refine (hn_ctxt AI ax px ** \<box>) (ll_call (REC' wdrive_body_impl px) :: _ llM)
      (hn_invalid AI ax px) AO (RECT' (wdrive_body TYPE('l)) ax)"
  proof (rule hnr_RECT_aux[where cB="wdrive_body_impl :: (_ \<Rightarrow> _ llM) \<Rightarrow> _ \<Rightarrow> _ llM" and F="\<box>" and Rx=AI and Ry=AO and F'="hn_invalid AI"])
    fix cf :: "_ \<Rightarrow> _ llM" and af ax px
    assume Rec: "\<And>x y. hn_refine (hn_ctxt AI x y ** \<box>) (cf y) (hn_invalid AI x y) AO (af x)"
    have Rec0: "\<And>x y. hn_refine (hn_ctxt AI x y) (cf y) (hn_invalid AI x y) AO (af x)"
      using Rec by (simp only: sep_conj_empty)
    have H: "(cf, PR_CONST af) \<in> AI\<^sup>d \<rightarrow>\<^sub>a AO"
      by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule Rec0[unfolded hn_ctxt_def])
    have Body: "hn_refine (hn_ctxt AI ax px) (wdrive_body_impl cf px)
       (hn_invalid AI ax px) AO (wdrive_body TYPE('l) af ax)"
      using wdrive_body_impl.refine[OF H[unfolded AI_def AO_def], to_hnr, unfolded APP_def PR_CONST_def]
      unfolding AI_def AO_def .
    show "hn_refine (hn_ctxt AI ax px ** \<box>) (wdrive_body_impl cf px)
        (hn_invalid AI ax px) AO (wdrive_body TYPE('l) af ax)"
      using Body by (simp only: sep_conj_empty)
  next
    show "\<And>x. M.mono_body (\<lambda>f. wdrive_body_impl f x)" by (rule wdrive_body_impl_mono)
  qed
  show ?thesis unfolding wdrive_def wdrive_impl_def using P by (simp only: sep_conj_empty)
qed

lemma wdrive_refine:
  "(wdrive_impl, PR_CONST (wdrive TYPE('l::len2))) \<in>
    (drive_in_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a drive_out_assn TYPE('l)"
  by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule wdrive_hnr[unfolded hn_ctxt_def])

definition Kdrive :: "(char list,nat) acost" where
  "Kdrive = Kturn + Kretry + cost ''if'' 1 + cost ''call'' 1"

lemma wfR2_Kdrive: "wfR2 Kdrive"
  by (simp add: Kdrive_def wfR2_Kturn wfR2_Kretry)

lemma drive_costs:
  "Kturn \<le> Kdrive" "Kretry \<le> Kdrive" "cost ''if'' 1 \<le> Kdrive" "cost ''call'' 1 \<le> Kdrive"
  unfolding Kdrive_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma drive_call:
  assumes body: "wdrive_body TYPE('l::len2) (wdrive TYPE('l)) x \<le>
    SPECT (emb Q (lift_acost (n *m Kdrive)))"
  shows "wdrive TYPE('l) x \<le> SPECT (emb Q (lift_acost ((1+n) *m Kdrive)))"
proof -
  let ?body = "wdrive_body TYPE('l) (wdrive TYPE('l)) x"
  have price: "NREST.consume ?body (cost ''call'' 1) \<le>
      SPECT (emb Q (lift_acost (cost ''call'' 1 + n *m Kdrive)))"
    unfolding lift_acost_propagate lift_acost_cost one_enat_def
    by (subst consume_emb[symmetric])
       (rule consume_mono_ecost[OF order_refl body[unfolded lift_acost_propagate lift_acost_cost one_enat_def]])
  show ?thesis
    by (subst wdrive_unfold, rule spec_weaken[OF price], subst costmult_add_left,
        rule acost_add_mono_nat[OF _ acost_le_refl]) (simp only: costmult_one drive_costs(4))
qed

fun attempt_ticks where
  "attempt_ticks 0 attempt bill cs = (0::nat)"
| "attempt_ticks (Suc n) attempt bill cs =
    bill cs + (case attempt cs of Inl z \<Rightarrow> attempt_ticks n attempt bill (z#cs) | Inr _ \<Rightarrow> 0)"

lemma real_attempt_ticks:
  "real (attempt_ticks n attempt bill cs) = attempt_charge n attempt (\<lambda>xs. real (bill xs)) cs"
  by (induction n arbitrary: cs) (simp_all split: sum.splits)

context candidate_attempt
begin

abbreviation "drive_ticks n cs \<equiv>
  2 * attempt_ticks n deep_attempt (\<lambda>zs. turn_units zs + retry_units zs) cs"

definition drive_answer where
  "drive_answer sol Ps a B epoch_cap y \<longleftrightarrow>
    (case y of (seen,nd,num,rows,ps,marks,m) \<Rightarrow>
       ps = Ps \<and> marks = a \<and>
       (\<exists>Y. locate_state m Y \<and> rws_ok Y \<and> wmag B (xws Y) \<and> ep (xws Y) \<le> epoch_cap) \<and>
       (\<exists>cs xs rs result. attempt_centers_ok cs \<and> list_all2 saved_ok cs (map wsaved_abs xs) \<and>
          num = length xs \<and> length rs = num \<and> rows = map Some rs \<and>
          map fst rs = map fst xs \<and>
          map wdirected_abs rs = snd (tval (saved_pass (map wsaved_abs xs) (a,G.vol P))) \<and>
          map (\<lambda>r. rabs (fst (wdirected_abs r)) (snd (wdirected_abs r))) rs =
            wide_trace select_saved wide_peel cs P \<and>
          sol = Some result \<and> deep_attempt cs = Inr result \<and> deep_result_ok result \<and>
          (if seen then wnode_full nd \<and> nsorted (wnab Ps nd) \<and> result = Inl (nabs (wnab Ps nd))
           else nd = vacant_node \<and> (\<exists>node fs. result = Inr (node,attempt_region cs,fs) \<and>
              computed_division P (2^e) (attempt_region cs) = Inr fs))))"

lemma drive_stop:
  assumes cs: "attempt_centers_ok cs" and good: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and len: "length rs = length xs"
    and pass: "map fst rs = map fst xs" "map wdirected_abs rs = snd (tval (saved_pass (map wsaved_abs xs) (a,G.vol P)))"
      "map (\<lambda>r. rabs (fst (wdirected_abs r)) (snd (wdirected_abs r))) rs =
         wide_trace select_saved wide_peel cs P"
    and m: "locate_state m Y" "rws_ok Y" "wmag B (xws Y)" "ep (xws Y) \<le> epoch_cap"
    and stop: "judge_choice cs Ps seen s lit out pts nd" "\<not>lit"
  shows "drive_answer (deep_attempts (Suc n) deep_attempt cs) Ps a B epoch_cap
    (seen,nd,length xs,map Some rs,Ps,a,m)"
proof -
  obtain result where hit: "deep_attempt cs = Inr result"
    and end_case: "if seen then wnode_full nd \<and> nsorted (wnab Ps nd) \<and> result = Inl (nabs (wnab Ps nd))
       else nd = vacant_node \<and> (\<exists>node fs. result = Inr (node,attempt_region cs,fs) \<and>
          computed_division P (2^e) (attempt_region cs) = Inr fs)"
    using stop unfolding judge_choice_def by (cases seen; simp; blast)
  have sol: "deep_attempts (Suc n) deep_attempt cs = Some result" by (simp only: deep_attempts.simps hit sum.case)
  show ?thesis unfolding drive_answer_def prod.case
    apply (intro conjI refl)
     apply (rule exI[where x=Y], intro conjI m)
    apply (rule exI[where x=cs], rule exI[where x=xs], rule exI[where x=rs], rule exI[where x=result])
    by (intro conjI cs good refl len pass sol hit attempt_finished[OF cs hit] end_case)
qed

abbreviation "drive_tail n cs \<equiv>
    case deep_attempt cs of Inl z \<Rightarrow> drive_ticks n (z#cs) | Inr _ \<Rightarrow> 0"

lemma drive_budget:
  "1 + (turn_units cs + ((retry_units cs + drive_tail n cs) + 1)) \<le> drive_ticks (Suc n) cs"
  "turn_epochs cs + drive_tail n cs \<le> drive_ticks (Suc n) cs"
  by (cases "deep_attempt cs"; simp only: attempt_ticks.simps sum.case; arith)+

lemma drive_clear:
  assumes good: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and base: "base + length xs = 2^(2^e)" and size: "2^(2^e) < max_snat LENGTH('l::len2)"
  shows "wclear_saved TYPE('l) base (2^(2^e)) (replicate base None @ map Some xs) \<le>
    SPECT (emb (\<lambda>r. r = ()) (lift_acost ((retry_units cs + extra) *m Kdrive)))"
proof -
  have count: "length cs = length xs" using list_all2_lengthD[OF good] by simp
  have K: "Kouter_drop \<le> Kdrive" by (rule acost_le_trans_nat[OF retry_costs(1) drive_costs(2)])
  show ?thesis
    by (rule spec_moreK[OF spec_weaken[OF wclear_saved_spec[OF base[symmetric] size] costmult_mono_right[OF K]]])
       (use count in arith)
qed

text \<open>The number of empty slots is also the remaining recursion
  bound in @{const deep_attempts}. Strictness of the packing bound
  rules out the zero case. The program needs no extra counter.
  The epoch cap is a proof parameter, never a machine operand.\<close>

theorem wdrive_bound:
  assumes ps: "sorted_wrt (<) Ps" "set Ps = P" and a: "length a = N" "marked a = P"
    and ml: "length mass = N" and C: "bconst B" "Full.probe_const B"
    and large: "6 \<le> b" "e = deep_exponent b" and bt: "Tm < length btab"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and cap: "epoch_cap \<le> B"
    and cs: "attempt_centers_ok cs" and good: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and base: "base + length xs = 2^(2^e)"
    and W: "rws_ok W" "wmag B (xws W)" and R: "locate_state m W"
    and bud: "ep (xws W) + drive_ticks base cs \<le> epoch_cap"
  shows "wdrive TYPE('l) (locate_sizes,d,D,2^(2^e),base,length xs,Ps,length Ps,a,
     replicate base None @ map Some xs,m) \<le>
     SPECT (emb (drive_answer (deep_attempts base deep_attempt cs) Ps a B epoch_cap)
       (lift_acost (drive_ticks base cs *m Kdrive)))"
  using cs good base W R bud
proof (induction base arbitrary: cs xs W m)
  case 0
  have "length cs = length xs" using list_all2_lengthD[OF 0(2)] by simp
  then show ?case using saved_strict[OF 0(1)] 0(3) by simp
next
  case (Suc n)
  note old = Suc.prems(1,2) and size = Suc.prems(3)
  have fits: "2^(2^e) < max_snat LENGTH('l)" by (rule retry_table_fits[OF large C(1) fit(1)])
  have sz: "Suc n + length xs < max_snat LENGTH('l)" using size fits by simp
  have budget: "ep (xws W) + turn_epochs cs + drive_tail n cs \<le> epoch_cap"
    by (subst add.assoc, rule order_trans[OF add_left_mono[OF drive_budget(2)] Suc.prems(7)])
  have room: "ep (xws W) + turn_epochs cs \<le> epoch_cap"
    by (rule order_trans[OF le_add1 budget])
  have head: "fst m = locate_cfg" using Suc.prems(6) unfolding seek_state_def by (rule conjunct1)
  obtain wm where m: "m = (locate_cfg,wm)"
    by (rule that[of "snd m"]) (simp only: head[symmetric] prod.collapse)
  note turn = wturn_bound[OF old ps a ml C large bt fit sz Suc.prems(4,5)
     Suc.prems(6)[unfolded m] order_trans[OF room cap]]
  show ?case
    unfolding m
    apply (rule spec_moreK[OF _ drive_budget(1)])
    apply (rule drive_call)
    unfolding wdrive_body_def prod.case
    apply (rule spec_bindK[OF spec_weaken[OF turn costmult_mono_right[OF drive_costs(1)]]])
    subgoal for x
    proof -
      assume t: "turn_answer cs xs (Suc n) Ps a B W x"
      obtain seen lit out pts nd m' rest where x: "x = (seen,lit,out,pts,nd,m',rest)"
        by (cases x) auto
      obtain s Y where choice: "judge_choice cs Ps seen s lit out pts nd"
        and new: "locate_state m' Y" "rws_ok Y" "wmag B (xws Y)"
        and ep: "ep (xws Y) \<le> ep (xws W) + turn_epochs cs"
        using t unfolding x turn_answer_def prod.case by blast
      obtain rs where rest: "rest = (a,replicate (Suc n) None @ map Some xs,map Some rs)"
        and pass: "map fst rs = map fst xs" "map wdirected_abs rs = snd (tval (saved_pass (map wsaved_abs xs) (a,G.vol P)))"
          "map (\<lambda>r. rabs (fst (wdirected_abs r)) (snd (wdirected_abs r))) rs =
             wide_trace select_saved wide_peel cs P"
        using t unfolding x turn_answer_def prod.case replay_answer_def
        by (elim conjE exE, simp only: prod.inject; blast)
      have len: "length rs = length xs"
        using arg_cong[OF pass(1), of length] by simp
      show ?thesis
        unfolding x rest prod.case
        apply (rule mif_K[OF _ _ drive_costs(3)])
        subgoal
        proof -
          assume lit
          then obtain Z where hit: "deep_attempt cs = Inl (Z,s,out)" and vacant: "nd = vacant_node"
            and pts: "records_ok out P s (map hrec pts)"
            using choice unfolding judge_choice_def by (cases seen; simp; blast)
          let ?cs = "(Z,s,out)#cs"
          let ?xs = "pushed D out pts xs"
          have ns: "n + length ?xs = 2^(2^e)" using size by simp
          have id: "2^(2^e) - length ?xs = n" using ns by arith
          have tail: "drive_tail n cs = drive_ticks n ?cs" by (simp only: hit sum.case)
          have sol: "deep_attempts (Suc n) deep_attempt cs = deep_attempts n deep_attempt ?cs"
            by (simp only: deep_attempts.simps hit sum.case)
          have rem: "ep (xws Y) + drive_ticks n ?cs \<le> epoch_cap"
            by (rule order_trans[OF add_right_mono[OF ep] budget[unfolded tail]])
          note ins = wretry_bound[OF old hit pts len size C(1) large fit(1)]
          show ?thesis
            unfolding vacant tail sol
            apply (rule spec_bindK[OF wdrop_node_spec, unfolded add_0_left])
            apply (rule spec_bindK[OF spec_weaken[OF ins costmult_mono_right[OF drive_costs(2)]]])
            unfolding retry_answer_def Let_def id
            apply (elim conjE, hypsubst, simp only: prod.case)
            by (rule Suc.IH[OF _ _ ns new(2,3,1) rem], assumption+)
        qed
        subgoal
        proof -
          assume stop: "\<not>lit"
          note clear = drive_clear[OF old(2) size fits]
          note post = drive_stop[OF old len pass new order_trans[OF ep room] choice stop]
          show ?thesis
            unfolding wforget_ret nres_bind_left_identity
            by (rule spec_bindK[where b=0, OF clear, unfolded add_0_right], rule spec_retK, rule post)
        qed
        done
    qed
    done
qed

lemmas wdrive_llvm = llvm_costed_refinement[OF wdrive_hnr wdrive_bound]

end
end
