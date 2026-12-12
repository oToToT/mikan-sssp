section \<open>One timed attempt, starting from saved centers\<close>
theory Deep_Turn_W
  imports Deep_Judge_W Deep_Retry_W
begin

type_synonym turn_result = "bool \<times> bool \<times> bool \<times> (nat \<times> nat) list \<times> wnode \<times>
    seek_ws \<times> bool list \<times> wwide_table \<times> wwide_output"

abbreviation "turn_result_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bkt_assn TY
    \<times>\<^sub>a wnode_assn TY \<times>\<^sub>a seek_ws_assn TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wwide_table_assn TY
    \<times>\<^sub>a wwide_output_assn TY"

definition wturn_finish :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> located \<Rightarrow> (turn_result,ecost) nrest" where
  "wturn_finish TY Ps np x = (case x of ((seen,s,cfg,ua,wa,pa,qa,bk,wm),a,cs,rs) \<Rightarrow> doN {
     (lit,out,pts,(nd,pa,qa),wm) \<leftarrow> wjudge TY cfg Ps np a seen s pa qa wm;
     RETURN (seen,lit,out,pts,nd,(cfg,ua,wa,pa,qa,bk,wm),a,cs,rs) })"

definition wturn :: "'l::len2 itself \<Rightarrow> wide_sizes \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    bool list \<Rightarrow> wwide_table \<Rightarrow> seek_ws \<Rightarrow> (turn_result,ecost) nrest" where
  "wturn TY sizes d base num Ps np a cs m = doN {
     x \<leftarrow> wlocate TY sizes d base num Ps np a cs m;
     wturn_finish TY Ps np x }"

sepref_register "wturn_finish TYPE('l::len2)" "wturn TYPE('l::len2)"

sepref_def wturn_finish_impl is "uncurry2 (PR_CONST (wturn_finish TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (located_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a turn_result_assn TYPE('l)"
  unfolding PR_CONST_def wturn_finish_def
  by sepref_solver

sepref_def wturn_impl is "uncurry8 (PR_CONST (wturn TYPE('l::len2)))"
  :: "(wide_sizes_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d
    *\<^sub>a (wwide_table_assn TYPE('l))\<^sup>d *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a turn_result_assn TYPE('l)"
  unfolding PR_CONST_def wturn_def
  by sepref_solver

definition Kturn :: "(char list,nat) acost" where
  "Kturn = Klocate + Kjudge"

lemma wfR2_Kturn: "wfR2 Kturn"
  by (simp add: Kturn_def wfR2_Klocate wfR2_Kjudge)

context candidate_attempt
begin

abbreviation "turn_units cs \<equiv> locate_allowance cs + (candidate_cost * (G.vol P + 1) + 1)"
abbreviation "turn_epochs cs \<equiv> seek_bound (2^e) (attempt_region cs) + 2"

definition turn_answer where
  "turn_answer cs xs base Ps a B W y \<longleftrightarrow>
    (case y of (seen,lit,out,pts,nd,m,rest) \<Rightarrow>
      replay_answer cs xs base a (sorted_list_of_set (attempt_region cs),G.vol (attempt_region cs),rest) \<and>
      (\<exists>s. judge_choice cs Ps seen s lit out pts nd) \<and>
      (\<exists>Y. locate_state m Y \<and> rws_ok Y \<and> wmag B (xws Y) \<and>
        ep (xws Y) \<le> ep (xws W) + turn_epochs cs))"

lemma wturn_finish_spec:
  assumes cs: "attempt_centers_ok cs" and ans: "locate_answer cs xs base a B W x"
    and ps: "sorted_wrt (<) Ps" "set Ps = P" and a: "length a = N" "marked a = P"
    and C: "bconst B" "Full.probe_const B" and ml: "length mass = N"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bud: "ep (xws W) + turn_epochs cs \<le> B"
  shows "wturn_finish TYPE('l) Ps (length Ps) x \<le>
     SPECT (emb (turn_answer cs xs base Ps a B W)
       (lift_acost ((candidate_cost * (G.vol P + 1) + 1) *m Kjudge)))"
proof -
  let ?v = "seek_bound (2^e) (attempt_region cs)"
  let ?A = "attempt_region cs"
  obtain seen s m rest where x: "x = ((seen,s,m),rest)" by (cases x) auto
  have pass: "replay_answer cs xs base a (sorted_list_of_set ?A,G.vol ?A,rest)"
    using ans unfolding locate_answer_def x snd_conv by (rule conjunct1)
  obtain Y where proposal: "proposed cs = seek_answer seen s" and rel: "locate_state m Y"
    and ok: "rws_ok Y" "wmag B (xws Y)" "ep (xws Y) \<le> ep (xws W) + ?v"
    using ans unfolding x locate_answer_def fst_conv seek_rel_def prod.case snd_conv by blast
  obtain ua wa pa qa bk ws where y: "Y = (ua,wa,pa,qa,bk,ws)" by (cases Y) auto
  obtain wm where m: "m = (locate_cfg,ua,wa,pa,qa,map Some bk,wm)" and mem: "wsr RK.K wm ws"
  proof -
    obtain wm where h: "fst m = locate_cfg" "snd m = (ua,wa,pa,qa,map Some bk,wm)" "wsr RK.K wm ws"
      using rel unfolding y seek_state_def prod.case by blast
    show thesis by (rule that[OF _ h(3)]) (simp only: h(1,2)[symmetric] prod.collapse)
  qed
  obtain rs where rs: "rest = (a,replicate base None @ map Some xs,map Some rs)"
    using pass unfolding replay_answer_def by (elim exE conjE, simp only: prod.inject; blast)
  have u: "cleared ua" "cleared wa" "zeroed pa" "zeroed qa" "emptied N bk" "ws_ok ws"
    using ok(1) unfolding y rws_ok_def prod.case by blast+
  have safe: "wmag B ws" and stamp: "ep ws \<le> ep (xws W) + ?v" using ok(2,3) unfolding y snd_conv by simp_all
  have room: "ep ws + 2 \<le> B"
    by (rule order_trans[OF add_right_mono[OF stamp]]) (subst add.assoc, rule bud)
  note J = wjudge_bound[OF cs proposal ps a u(6) safe mem u(3,4) C room ml fit]
  show ?thesis
    unfolding x m rs wturn_finish_def prod.case
    apply (rule spec_bindK[where b=0, OF J, unfolded add_0_right])
    subgoal for z
    proof -
      assume j: "judge_answer cs Ps seen s B ws z"
      obtain lit out pts nd p q wm' where z: "z = (lit,out,pts,(nd,p,q),wm')"
        by (cases z) auto
      obtain ws' where zero: "zeroed p" "zeroed q"
        and newmem: "wsr RK.K wm' ws'" "ws_ok ws'" "wmag B ws'" "ep ws' \<le> ep ws + 2"
        and choice: "judge_choice cs Ps seen s lit out pts nd"
        using j unfolding z judge_answer_def prod.case by blast
      let ?Y = "(ua,wa,p,q,bk,ws')"
      have R: "locate_state (locate_cfg,ua,wa,p,q,map Some bk,wm') ?Y"
        unfolding seek_state_def prod.case fst_conv snd_conv
        by (intro conjI refl, rule exI[where x=wm'], intro conjI refl newmem(1))
      have V: "rws_ok ?Y" unfolding rws_ok_def prod.case by (intro conjI u zero newmem(2))
      have ep: "ep ws' \<le> ep (xws W) + (?v+2)"
        by (rule order_trans[OF newmem(4) _]) (subst add.assoc[symmetric], rule add_right_mono[OF stamp])
      show ?thesis
        unfolding z prod.case
        apply (rule spec_retK)
        unfolding turn_answer_def prod.case
        apply (rule conjI[OF pass[unfolded rs]], rule conjI)
         apply (rule exI[where x=s], rule choice)
        apply (rule exI[where x="?Y"])
        unfolding snd_conv
        by (intro conjI R V newmem(3) ep)
    qed
    done
qed


theorem wturn_bound:
  assumes cs: "attempt_centers_ok cs" and good: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and ps: "sorted_wrt (<) Ps" "set Ps = P" and a: "length a = N" "marked a = P"
    and ml: "length mass = N" and C: "bconst B" "Full.probe_const B"
    and large: "6 \<le> b" "e = deep_exponent b" and bt: "Tm < length btab"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and size: "base + length xs < max_snat LENGTH('l)"
    and W: "rws_ok W" "wmag B (xws W)" and R: "locate_state (locate_cfg,wm) W"
    and bud: "ep (xws W) + turn_epochs cs \<le> B"
  shows "wturn TYPE('l) locate_sizes d base (length xs) Ps (length Ps) a
     (replicate base None @ map Some xs) (locate_cfg,wm) \<le>
     SPECT (emb (turn_answer cs xs base Ps a B W) (lift_acost (turn_units cs *m Kturn)))"
proof -
  have K: "Klocate \<le> Kturn" "Kjudge \<le> Kturn"
    unfolding Kturn_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have price: "ep (xws W) + seek_bound (2^e) (attempt_region cs) \<le> B"
    by (rule order_trans[OF add_left_mono[OF le_add1] bud])
  note pass = wlocate_bound[OF cs good ps a ml C(1) large bt fit size W R price]
  show ?thesis
    unfolding wturn_def
    apply (rule spec_bindK[OF spec_weaken[OF pass costmult_mono_right[OF K(1)]]])
    by (rule spec_weaken[OF wturn_finish_spec[OF cs _ ps a C ml fit bud] costmult_mono_right[OF K(2)]], assumption)
qed

text \<open>For the sequence of attempts starting from the empty table,
  sum the allowances for each attempt plus one possible insertion.
  This overcharges the final attempt. It does not count the driver,
  cleanup on exit or construction of the merge lists.\<close>

theorem turn_rate:
  assumes large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (turn_units cs + retry_units cs)) []
    \<le> (63 * real (G.vol P) * real (((2::nat)^b)^4) / (real b ^ 2 * real ((2::nat)^e) ^ 4)
      + 49152 * real SH * real (G.vol P) * real (((2::nat)^b)^4) / (real b * real ((2::nat)^e)))
      + real (2*candidate_cost+9) * real (G.vol P) * real (((2::nat)^b)^2)
        / (real b * real ((2::nat)^e)^2)"
proof -
  have expand: "real (turn_units cs + retry_units cs) =
      real (locate_allowance cs) + real (decision_units cs)" for cs
    by (subst of_nat_add[symmetric]) (simp only: add.assoc)
  show ?thesis unfolding expand
    by (subst attempt_charge_add, rule add_mono[OF locate_rate[OF large active] decision_rate[OF large active]])
qed

lemmas wturn_llvm =
  llvm_costed_refinement[OF wturn_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wturn_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wturn_llvm candidate_attempt.turn_rate wfR2_Kturn})
  then () else error "Unexpected oracle in the attempt"
\<close>

end
