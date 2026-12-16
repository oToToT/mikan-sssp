section \<open>The labels of failed trial passes\<close>
theory Witness_Trial
  imports Witness_Cases "Mikan_Scaling_Model.Region_Trial"
begin

text \<open>The passes of \<open>trial_region\<close> throw without their labels.
  \<open>gs_throw\<close> repeats one pass and keeps the labels at the throw, the
  lowered label stored, with its position. \<open>gs_failure\<close> repeats the passes
  and keeps the labels of the failing pass with the positions where a trace
  may start: the one below the floor, or, when the passes run out, those
  that the last pass lowered.\<close>

context potential_ops
begin

fun gs_throw :: "nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> int list \<Rightarrow> (int list \<times> nat) option" where
  "gs_throw vs ix [] lab = None"
| "gs_throw vs ix ((i, e) # ps) lab = (let v = to0 ! e in
     if v \<notin> set vs then gs_throw vs ix ps lab else
     let nx = lab ! i + cst ! (eid0 ! e); t = ix ! v in
     if nx < lab ! t then (if nx < - 2 * int (length vs) then Some (lab[t := nx], t)
       else gs_throw vs ix ps (lab[t := nx]))
     else gs_throw vs ix ps lab)"

fun gs_failure :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<times> nat set" where
  "gs_failure vs ix 0 prev lab = (lab, {t. t < length vs \<and> lab ! t < prev ! t})"
| "gs_failure vs ix (Suc k) prev lab = (case gpass vs ix lab of
       None \<Rightarrow> (case gs_throw vs ix (gs_edges vs) lab of Some (l, t) \<Rightarrow> (l, {t}) | None \<Rightarrow> (lab, {}))
     | Some (lab', ch) \<Rightarrow> if ch then gs_failure vs ix k lab lab' else (lab', {}))"

end

definition trial_failure where
  "trial_failure N st to eid cst vs = potential_ops.gs_failure st to eid cst vs
    (potential_ops.region vs (replicate N 0)) (if length vs \<le> 16 then length vs else 2)
    (replicate (length vs) 0) (replicate (length vs) 0)"

context pot_piece
begin

subsection \<open>Every lowered label has a tight edge\<close>

lemma lower_one:
  assumes len: "length cur = n" and s: "supported E cw P (lf cur)" and i: "i < n"
    and e: "(vs ! i, v) \<in> E" and v: "v \<in> P" and nx: "nx = cur ! i + cw (vs ! i) v"
    and lt: "nx < cur ! (ix ! v)"
  shows "supported E cw P (lf (cur[ix ! v := nx]))"
proof -
  have t: "ix ! v < n" "vs ! (ix ! v) = v" using ixP[OF v] by simp_all
  have upd: "lf (cur[ix ! v := nx]) w = (if w = v then nx else lf cur w)" if "w \<in> P" for w
  proof -
    have "ix ! w = ix ! v \<Longrightarrow> w = v" using ixP[OF that] t(2) by metis
    then show ?thesis using ixP[OF that] t len by (auto simp: lf_def nth_list_update)
  qed
  have uP: "vs ! i \<in> P" "ix ! (vs ! i) = i" using vsP[OF i] ix i by (simp_all add: n_def)
  show ?thesis
  proof (rule supported_lower[OF s])
    show "\<forall>w\<in>P. lf (cur[ix ! v := nx]) w \<le> lf cur w" using upd lt by (simp add: lf_def)
    show "\<forall>w\<in>P. lf (cur[ix ! v := nx]) w < lf cur w \<longrightarrow> (\<exists>u. tight E cw P (lf (cur[ix ! v := nx])) u w)"
    proof (intro ballI impI)
      fix w assume w: "w \<in> P" and "lf (cur[ix ! v := nx]) w < lf cur w"
      then have wv: "w = v" using upd[OF w] by (auto split: if_splits)
      have "lf (cur[ix ! v := nx]) (vs ! i) \<le> cur ! i"
        using upd[OF uP(1)] lt uP(2) by (auto simp: lf_def)
      then have "tight E cw P (lf (cur[ix ! v := nx])) (vs ! i) v"
        using upd[OF v] e uP(1) nx by (simp add: tight_def)
      then show "\<exists>u. tight E cw P (lf (cur[ix ! v := nx])) u w" using wv by blast
    qed
  qed
qed

lemma gs_throw_steps:
  assumes "length cur = n" "\<forall>i<n. cur ! i \<le> 0" "supported E cw P (lf cur)"
    and "\<forall>(i, e) \<in> set ps. i < n \<and> e \<in> set (out_edges st0 (vs ! i))"
  shows "(gs_steps vs ix ps (cur, ch) = None \<longrightarrow> (\<exists>l t. gs_throw vs ix ps cur = Some (l, t) \<and> t < n
            \<and> length l = n \<and> (\<forall>i<n. l ! i \<le> 0) \<and> supported E cw P (lf l) \<and> l ! t < -2 * int n))
       \<and> (\<forall>cur' ch'. gs_steps vs ix ps (cur, ch) = Some (cur', ch') \<longrightarrow> length cur' = n
            \<and> (\<forall>i<n. cur' ! i \<le> cur ! i) \<and> supported E cw P (lf cur') \<and> (ch' \<longrightarrow> ch \<or> (\<exists>t<n. cur' ! t < cur ! t)))"
  using assms
proof (induction ps arbitrary: cur ch)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  obtain i e where p: "p = (i, e)" by (cases p)
  have ie: "i < n" "e \<in> set (out_edges st0 (vs ! i))" using Cons.prems(4) p by auto
  have ps: "\<forall>(i, e) \<in> set ps. i < n \<and> e \<in> set (out_edges st0 (vs ! i))" using Cons.prems(4) by auto
  define v where "v = to0 ! e"
  have uP: "vs ! i \<in> P" "vs ! i < N" "ix ! (vs ! i) = i" using vsP[OF ie(1)] ix ie(1) by (auto simp: n_def)
  have Ec: "(vs ! i, v) \<in> E" "cst ! (eid0 ! e) = cw (vs ! i) v" using E0[OF uP(2) ie(2)] by (simp_all add: v_def)
  note IH0 = Cons.IH[OF Cons.prems(1-3) ps]
  show ?case
  proof (cases "v \<in> P")
    case False
    then have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur, ch)"
      and h: "gs_throw vs ix (p # ps) cur = gs_throw vs ix ps cur"
      by (simp_all add: p v_def[symmetric] P_def)
    show ?thesis unfolding g h by (rule IH0)
  next
    case vP: True
    define t where "t = ix ! v"
    have t: "t < n" "vs ! t = v" using ixP[OF vP] by (simp_all add: t_def)
    define nx where "nx = cur ! i + cst ! (eid0 ! e)"
    have nx': "nx = cur ! i + cw (vs ! i) v" using Ec(2) by (simp add: nx_def)
    show ?thesis
    proof (cases "nx < cur ! t")
      case lt: True
      have s': "supported E cw P (lf (cur[t := nx]))"
        unfolding t_def by (rule lower_one[OF Cons.prems(1,3) ie(1) Ec(1) vP nx']) (use lt in \<open>simp add: t_def\<close>)
      have len': "length (cur[t := nx]) = n" using Cons.prems(1) by simp
      have np': "\<forall>j<n. cur[t := nx] ! j \<le> 0" using Cons.prems(1,2) lt t(1) by (auto simp: nth_list_update)
      have le': "\<forall>j<n. cur[t := nx] ! j \<le> cur ! j" using lt t(1) Cons.prems(1) by (auto simp: nth_list_update)
      have at: "cur[t := nx] ! t = nx" using t(1) Cons.prems(1) by simp
      show ?thesis
      proof (cases "nx < - 2 * int n")
        case True
        have g: "gs_steps vs ix (p # ps) (cur, ch) = None"
          and h: "gs_throw vs ix (p # ps) cur = Some (cur[t := nx], t)"
          using lt True vP by (simp_all add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def n_def Let_def)
        show ?thesis unfolding g h using t(1) len' np' s' True at by simp
      next
        case nf: False
        have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur[t := nx], True)"
          and h: "gs_throw vs ix (p # ps) cur = gs_throw vs ix ps (cur[t := nx])"
          using lt nf vP by (simp_all add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def n_def Let_def)
        note IH = Cons.IH[OF len' np' s' ps, of True]
        show ?thesis
        proof (rule conjI)
          show "gs_steps vs ix (p # ps) (cur, ch) = None \<longrightarrow> (\<exists>l t. gs_throw vs ix (p # ps) cur = Some (l, t)
              \<and> t < n \<and> length l = n \<and> (\<forall>i<n. l ! i \<le> 0) \<and> supported E cw P (lf l) \<and> l ! t < -2 * int n)"
            using IH unfolding g h by blast
        next
          show "\<forall>cur' ch'. gs_steps vs ix (p # ps) (cur, ch) = Some (cur', ch') \<longrightarrow> length cur' = n
            \<and> (\<forall>i<n. cur' ! i \<le> cur ! i) \<and> supported E cw P (lf cur') \<and> (ch' \<longrightarrow> ch \<or> (\<exists>t<n. cur' ! t < cur ! t))"
          proof (intro allI impI)
          fix cur' ch' assume "gs_steps vs ix (p # ps) (cur, ch) = Some (cur', ch')"
          then have r: "length cur' = n" "\<forall>j<n. cur' ! j \<le> cur[t := nx] ! j" "supported E cw P (lf cur')"
            using IH unfolding g by blast+
          have "cur' ! t < cur ! t" using r(2) t(1) at lt by fastforce
          moreover have "\<forall>j<n. cur' ! j \<le> cur ! j" using r(2) le' by (meson order_trans)
          ultimately show "length cur' = n \<and> (\<forall>i<n. cur' ! i \<le> cur ! i) \<and> supported E cw P (lf cur')
              \<and> (ch' \<longrightarrow> ch \<or> (\<exists>t<n. cur' ! t < cur ! t))"
            using r(1,3) t(1) by blast
          qed
        qed
      qed
    next
      case ge: False
      have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur, ch)"
        and h: "gs_throw vs ix (p # ps) cur = gs_throw vs ix ps cur"
        using ge vP by (simp_all add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def Let_def)
      show ?thesis unfolding g h by (rule IH0)
    qed
  qed
qed

subsection \<open>The passes\<close>

text \<open>After \<open>r\<close> passes from zero labels, every walk of the piece with at
  most \<open>r + 1\<close> vertices is accounted for.\<close>

definition relaxed :: "int list \<Rightarrow> nat \<Rightarrow> bool" where
  "relaxed lab r \<longleftrightarrow> (\<forall>W. Correctness.walk E W \<longrightarrow> set W \<subseteq> P \<longrightarrow> length W \<le> Suc r \<longrightarrow> lf lab (last W) \<le> cost cw W)"

definition tinv :: "int list \<Rightarrow> nat \<Rightarrow> bool" where
  "tinv lab r \<longleftrightarrow> length lab = n \<and> (\<forall>i<n. -2 * int n \<le> lab ! i \<and> lab ! i \<le> 0)
     \<and> realized E cw P (lf lab) \<and> supported E cw P (lf lab) \<and> relaxed lab r"

lemma relaxed_step:
  assumes r: "relaxed lab r" and g: "gs_ok E cw P (lf lab) (lf lab') ch"
  shows "relaxed lab' (Suc r)"
  unfolding relaxed_def
proof (intro allI impI)
  fix W assume w: "Correctness.walk E W" and s: "set W \<subseteq> P" and l: "length W \<le> Suc (Suc r)"
  have le: "\<forall>v\<in>P. lf lab' v \<le> lf lab v" and edge: "\<forall>u\<in>P. \<forall>v\<in>P. (u, v) \<in> E \<longrightarrow> lf lab' v \<le> lf lab u + cw u v"
    using g unfolding gs_ok_def by blast+
  have lW: "last W \<in> P" using w s by (cases W rule: rev_cases) (auto simp: Correctness.walk_def)
  show "lf lab' (last W) \<le> cost cw W"
  proof (cases "length W \<le> Suc r")
    case True
    then have "lf lab (last W) \<le> cost cw W" using r w s unfolding relaxed_def by blast
    then show ?thesis using le lW by (meson order_trans)
  next
    case False
    obtain W' v where W: "W = W' @ [v]" using w by (cases W rule: rev_cases) (auto simp: Correctness.walk_def)
    have ne: "W' \<noteq> []" using False W by auto
    have w': "Correctness.walk E W'" "(last W', v) \<in> E" using w ne walk_snoc[OF ne] W by auto
    have s': "set W' \<subseteq> P" "last W' \<in> P" "v \<in> P" using s W ne by auto
    have "lf lab (last W') \<le> cost cw W'" using r w'(1) s'(1) l W unfolding relaxed_def by auto
    moreover have "lf lab' v \<le> lf lab (last W') + cw (last W') v" using edge s'(2,3) w'(2) by blast
    ultimately show ?thesis using cost_snoc[OF ne] W by simp
  qed
qed

lemma gpass_tinv:
  assumes I: "tinv lab r" and g: "gpass vs ix lab = Some (lab', ch)"
  shows "tinv lab' (Suc r) \<and> (ch \<longrightarrow> (\<exists>t<n. lab' ! t < lab ! t))"
proof -
  have b: "length lab = n" "\<forall>i<n. - 2 * int n \<le> lab ! i" "realized E cw P (lf lab)"
    "\<forall>i<n. lab ! i \<le> 0" "supported E cw P (lf lab)" "relaxed lab r"
    using I by (simp_all add: tinv_def)
  have ok: "length lab' = n \<and> (\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> lab ! i)
      \<and> gs_ok E cw P (lf lab) (lf lab') ch"
    using gpass_ok[OF b(1,2,3)] g by simp
  have ps: "\<forall>(i, e) \<in> set (gs_edges vs). i < n \<and> e \<in> set (out_edges st0 (vs ! i))"
    by (auto simp: gs_edges_mem n_def)
  have st: "supported E cw P (lf lab') \<and> (ch \<longrightarrow> False \<or> (\<exists>t<n. lab' ! t < lab ! t))"
    using gs_throw_steps[OF b(1,4,5) ps, of False] g by (simp add: gpass_def)
  have "realized E cw P (lf lab')" using ok b(3) unfolding gs_ok_def by blast
  moreover have "relaxed lab' (Suc r)" using relaxed_step[OF b(6)] ok by blast
  moreover have "\<forall>i<n. lab' ! i \<le> 0" using ok b(4) by (meson order_trans)
  ultimately show ?thesis using ok st unfolding tinv_def by blast
qed

lemma gpass_throw:
  assumes I: "tinv lab r" and g: "gpass vs ix lab = None"
  shows "\<exists>l t. gs_throw vs ix (gs_edges vs) lab = Some (l, t) \<and> t < n \<and> length l = n
    \<and> (\<forall>i<n. l ! i \<le> 0) \<and> supported E cw P (lf l) \<and> l ! t < -2 * int n"
proof -
  have b: "length lab = n" "\<forall>i<n. lab ! i \<le> 0" "supported E cw P (lf lab)"
    using I by (simp_all add: tinv_def)
  have ps: "\<forall>(i, e) \<in> set (gs_edges vs). i < n \<and> e \<in> set (out_edges st0 (vs ! i))"
    by (auto simp: gs_edges_mem n_def)
  show ?thesis using gs_throw_steps[OF b ps, of False] g by (simp add: gpass_def)
qed

lemma gs_failure_cases:
  "tinv lab r \<Longrightarrow>
   (gs_loop vs ix k lab = GNeg \<longrightarrow> snd (gs_failure vs ix k prev lab) \<noteq> {}
      \<and> length (fst (gs_failure vs ix k prev lab)) = n
      \<and> (\<forall>i<n. fst (gs_failure vs ix k prev lab) ! i \<le> 0)
      \<and> supported E cw P (lf (fst (gs_failure vs ix k prev lab)))
      \<and> (\<forall>t\<in>snd (gs_failure vs ix k prev lab). t < n \<and> fst (gs_failure vs ix k prev lab) ! t < -2 * int n))
 \<and> (gs_loop vs ix k lab = GMore \<longrightarrow> 0 < k \<longrightarrow> (\<exists>lp. relaxed lp (r + k - 1) \<and> length lp = n
      \<and> snd (gs_failure vs ix k prev lab) \<noteq> {}
      \<and> length (fst (gs_failure vs ix k prev lab)) = n
      \<and> (\<forall>i<n. fst (gs_failure vs ix k prev lab) ! i \<le> 0)
      \<and> supported E cw P (lf (fst (gs_failure vs ix k prev lab)))
      \<and> (\<forall>t\<in>snd (gs_failure vs ix k prev lab). t < n \<and> fst (gs_failure vs ix k prev lab) ! t < lp ! t)))"
proof (induction k arbitrary: lab r prev)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "gpass vs ix lab")
    case None
    obtain l t where lt: "gs_throw vs ix (gs_edges vs) lab = Some (l, t)" "t < n" "length l = n"
      "\<forall>i<n. l ! i \<le> 0" "supported E cw P (lf l)" "l ! t < -2 * int n"
      using gpass_throw[OF Suc.prems None] by blast
    show ?thesis using None lt by simp
  next
    case (Some a)
    obtain lab' ch where a: "a = (lab', ch)" by (cases a)
    note gt = gpass_tinv[OF Suc.prems Some[unfolded a]]
    show ?thesis
    proof (cases ch)
      case False
      then show ?thesis using Some a by simp
    next
      case True
      have eqs: "gs_loop vs ix (Suc k) lab = gs_loop vs ix k lab'"
        "gs_failure vs ix (Suc k) prev lab = gs_failure vs ix k lab lab'"
        using Some a True by simp_all
      note IH = Suc.IH[OF conjunct1[OF gt], of lab]
      have more: "\<exists>lp. relaxed lp (r + Suc k - 1) \<and> length lp = n
          \<and> snd (gs_failure vs ix k lab lab') \<noteq> {}
          \<and> length (fst (gs_failure vs ix k lab lab')) = n
          \<and> (\<forall>i<n. fst (gs_failure vs ix k lab lab') ! i \<le> 0)
          \<and> supported E cw P (lf (fst (gs_failure vs ix k lab lab')))
          \<and> (\<forall>t\<in>snd (gs_failure vs ix k lab lab'). t < n \<and> fst (gs_failure vs ix k lab lab') ! t < lp ! t)"
        if m: "gs_loop vs ix k lab' = GMore"
      proof (cases k)
        case 0
        have "\<exists>t<n. lab' ! t < lab ! t" using gt True by blast
        then show ?thesis using 0 Suc.prems gt unfolding tinv_def by (intro exI[of _ lab]) (auto simp: n_def)
      next
        case (Suc k')
        then show ?thesis using IH m by auto
      qed
      show ?thesis unfolding eqs using IH more by auto
    qed
  qed
qed

end

subsection \<open>The witness\<close>

context pot_ctx
begin

text \<open>Under the hypotheses of \<open>trial_region_correct\<close>, a throw, or passes
  that run out with \<open>|U| \<le> 16\<close> or \<open>\<Delta> < 2\<close>, leave start positions, and the
  trace from each of them closes.\<close>

theorem trial_witness:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}" "vs \<noteq> []"
    and inv: "call_inv E cw (set vs) d"
    and fail: "trial_region N st0 to0 eid0 cst vs = GNeg \<or>
      (trial_region N st0 to0 eid0 cst vs = GMore \<and> (length vs \<le> 16 \<or> min d (4 * length vs) < 2))"
  shows "snd (trial_failure N st0 to0 eid0 cst vs) \<noteq> {} \<and>
    (\<forall>t\<in>snd (trial_failure N st0 to0 eid0 cst vs). t < length vs \<and>
      closes E cw (set vs) (\<lambda>v. fst (trial_failure N st0 to0 eid0 cst vs) ! (region vs (replicate N 0) ! v)) (vs ! t))"
proof -
  let ?n = "length vs"
  let ?k = "if ?n \<le> 16 then ?n else 2"
  let ?ix = "region vs (replicate N 0)"
  have idx: "\<And>i. i < ?n \<Longrightarrow> ?ix ! (vs ! i) = i" by (rule region_props[OF vs(1,2)]) simp_all
  interpret Pc: pot_piece N st0 to0 eid0 st1 to1 eid1 cst mass L S E cw vs ?ix
    by unfold_locales (use vs idx in auto)
  have defs: "Pc.P = set vs" "Pc.n = ?n" by (simp_all add: Pc.P_def Pc.n_def)
  define lab0 where "lab0 = replicate ?n (0::int)"
  have z: "Pc.lf lab0 v = 0" if "v \<in> set vs" for v using that Pc.ixP by (simp add: Pc.lf_def lab0_def defs)
  have t0: "Pc.tinv lab0 0"
    unfolding Pc.tinv_def
  proof (intro conjI)
    show "realized E cw Pc.P (Pc.lf lab0)"
      unfolding realized_def walks_to_def using z by (intro ballI bexI[of _ "[_]"]) (auto simp: defs)
    show "supported E cw Pc.P (Pc.lf lab0)" using z by (simp add: supported_def defs)
    show "Pc.relaxed lab0 0"
      unfolding Pc.relaxed_def
    proof (intro allI impI)
      fix W assume "Correctness.walk E W" "set W \<subseteq> Pc.P" "length W \<le> Suc 0"
      then obtain v where "W = [v]" "v \<in> set vs" by (cases W) (auto simp: defs Correctness.walk_def)
      then show "Pc.lf lab0 (last W) \<le> cost cw W" using z by simp
    qed
  qed (simp_all add: lab0_def defs)
  have tr: "trial_region N st0 to0 eid0 cst vs = gs_loop vs ?ix ?k lab0" by (simp add: trial_region_def lab0_def)
  have tf: "trial_failure N st0 to0 eid0 cst vs = gs_failure vs ?ix ?k lab0 lab0"
    by (simp add: trial_failure_def lab0_def)
  note gc = Pc.gs_failure_cases[OF t0, of ?k lab0]
  have k1: "0 < ?k" using vs(3) by simp
  have fin: "finite (set vs)" by simp
  have lower: "\<forall>(u, v)\<in>E. -2 \<le> cw u v" using lowc by auto
  have lfv: "Pc.lf l (vs ! t) = l ! t" if "t < ?n" for l t using idx[OF that] by (simp add: Pc.lf_def)
  have nonpos: "\<forall>v\<in>set vs. Pc.lf l v \<le> 0" if "\<forall>i<?n. l ! i \<le> 0" for l
    using that Pc.ixP by (auto simp: Pc.lf_def defs)
  have card: "card (set vs) = ?n" using vs(1) by (simp add: distinct_card)
  let ?F = "trial_failure N st0 to0 eid0 cst vs"
  from fail show ?thesis
  proof
    assume neg: "trial_region N st0 to0 eid0 cst vs = GNeg"
    have g: "snd ?F \<noteq> {} \<and> length (fst ?F) = ?n \<and> (\<forall>i<?n. fst ?F ! i \<le> 0)
      \<and> supported E cw (set vs) (Pc.lf (fst ?F)) \<and> (\<forall>t\<in>snd ?F. t < ?n \<and> fst ?F ! t < -2 * int ?n)"
      using gc neg unfolding tr tf defs by blast
    have "closes E cw (set vs) (Pc.lf (fst ?F)) (vs ! t)" if t: "t \<in> snd ?F" for t
      by (rule floor_closes[OF fin _ nonpos _ lower]) (use g t lfv card in auto)
    then show ?thesis using g unfolding Pc.lf_def by blast
  next
    assume more: "trial_region N st0 to0 eid0 cst vs = GMore \<and> (?n \<le> 16 \<or> min d (4 * ?n) < 2)"
    obtain lp where lp: "Pc.relaxed lp (?k - 1)" "length lp = ?n" "snd ?F \<noteq> {}" "length (fst ?F) = ?n"
      "\<forall>i<?n. fst ?F ! i \<le> 0" "supported E cw (set vs) (Pc.lf (fst ?F))"
      "\<forall>t\<in>snd ?F. t < ?n \<and> fst ?F ! t < lp ! t"
      using gc more k1 unfolding tr tf defs by auto
    have "closes E cw (set vs) (Pc.lf (fst ?F)) (vs ! t)" if t: "t \<in> snd ?F" for t
    proof -
      have t': "t < ?n" "Pc.lf (fst ?F) (vs ! t) < Pc.lf lp (vs ! t)" using lp(7) t lfv by auto
      have bf: "Pc.lf lp (vs ! t) \<le> cost cw W"
        if "Correctness.walk E W" "set W \<subseteq> set vs" "length W \<le> Suc (?k - 1)" "last W = vs ! t" for W
        using lp(1) that unfolding Pc.relaxed_def defs by auto
      show ?thesis
      proof (cases "?n \<le> 16")
        case True
        show ?thesis
          by (rule pass_closes[OF fin lp(6) nonpos[OF lp(5)] _ t'(2)]) (use t'(1) bf True card in auto)
      next
        case False
        have d2: "min d (4 * card (set vs)) < 2" using more False card by simp
        have i2: "call_inv E cw (set vs) (min d (4 * card (set vs)))"
          using inv unfolding call_inv_def min_def by auto
        show ?thesis
          by (rule second_pass_closes[OF fin lp(6) nonpos[OF lp(5)] _ t'(2) _ i2 order_refl fin d2])
            (use t'(1) bf False in auto)
      qed
    qed
    then show ?thesis using lp(3,7) unfolding Pc.lf_def by blast
  qed
qed

end

end
