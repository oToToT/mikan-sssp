section \<open>Bounded relaxation passes on a region\<close>
theory Potential_Model
  imports Merge_Valid
begin

locale split_data =
  fixes N :: nat and st0 to0 eid0 st1 to1 eid1 :: "nat list" and cst :: "int list" and mass :: "nat list"
    and L S :: nat

locale split_ctx = split_data +
  assumes csr0: "length st0 = Suc N" "sorted st0" "st0 ! N = length to0" "length eid0 = length to0"
      "\<And>e. e < length to0 \<Longrightarrow> to0 ! e < N \<and> eid0 ! e < length cst"
    and csr1: "length st1 = Suc N" "sorted st1" "st1 ! N = length to1" "length eid1 = length to1"
      "\<And>e. e < length to1 \<Longrightarrow> to1 ! e < N \<and> eid1 ! e < length cst"
    and mdeg: "\<And>v. v < N \<Longrightarrow> deg st0 v + deg st1 v < mass ! v"
    and mlen: "length mass = N"
    and S: "S = 384 * L" and L: "1 \<le> L" "L \<le> 64"

locale potential_ops = split_data
begin

text \<open>\<open>region\<close> as far as the index array goes.\<close>

definition region :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "region vs ix = fold (\<lambda>i a. a[vs ! i := i]) [0..<length vs] ix"

lemma region_props:
  assumes "distinct vs" "set vs \<subseteq> {..<N}" "length ix = N"
  shows "length (region vs ix) = N" "\<And>i. i < length vs \<Longrightarrow> region vs ix ! (vs ! i) = i"
proof -
  have "length (fold (\<lambda>i a. a[vs ! i := i]) [0..<k] ix) = N \<and>
        (\<forall>i<k. fold (\<lambda>i a. a[vs ! i := i]) [0..<k] ix ! (vs ! i) = i)" if "k \<le> length vs" for k
    using that
  proof (induction k)
    case 0 then show ?case using assms(3) by simp
  next
    case (Suc k)
    have vk: "vs ! k < N" using assms(2) Suc.prems by (simp add: subset_iff)
    have ne: "vs ! k \<noteq> vs ! i" if "i < k" for i
      using assms(1) that Suc.prems by (simp add: nth_eq_iff_index_eq)
    show ?case using Suc vk ne by (auto simp: less_Suc_eq nth_list_update)
  qed
  from this[OF order_refl] show "length (region vs ix) = N" "\<And>i. i < length vs \<Longrightarrow> region vs ix ! (vs ! i) = i"
    by (simp_all add: region_def)
qed

subsection \<open>The Gauss--Seidel passes\<close>

definition gs_edges :: "nat list \<Rightarrow> (nat \<times> nat) list" where
  "gs_edges vs = concat (map (\<lambda>i. map (\<lambda>e. (i, e)) (out_edges st0 (vs ! i))) [0..<length vs])"

lemma gs_edges_mem: "(i, e) \<in> set (gs_edges vs) \<longleftrightarrow> i < length vs \<and> e \<in> set (out_edges st0 (vs ! i))"
  by (auto simp: gs_edges_def)

text \<open>One pass, updating the labels in place; \<open>None\<close> is the throw at the floor.\<close>

fun gs_steps :: "nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> int list \<times> bool \<Rightarrow> (int list \<times> bool) option" where
  "gs_steps vs ix [] s = Some s"
| "gs_steps vs ix ((i, e) # ps) (lab, ch) = (let v = to0 ! e in
     if v \<notin> set vs then gs_steps vs ix ps (lab, ch) else
     let nx = lab ! i + cst ! (eid0 ! e); t = ix ! v in
     if nx < lab ! t then (if nx < - 2 * int (length vs) then None else gs_steps vs ix ps (lab[t := nx], True))
     else gs_steps vs ix ps (lab, ch))"

definition gpass :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list \<times> bool) option" where
  "gpass vs ix lab = gs_steps vs ix (gs_edges vs) (lab, False)"

datatype gres = GNeg | GDone "int list" | GMore

fun gs_loop :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> gres" where
  "gs_loop vs ix 0 lab = GMore"
| "gs_loop vs ix (Suc k) lab = (case gpass vs ix lab of None \<Rightarrow> GNeg
     | Some (lab', ch) \<Rightarrow> if ch then gs_loop vs ix k lab' else GDone lab')"

end

locale pot_ctx = split_ctx N st0 to0 eid0 st1 to1 eid1 cst mass L S + potential_ops N st0 to0 eid0 st1 to1 eid1 cst mass L S
  for N st0 to0 eid0 st1 to1 eid1 cst mass L S +
  fixes E :: "(nat \<times> nat) set" and cw :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes E0: "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> (x, to0 ! e) \<in> E \<and> cst ! (eid0 ! e) = cw x (to0 ! e)"
    and E1: "\<And>y e. y < N \<Longrightarrow> e \<in> set (out_edges st1 y) \<Longrightarrow> (to1 ! e, y) \<in> E \<and> cst ! (eid1 ! e) = cw (to1 ! e) y"
    and E0': "\<And>x y. (x, y) \<in> E \<Longrightarrow> x < N \<and> (\<exists>e \<in> set (out_edges st0 x). to0 ! e = y)"
    and E1': "\<And>x y. (x, y) \<in> E \<Longrightarrow> y < N \<and> (\<exists>e \<in> set (out_edges st1 y). to1 ! e = x)"
    and lowc: "\<And>x y. (x, y) \<in> E \<Longrightarrow> -2 \<le> cw x y"

text \<open>The facts about one piece: its vertices are distinct, and the index array points into it.\<close>

locale pot_piece = pot_ctx +
  fixes vs :: "nat list" and ix :: "nat list"
  assumes dvs: "distinct vs" and vsN: "set vs \<subseteq> {..<N}"
    and ix: "\<And>i. i < length vs \<Longrightarrow> ix ! (vs ! i) = i"
begin

definition P :: "nat set" where "P = set vs"
definition n :: nat where "n = length vs"
definition lf :: "int list \<Rightarrow> nat \<Rightarrow> int" where "lf lab v = lab ! (ix ! v)"

lemma card_P: "card P = n" using dvs by (simp add: P_def n_def distinct_card)

lemma ixP: "v \<in> P \<Longrightarrow> ix ! v < n \<and> vs ! (ix ! v) = v"
proof -
  assume "v \<in> P"
  then obtain i where i: "i < n" "vs ! i = v" by (auto simp: P_def n_def in_set_conv_nth)
  then show ?thesis using ix[of i] by (simp add: n_def)
qed

lemma vsP: "i < n \<Longrightarrow> vs ! i \<in> P \<and> vs ! i < N"
proof -
  assume "i < n"
  then have "vs ! i \<in> set vs" by (simp add: n_def)
  then show ?thesis using vsN by (auto simp: P_def)
qed

definition floor_hit :: bool where
  "floor_hit \<longleftrightarrow> (\<exists>W. Correctness.walk E W \<and> set W \<subseteq> P \<and> cost cw W < -2 * int (card P))"

definition step_inv :: "int list \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> bool" where
  "step_inv lab cur ch \<longleftrightarrow> length cur = n \<and> (\<forall>i<n. - 2 * int n \<le> cur ! i \<and> cur ! i \<le> lab ! i)
     \<and> realized E cw P (lf cur) \<and> (ch \<longrightarrow> \<not> feasible E cw P (lf lab)) \<and> (\<not> ch \<longrightarrow> cur = lab)"

lemma realized_snoc:
  assumes "realized E cw P l" "u \<in> P" "v \<in> P" "(u, v) \<in> E"
  shows "\<exists>W \<in> walks_to E P v. cost cw W \<le> l u + cw u v"
proof -
  obtain W where W: "W \<in> walks_to E P u" "cost cw W \<le> l u" using assms(1,2) unfolding realized_def by blast
  have ne: "W \<noteq> []" using W(1) by (auto simp: walks_to_def Correctness.walk_def)
  have "W @ [v] \<in> walks_to E P v"
    using W(1) ne assms(3,4) by (auto simp: walks_to_def walk_snoc)
  moreover have "cost cw (W @ [v]) = cost cw W + cw u v" using cost_snoc[OF ne] W(1) by (simp add: walks_to_def)
  ultimately show ?thesis using W(2) by (intro bexI[of _ "W @ [v]"]) auto
qed

lemma gs_steps_ok:
  "step_inv lab cur ch \<Longrightarrow> (\<forall>(i, e) \<in> set ps. i < n \<and> e \<in> set (out_edges st0 (vs ! i))) \<Longrightarrow>
   (case gs_steps vs ix ps (cur, ch) of None \<Rightarrow> floor_hit
    | Some (cur', ch') \<Rightarrow> step_inv lab cur' ch' \<and> (\<forall>i<n. cur' ! i \<le> cur ! i)
        \<and> (\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)))"
proof (induction ps arbitrary: cur ch)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  obtain i e where p: "p = (i, e)" by (cases p)
  have ie: "i < n" "e \<in> set (out_edges st0 (vs ! i))" using Cons.prems(2) p by auto
  have ps: "\<forall>(i, e) \<in> set ps. i < n \<and> e \<in> set (out_edges st0 (vs ! i))" using Cons.prems(2) by auto
  note I = Cons.prems(1)[unfolded step_inv_def]
  define v where "v = to0 ! e"
  have uP: "vs ! i \<in> P" "vs ! i < N" "ix ! (vs ! i) = i" using vsP[OF ie(1)] ix ie(1) by (auto simp: n_def)
  have Ec: "(vs ! i, v) \<in> E" "cst ! (eid0 ! e) = cw (vs ! i) v" using E0[OF uP(2) ie(2)] by (simp_all add: v_def)
  show ?case
  proof (cases "v \<in> P")
    case False
    then have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur, ch)"
      by (simp add: p v_def[symmetric] P_def)
    show ?thesis using Cons.IH[OF Cons.prems(1) ps] False unfolding g v_def
      by (auto split: option.splits simp: p)
  next
    case vP: True
    define t where "t = ix ! v"
    have t: "t < n" "vs ! t = v" using ixP[OF vP] by (simp_all add: t_def)
    define nx where "nx = cur ! i + cst ! (eid0 ! e)"
    have nx: "nx = lf cur (vs ! i) + cw (vs ! i) v" using Ec(2) uP(3) by (simp add: nx_def lf_def)
    obtain W where W: "W \<in> walks_to E P v" "cost cw W \<le> nx"
      using realized_snoc[OF _ uP(1) vP Ec(1)] I nx by blast
    show ?thesis
    proof (cases "nx < cur ! t")
      case lt: True
      show ?thesis
      proof (cases "nx < - 2 * int n")
        case True
        then have "gs_steps vs ix (p # ps) (cur, ch) = None"
          using lt vP by (simp add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def n_def Let_def)
        moreover have floor_hit
          using W True card_P unfolding floor_hit_def walks_to_def by (intro exI[of _ W]) auto
        ultimately show ?thesis by simp
      next
        case nf: False
        have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur[t := nx], True)"
          using lt nf vP by (simp add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def n_def Let_def)
        have upd: "lf (cur[t := nx]) w = (if w = v then nx else lf cur w)" if "w \<in> P" for w
          using ixP[OF that] t I by (auto simp: lf_def t_def nth_list_update)
        have re: "realized E cw P (lf (cur[t := nx]))"
          unfolding realized_def
        proof
          fix w assume w: "w \<in> P"
          show "\<exists>W \<in> walks_to E P w. cost cw W \<le> lf (cur[t := nx]) w"
          proof (cases "w = v")
            case True then show ?thesis using W upd[OF w] by auto
          next
            case False then show ?thesis using I w upd[OF w] unfolding realized_def by auto
          qed
        qed
        have nfe: "\<not> feasible E cw P (lf lab)"
        proof (cases ch)
          case True then show ?thesis using I by simp
        next
          case False
          then have "cur = lab" using I by simp
          then have "lf lab (vs ! i) + cw (vs ! i) v < lf lab v" using lt nx by (simp add: lf_def t_def)
          then show ?thesis using uP(1) vP Ec(1) unfolding feasible_def by fastforce
        qed
        have S1: "step_inv lab (cur[t := nx]) True"
          unfolding step_inv_def using I t lt nf re nfe by (auto simp: nth_list_update)
        note IH = Cons.IH[OF S1 ps]
        show ?thesis
        proof (cases "gs_steps vs ix ps (cur[t := nx], True)")
          case None then show ?thesis using IH g by simp
        next
          case (Some r)
          obtain cur' ch' where r: "r = (cur', ch')" by (cases r)
          have R: "step_inv lab cur' ch'" "\<forall>j<n. cur' ! j \<le> cur[t := nx] ! j"
            "\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur[t := nx] ! i + cw (vs ! i) (to0 ! e)"
            using IH Some r by simp_all
          have mono: "\<forall>j<n. cur' ! j \<le> cur ! j"
            using R(2) lt I t by (auto simp: nth_list_update split: if_splits)
          have ln: "length cur = n" using I by simp
          have "cur[t := nx] ! t = nx" using t(1) ln by simp
          then have "cur' ! t \<le> nx" using R(2) t(1) by metis
          moreover have "nx = cur ! i + cw (vs ! i) (to0 ! e)" using Ec(2) by (simp add: nx_def v_def)
          ultimately have here: "cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
            by (simp add: t_def v_def)
          have rest: "\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
          proof (intro ballI impI, clarify)
            fix j e' assume a: "(j, e') \<in> set ps" "to0 ! e' \<in> P"
            have "j < n" using ps a(1) by auto
            then have "cur[t := nx] ! j \<le> cur ! j" using lt t I by (auto simp: nth_list_update)
            then show "cur' ! (ix ! (to0 ! e')) \<le> cur ! j + cw (vs ! j) (to0 ! e')" using R(3) a by fastforce
          qed
          have G: "gs_steps vs ix (p # ps) (cur, ch) = Some (cur', ch')" using g Some r by simp
          show ?thesis unfolding G using R(1) mono here rest by (simp add: p)
        qed
      qed
    next
      case ge: False
      have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur, ch)"
        using ge vP by (simp add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def Let_def)
      have here: "cur ! t \<le> cur ! i + cw (vs ! i) v" using ge nx uP(3) by (simp add: lf_def)
      note IH = Cons.IH[OF Cons.prems(1) ps]
      show ?thesis
      proof (cases "gs_steps vs ix ps (cur, ch)")
        case None then show ?thesis using IH g by simp
      next
        case (Some r)
        obtain cur' ch' where r: "r = (cur', ch')" by (cases r)
        have R: "step_inv lab cur' ch'" "\<forall>j<n. cur' ! j \<le> cur ! j"
          "\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
          using IH Some r by simp_all
        have "cur' ! t \<le> cur ! t" using R(2) t(1) by blast
        then have "cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
          using here by (simp add: t_def v_def)
        moreover have G: "gs_steps vs ix (p # ps) (cur, ch) = Some (cur', ch')" using g Some r by simp
        ultimately show ?thesis unfolding G using R by (simp add: p)
      qed
    qed
  qed
qed

lemma gpass_ok:
  assumes l: "length lab = n" "\<forall>i<n. - 2 * int n \<le> lab ! i" and re: "realized E cw P (lf lab)"
  shows "case gpass vs ix lab of None \<Rightarrow> floor_hit
    | Some (lab', ch) \<Rightarrow> length lab' = n \<and> (\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> lab ! i)
        \<and> gs_ok E cw P (lf lab) (lf lab') ch \<and> (\<not> ch \<longrightarrow> lab' = lab)"
proof -
  have S0: "step_inv lab lab False" using l re by (simp add: step_inv_def)
  have ps: "\<forall>(i, e) \<in> set (gs_edges vs). i < n \<and> e \<in> set (out_edges st0 (vs ! i))"
    by (auto simp: gs_edges_mem n_def)
  note G = gs_steps_ok[OF S0 ps]
  show ?thesis
  proof (cases "gpass vs ix lab")
    case None then show ?thesis using G by (simp add: gpass_def)
  next
    case (Some r)
    obtain lab' ch where r: "r = (lab', ch)" by (cases r)
    have R: "step_inv lab lab' ch"
      "\<forall>(i, e) \<in> set (gs_edges vs). to0 ! e \<in> P \<longrightarrow> lab' ! (ix ! (to0 ! e)) \<le> lab ! i + cw (vs ! i) (to0 ! e)"
      using G Some r by (simp_all add: gpass_def)
    note I = R(1)[unfolded step_inv_def]
    have edge: "lf lab' v \<le> lf lab u + cw u v" if uv: "u \<in> P" "v \<in> P" "(u, v) \<in> E" for u v
    proof -
      obtain e where e: "e \<in> set (out_edges st0 u)" "to0 ! e = v" using E0'[OF uv(3)] by blast
      have u: "ix ! u < n" "vs ! (ix ! u) = u" using ixP[OF uv(1)] by simp_all
      have "(ix ! u, e) \<in> set (gs_edges vs)" using u e(1) by (simp add: gs_edges_mem n_def)
      then show ?thesis using R(2) e(2) uv(2) u(2) by (fastforce simp: lf_def)
    qed
    have g: "gs_ok E cw P (lf lab) (lf lab') ch"
      unfolding gs_ok_def
    proof (intro conjI ballI impI)
      fix v assume "v \<in> P"
      then show "lf lab' v \<le> lf lab v" using I ixP by (simp add: lf_def)
    next
      fix u v assume "u \<in> P" "v \<in> P" "(u, v) \<in> E"
      then show "lf lab' v \<le> lf lab u + cw u v" by (rule edge)
    next
      show "realized E cw P (lf lab')" using I by simp
    next
      show "ch \<longleftrightarrow> \<not> feasible E cw P (lf lab)"
      proof
        assume "ch" then show "\<not> feasible E cw P (lf lab)" using I by simp
      next
        assume nf: "\<not> feasible E cw P (lf lab)"
        show ch
        proof (rule ccontr)
          assume "\<not> ch"
          then have "lab' = lab" using I by simp
          then have "feasible E cw P (lf lab)" using edge unfolding feasible_def by simp
          then show False using nf by simp
        qed
      qed
    qed
    show ?thesis using Some r I g by simp
  qed
qed

lemma gs_loop_cases:
  "passes E cw P r Ls chs \<Longrightarrow> (\<forall>r'<r. chs r') \<Longrightarrow> Ls r = lf lab \<Longrightarrow> length lab = n
   \<Longrightarrow> (\<forall>i<n. - 2 * int n \<le> lab ! i \<and> lab ! i \<le> 0) \<Longrightarrow>
   (gs_loop vs ix k lab = GNeg \<longrightarrow> (\<exists>r' Ls' chs'. r' < r + k \<and> passes E cw P r' Ls' chs' \<and> floor_hit))
 \<and> (gs_loop vs ix k lab = GMore \<longrightarrow> (\<exists>Ls' chs'. passes E cw P (r + k) Ls' chs' \<and> (\<forall>r'<r + k. chs' r')))
 \<and> (\<forall>lab'. gs_loop vs ix k lab = GDone lab' \<longrightarrow> length lab' = n
      \<and> (\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> 0) \<and> feasible E cw P (lf lab'))"
proof (induction k arbitrary: r Ls chs lab)
  case 0 then show ?case by auto
next
  case (Suc k)
  have re: "realized E cw P (lf lab)" using passes_realized[OF Suc.prems(1) order_refl] Suc.prems(3) by simp
  have lo: "\<forall>i<n. - 2 * int n \<le> lab ! i" using Suc.prems(5) by simp
  note G = gpass_ok[OF Suc.prems(4) lo re]
  show ?case
  proof (cases "gpass vs ix lab")
    case None
    then have "floor_hit" using G by simp
    moreover have "r < r + Suc k" by simp
    ultimately show ?thesis using None Suc.prems(1) by (auto intro!: exI[of _ r])
  next
    case (Some x)
    obtain lab' ch where x: "x = (lab', ch)" by (cases x)
    have R: "length lab' = n" "\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> lab ! i"
      "gs_ok E cw P (lf lab) (lf lab') ch" "\<not> ch \<longrightarrow> lab' = lab" using G Some x by simp_all
    show ?thesis
    proof (cases ch)
      case False
      have fe: "feasible E cw P (lf lab)" using R(3) False unfolding gs_ok_def by simp
      have "gs_loop vs ix (Suc k) lab = GDone lab" using Some x False R(4) by simp
      then show ?thesis using fe Suc.prems(4,5) by simp
    next
      case True
      define Ls' where "Ls' = Ls(Suc r := lf lab')"
      define chs' where "chs' = chs(r := True)"
      have pa: "passes E cw P (Suc r) Ls' chs'"
        using Suc.prems(1,3) R(3) True unfolding passes_def Ls'_def chs'_def by (auto simp: less_Suc_eq)
      have ch': "\<forall>r'<Suc r. chs' r'" using Suc.prems(2) by (simp add: chs'_def less_Suc_eq)
      have b': "\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> 0" using R(2) Suc.prems(5) by fastforce
      note IH = Suc.IH[OF pa ch' _ R(1) b'] 
      have eq: "gs_loop vs ix (Suc k) lab = gs_loop vs ix k lab'" using Some x True by simp
      show ?thesis unfolding eq using IH by (simp add: Ls'_def)
    qed
  qed
qed

end

end
