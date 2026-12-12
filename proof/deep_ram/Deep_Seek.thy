section \<open>Finding the first restart center in a residual division\<close>
theory Deep_Seek
  imports Deep_Route
begin

text \<open>Visit siblings in the order of the child table. The workspace
  passes from one child to the next. Each subtree returns just its
  first restart center, or None if all its leaves satisfy the cutoff.
  The traversal does not retain the frontier of an unsuccessful attempt.\<close>

definition first_restart where
  "first_restart vol M fuel xs =
    map_option (the \<circ> snd) (List.find (\<lambda>p. M < fuel * vol (fst p)) xs)"

lemma first_restart_append:
  "first_restart vol M fuel (xs @ ys) =
    (case first_restart vol M fuel xs of None \<Rightarrow> first_restart vol M fuel ys | Some s \<Rightarrow> Some s)"
  unfolding first_restart_def by (induction xs) (simp_all add: comp_def split: if_splits)

type_synonym seek_result = "nat option \<times> band_ram.rws"

primrec rseek_list ::
  "(nat list \<Rightarrow> nat \<Rightarrow> band_ram.rws \<Rightarrow> seek_result tick) \<Rightarrow>
   (nat list \<times> nat) list \<Rightarrow> band_ram.rws \<Rightarrow> seek_result tick" where
  "rseek_list seek_fn [] W = step 1 (None,W)"
| "rseek_list seek_fn (z#zs) W = do {
     a \<leftarrow> seek_fn (fst z) (snd z) W;
     b \<leftarrow> rseek_list seek_fn zs (snd a);
     first \<leftarrow> step 1 (case fst a of None \<Rightarrow> fst b | Some s \<Rightarrow> Some s);
     tret (first,snd b) }"

context band_ram
begin

primrec rseek ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> rws \<Rightarrow> seek_result tick" where
  "rseek 0 M fuel ctr_opt vs e W = step 1 (None,W)"
| "rseek (Suc f) M fuel ctr_opt vs e W = do {
    fk \<leftarrow> step 1 (case ctr_opt of None \<Rightarrow> 0 | Some _ \<Rightarrow> 2);
    a \<leftarrow> rroute mass vs M fuel d e fk;
    _ \<leftarrow> step 2 ();
    if fst a then
      (if snd a then tret (ctr_opt,W)
       else do {
         b \<leftarrow> rbranch vs W;
         (case fst (snd b) of RNode ps ks t bi os w bo \<Rightarrow>
           rseek_list (rseek f M fuel (fst b)) ks (snd (snd b))) })
    else tret (None,W) }"

definition seek_units where
  "seek_units tr = 2 * route_units G.vol tr + expanded_work (\<lambda>A. branch_factor * G.vol A) tr"

lemma seek_units_split:
  "seek_units (Residual_Split A cs) =
    2 * (2 * G.vol A + 6) + branch_factor * G.vol A + sum_list (map seek_units cs)"
  by (induction cs) (simp_all add: seek_units_def algebra_simps)

lemma seek_list_spec:
  fixes subtrees :: "nat list \<Rightarrow> nat \<Rightarrow> nat residual"
  assumes children: "\<And>vs e W. (vs,e) \<in> set ks \<Longrightarrow> rws_ok W \<Longrightarrow>
      fst (tval (seek_fn vs e W)) = first_restart G.vol M fuel (frontier (subtrees vs e)) \<and>
      rws_ok (snd (tval (seek_fn vs e W))) \<and>
      ttime (seek_fn vs e W) + 1 \<le> seek_units (subtrees vs e)"
    and W: "rws_ok W"
  defines "cs \<equiv> map (\<lambda>(vs,e). subtrees vs e) ks"
  shows "fst (tval (rseek_list seek_fn ks W)) = first_restart G.vol M fuel (concat (map frontier cs)) \<and>
      rws_ok (snd (tval (rseek_list seek_fn ks W))) \<and>
      ttime (rseek_list seek_fn ks W) \<le> 1 + sum_list (map seek_units cs)"
  unfolding cs_def using W children
proof (induction ks arbitrary: W)
  case Nil then show ?case by (simp add: first_restart_def)
next
  case (Cons z zs)
  obtain vs e where z: "z = (vs,e)" by (cases z)
  note A = Cons.prems(2)[OF _ Cons.prems(1), of vs e]
  have a: "fst (tval (seek_fn vs e W)) = first_restart G.vol M fuel (frontier (subtrees vs e))"
      "rws_ok (snd (tval (seek_fn vs e W)))"
      "ttime (seek_fn vs e W) + 1 \<le> seek_units (subtrees vs e)" using A z by auto
  have tail: "\<And>xs h Y. (xs,h) \<in> set zs \<Longrightarrow> rws_ok Y \<Longrightarrow>
      fst (tval (seek_fn xs h Y)) = first_restart G.vol M fuel (frontier (subtrees xs h)) \<and>
      rws_ok (snd (tval (seek_fn xs h Y))) \<and>
      ttime (seek_fn xs h Y) + 1 \<le> seek_units (subtrees xs h)"
    by (rule Cons.prems(2)) auto
  note IH = Cons.IH[OF a(2) tail]
  show ?case using IH a(3) by (simp add: z a(1) first_restart_append; arith)
qed

abbreviation "seek_tag q e \<equiv> if e < d then q else None"
abbreviation "seek_flag q \<equiv> (case q of None \<Rightarrow> 0 | Some _ \<Rightarrow> (2::nat))"

lemma seek_tag_eq: "seek_tag q e = child_tag d e (seek_flag q) (the q)"
  by (cases q) (auto simp: child_tag_def)

lemma seek_spec:
  fixes depth_bits :: nat and X :: "nat set"
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and P: "set vs \<subseteq> X" and vs: "sorted_wrt (<) vs" and W: "rws_ok W"
    and level: "i+j = 8 * depth_bits"
    and shrink: "seek_tag q e = None \<Longrightarrow> 8^j * G.vol (set vs) \<le> 7^j * G.vol X"
  defines "tree \<equiv> divide_to_cutoff X G.vol depth_bits (B.division_children budget_trial)"
    and "seek_run \<equiv> rseek (Suc i) (G.vol X) (2^depth_bits) q vs e W"
  shows "fst (tval seek_run) = first_restart G.vol (G.vol X) (2^depth_bits)
           (frontier (tree i (set vs) (seek_tag q e))) \<and>
         rws_ok (snd (tval seek_run)) \<and> ttime seek_run + 1 \<le> seek_units (tree i (set vs) (seek_tag q e))"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  let ?M = "G.vol X" and ?fuel = "(2::nat)^depth_bits"
  show ?thesis unfolding seek_run_def using P vs W level shrink
  proof (induction i arbitrary: vs q e W j rule: less_induct)
    case (less i)
    let ?a = "rroute mass vs ?M ?fuel d e (seek_flag q)"
    let ?P = "set vs" and ?b = "rbranch vs W"
    note p = less.prems(1) and v = less.prems(2) and w0 = less.prems(3)
    have PV: "?P \<subseteq> V" by (rule subset_trans[OF p X])
    note R = rroute_tree[OF v refl seek_tag_eq[of e q] X inv less.prems(4)]
    note V = rroute_value[where M="?M" and depth_bits=depth_bits, OF v refl seek_tag_eq[of e q]]
    note time = rroute_volume[where M="?M" and fuel="?fuel" and e=e and fk="seek_flag q", OF PV v refl]
    show ?case
    proof (cases "fst (tval ?a) \<and> \<not> snd (tval ?a)")
      case False
      have leaf: "tree i ?P (seek_tag q e) = Residual_Leaf ?P (seek_tag q e)"
        unfolding tree_def using R(1) False less.prems(5) by simp
      show ?thesis unfolding leaf
        using w0 time False V
        by (cases q; cases "e < d"; cases "?M < ?fuel * G.vol ?P";
            simp add: first_restart_def seek_units_def; linarith)
    next
      case True
      have pos: "0 < i" by (rule R(2)[OF _ True]) (erule less.prems(5))
      have big: "?M < ?fuel * G.vol ?P" and plain: "seek_tag q e = None" using True V by auto
      have ne: "?P \<noteq> {}" using big by (auto simp: G.vol_def)
      obtain ps ks t bi os dw bo where node: "fst (snd (tval ?b)) = RNode ps ks t bi os dw bo"
        by (cases "fst (snd (tval ?b))") auto
      let ?ctr = "fst (tval ?b)" and ?W1 = "snd (snd (tval ?b))"
      let ?sub = "\<lambda>xs h. tree (i-1) (set xs) (seek_tag ?ctr h)"
      let ?cs = "map (\<lambda>(xs,h). ?sub xs h) ks"
      let ?call = "rseek i ?M ?fuel ?ctr"
      let ?tail = "rseek_list ?call ks ?W1"
      note kids = branch_children[OF PV v refl w0 node]
      have split: "tree i ?P (seek_tag q e) = Residual_Split ?P ?cs"
        unfolding tree_def
        using less.prems(5) by (simp only: R(1) True if_True kids[symmetric] map_map comp_def case_prod_unfold fst_conv snd_conv; simp)
      have sort: "nsorted (fst (snd (tval ?b)))" and w1: "rws_ok ?W1"
        unfolding branch_projection by (rule rshape_spec(2,3)[OF PV v refl w0])+
      have step: "fst (tval (?call xs h Y)) = first_restart G.vol ?M ?fuel (frontier (?sub xs h)) \<and>
          rws_ok (snd (tval (?call xs h Y))) \<and> ttime (?call xs h Y) + 1 \<le> seek_units (?sub xs h)"
        if hit: "(xs,h) \<in> set ks" and Y: "rws_ok Y" for xs h Y
      proof -
        have mem: "(set xs,seek_tag ?ctr h) \<in> set (B.division_children budget_trial ?P)"
          unfolding kids[symmetric] set_map by (rule image_eqI[OF _ hit]) simp
        have sub: "set xs \<subseteq> X" by (rule subset_trans[OF C.sub[OF p big mem] p])
        have xs: "sorted_wrt (<) xs" using sort hit by (auto simp: node nsorted_def)
        have level': "i-1 + Suc j = 8 * depth_bits" using pos less.prems(4) by arith
        have cost: "8^(Suc j) * G.vol (set xs) \<le> 7^(Suc j) * ?M" if tag: "seek_tag ?ctr h = None"
        proof -
          have shrink: "8 * G.vol (set xs) \<le> 7 * G.vol ?P"
            by (rule C.shrink[OF p big mem[unfolded tag]])
          have "8^j * (8 * G.vol (set xs)) \<le> 8^j * (7 * G.vol ?P)" by (rule mult_le_mono2[OF shrink])
          also have "\<dots> = 7 * (8^j * G.vol ?P)" by (simp add: mult_ac)
          also have "\<dots> \<le> 7 * (7^j * ?M)" by (rule mult_le_mono2[OF less.prems(5)[OF plain]])
          finally show ?thesis by (simp add: mult_ac)
        qed
        have prev: "i-1 < i" "Suc (i-1) = i" using pos by arith+
        show ?thesis by (rule less.IH[OF prev(1) sub xs Y level', unfolded prev(2)]) (erule cost)
      qed
      have sub: "fst (tval ?tail) = first_restart G.vol ?M ?fuel (concat (map frontier ?cs)) \<and>
          rws_ok (snd (tval ?tail)) \<and> ttime ?tail \<le> 1 + sum_list (map seek_units ?cs)"
        by (rule seek_list_spec[where subtrees="?sub", OF _ w1]) (rule step, assumption+)
      have combine: "z \<le> 1+l \<Longrightarrow> y \<le> h \<Longrightarrow> x \<le> 2*n+6 \<Longrightarrow>
        1+(x+(2+(y+z)))+1 \<le> 2*(2*n+6)+h+l" for z l y h x n :: nat by presburger
      have btime: "ttime ?b \<le> branch_factor * G.vol ?P" by (rule rbranch_volume[OF PV ne v refl w0])
      have on: "fst (tval ?a)" "\<not>snd (tval ?a)" using True by blast+
      show ?thesis unfolding split seek_units_split rseek.simps(2) tick_simps if_P[OF on(1)] if_not_P[OF on(2)] node
          rnode.case frontier.simps
        by (rule conjI[OF conjunct1[OF sub] conjI[OF conjunct1[OF conjunct2[OF sub]]
          combine[OF conjunct2[OF conjunct2[OF sub]] btime time]]])
    qed
  qed
qed

abbreviation "seek_bound depth_bits R \<equiv>
  2 * ((72 * depth_bits + 23) * G.vol R + 6) + branch_factor * (9 * depth_bits * G.vol R)"

theorem rseek_result:
  fixes depth_bits :: nat
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and R: "R \<subseteq> X" and vs: "sorted_wrt (<) vs" "set vs = R" and W: "rws_ok W"
  defines "p \<equiv> rseek (Suc (8 * depth_bits)) (G.vol X) (2^depth_bits) None vs d W"
  shows "fst (tval p) = (case computed_division X depth_bits R of
           Inl (B,s) \<Rightarrow> Some s | Inr fs \<Rightarrow> None)"
    "rws_ok (snd (tval p))"
    "ttime p \<le> seek_bound depth_bits R"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  have sub: "set vs \<subseteq> X" using vs(2) R by simp
  have init: "8^0 * G.vol (set vs) \<le> 7^0 * G.vol X" using G.vol_mono[OF sub X] by simp
  have zero: "8 * depth_bits + 0 = 8 * depth_bits" by simp
  let ?t = "residual_tree X depth_bits R"
  have res: "fst (tval p) = first_restart G.vol (G.vol X) (2^depth_bits) (frontier ?t)"
    and ok: "rws_ok (snd (tval p))" and bill: "ttime p + 1 \<le> seek_units ?t"
    using seek_spec[where i="8*depth_bits" and j=0 and q=None and e=d and depth_bits=depth_bits,
        OF X inv sub vs(1) W zero init]
    by (simp_all add: vs(2) C.divide_residual_def p_def)
  show "fst (tval p) = (case computed_division X depth_bits R of Inl (B,s) \<Rightarrow> Some s | Inr fs \<Rightarrow> None)"
    unfolding res first_restart_def C.residual_result_def
    by (simp add: Let_def split: option.split prod.split)
  show "rws_ok (snd (tval p))" by (rule ok)
  show "ttime p \<le> seek_bound depth_bits R"
    by (rule order_trans[OF _ order_trans[OF bill[unfolded seek_units_def]
        add_mono[OF mult_le_mono2[OF residual_route_units[OF X inv R]]
          residual_branch_units[OF X inv R]]]]) simp
qed

subsection \<open>Word bounds for a complete search\<close>

lemma seek_workspace:
  assumes ok: "rws_ok W" and m: "wmag B (xws W)" and ep: "ep (xws W) \<le> B"
  shows "mag W \<le> B"
proof -
  obtain ua wa pa qa bk ws where eq: "W = (ua,wa,pa,qa,bk,ws)" by (cases W) auto
  have z: "zeroed pa" "zeroed qa" "emptied N bk" using ok by (simp_all add: eq rws_ok_def)
  show ?thesis using wmag_mag[OF m ep]
    by (simp add: eq zeroed_mag[OF z(1)] zeroed_mag[OF z(2)] emptied_mag[OF z(3)])
qed

definition seek_safe where
  "seek_safe B W (p :: seek_result tick) \<longleftrightarrow>
    tmag p \<le> B \<and> mag (tval p) \<le> B \<and> rws_ok (snd (tval p)) \<and>
    wmag B (xws (snd (tval p))) \<and>
    ep (xws (snd (tval p))) \<le> ep (xws W) + ttime p"

lemma seek_list_safe:
  assumes child: "\<And>xs h Y. (xs,h) \<in> set ks \<Longrightarrow> rws_ok Y \<Longrightarrow>
      wmag B (xws Y) \<Longrightarrow> ep (xws Y) + ttime (seek_fn xs h Y) \<le> B \<Longrightarrow> seek_safe B Y (seek_fn xs h Y)"
    and W: "rws_ok W" "wmag B (xws W)" "ep (xws W) + ttime (rseek_list seek_fn ks W) \<le> B"
  shows "seek_safe B W (rseek_list seek_fn ks W)"
  using W child
proof (induction ks arbitrary: W)
  case Nil
  have "ep (xws W) \<le> B" using Nil.prems(3) by arith
  then show ?case using Nil.prems(1,2) seek_workspace[OF Nil.prems(1,2)] by (simp add: seek_safe_def)
next
  case (Cons z zs)
  obtain vs e where z: "z = (vs,e)" by (cases z)
  let ?a = "seek_fn vs e W"
  let ?Y = "snd (tval ?a)"
  let ?b = "rseek_list seek_fn zs ?Y"
  have bud: "ep (xws W) + ttime ?a + ttime ?b + 1 \<le> B"
    using Cons.prems(3) by (simp add: z add.assoc)
  have a: "seek_safe B W ?a"
    by (rule Cons.prems(4)[OF _ Cons.prems(1,2)]) (simp add: z, use bud in arith)
  have b: "seek_safe B ?Y ?b"
    apply (rule Cons.IH)
       using a apply (simp add: seek_safe_def)
      using a apply (simp add: seek_safe_def)
     using a bud apply (simp only: seek_safe_def; arith)
    by (rule Cons.prems(4)) simp_all
  have ep: "ep (xws (snd (tval ?b))) \<le> ep (xws W) + (ttime ?a + (ttime ?b + 1))"
    using a b unfolding seek_safe_def by arith
  have parts: "mag (fst (tval ?a)) \<le> B" "mag (fst (tval ?b)) \<le> B" "mag (snd (tval ?b)) \<le> B"
    using a b unfolding seek_safe_def by (blast intro: mag_fst_le mag_snd_le)+
  show ?case using a b parts ep
    by (cases "fst (tval ?a)"; simp add: seek_safe_def z max.bounded_iff)
qed

theorem rseek_safe:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and C: "bconst B"
    and P: "set vs \<subseteq> X" and vs: "sorted_wrt (<) vs" and q: "mag q \<le> B"
    and W: "rws_ok W" "wmag B (xws W)"
    and bud: "ep (xws W) + ttime (rseek i (G.vol X) (2^depth_bits) q vs e W) \<le> B"
  shows "seek_safe B W (rseek i (G.vol X) (2^depth_bits) q vs e W)"
proof -
  interpret C: residual_division X G.vol depth_bits "min B.lt B.ht" E c
    "directed_balls.compact_at (walk_radius E c X) D" "B.division_children budget_trial"
    by (rule B.band_residual_contract[where btr=budget_trial, OF X inv])
      (meson subset_trans X budget_trial_ok)
  let ?M = "G.vol X" and ?fuel = "(2::nat)^depth_bits"
  have MB: "?M \<le> B" using G.vol_mono[OF X subset_refl] Tm bconst_facts(13)[OF C] by linarith
  show ?thesis using P vs q W bud
  proof (induction i arbitrary: vs q e W)
    case 0
    have ep: "ep (xws W) \<le> B" using 0(6) by arith
    show ?case using 0(4,5) seek_workspace[OF 0(4,5) ep] by (simp add: seek_safe_def)
  next
    case (Suc i)
    let ?a = "rroute mass vs ?M ?fuel d e (seek_flag q)"
    let ?b = "rbranch vs W" and ?P = "set vs"
    note sub = Suc.prems(1) and v = Suc.prems(2) and w0 = Suc.prems(4,5)
    have PV: "?P \<subseteq> V" by (rule subset_trans[OF sub X])
    have init: "ep (xws W) \<le> B" using Suc.prems(6) by arith
    have w: "mag W \<le> B" by (rule seek_workspace[OF w0 init])
    have flag: "mag (seek_flag q) \<le> B" using bconst_facts(14)[OF C] by (cases q) auto
    have dis: "distinct vs" using v by (simp add: strict_sorted_iff)
    have sum: "sum_list (map ((!) mass) vs) \<le> B"
      unfolding sum_list_distinct_conv_sum_set[OF dis]
      using order_trans[OF G.vol_mono[OF sub X] MB] by (simp only: G.vol_def)
    have am: "tmag ?a \<le> B" by (rule rroute_mag[OF sum MB])
    show ?case
    proof (cases "fst (tval ?a) \<and> \<not>snd (tval ?a)")
      case False
      show ?thesis using False Suc.prems(3) flag am w0 w
        by (cases "fst (tval ?a)"; cases "snd (tval ?a)";
          simp add: seek_safe_def max.bounded_iff)
    next
      case True
      have on: "fst (tval ?a)" "\<not>snd (tval ?a)" using True by blast+
      have big: "?M < ?fuel * G.vol ?P"
        using on(1) rroute_value[where M="?M" and depth_bits=depth_bits, OF v refl seek_tag_eq[of e q]] by simp
      obtain ps ks t bi os dw bo where node: "fst (snd (tval ?b)) = RNode ps ks t bi os dw bo"
        by (cases "fst (snd (tval ?b))") auto
      let ?ctr = "fst (tval ?b)" and ?W1 = "snd (snd (tval ?b))"
      let ?call = "rseek i ?M ?fuel ?ctr"
      let ?tail = "rseek_list ?call ks ?W1"
      have bound: "ep (xws W) + (1 + (ttime ?a + (2 + (ttime ?b + ttime ?tail)))) \<le> B"
        using Suc.prems(6) by (simp only: rseek.simps(2) tick_simps if_P[OF on(1)] if_not_P[OF on(2)] node rnode.case)
      have price: "ep (xws W) + ttime ?b \<le> B" using bound by arith
      have bm: "tmag ?b \<le> B" by (rule branch_mag[OF PV v refl w0 C price])
      have cm: "mag ?ctr \<le> B"
        unfolding branch_center[OF PV v refl w0(1)] B.band_center_def
        using region PV bconst_facts(3)[OF C]
        by (cases rule: budget_collect_cases[OF PV]) auto
      note BM = rshape_mag[OF PV v refl w0 C price[unfolded branch_projection]]
      have sort: "nsorted (fst (snd (tval ?b)))" and w1: "rws_ok ?W1"
        unfolding branch_projection by (rule rshape_spec(2,3)[OF PV v refl w0(1)])+
      have w1m: "wmag B (xws ?W1)" and ep: "ep (xws ?W1) \<le> ep (xws W) + ttime ?b"
        unfolding branch_projection by (rule BM(3,4))+
      note kids = branch_children[OF PV v refl w0(1) node]
      have tail: "seek_safe B ?W1 ?tail"
      proof (rule seek_list_safe[OF _ w1 w1m])
        show "ep (xws ?W1) + ttime ?tail \<le> B" using bound ep by arith
      next
        fix xs h Y
        assume hit: "(xs,h) \<in> set ks" and ok: "rws_ok Y" "wmag B (xws Y)"
          "ep (xws Y) + ttime (?call xs h Y) \<le> B"
        have mem: "(set xs,seek_tag ?ctr h) \<in> set (B.division_children budget_trial ?P)"
          unfolding kids[symmetric] set_map by (rule image_eqI[OF _ hit]) simp
        have XS: "set xs \<subseteq> X" by (rule subset_trans[OF C.sub[OF sub big mem] sub])
        have xs: "sorted_wrt (<) xs" using sort hit by (auto simp: node nsorted_def)
        show "seek_safe B Y (?call xs h Y)" by (rule Suc.IH[OF XS xs cm ok])
      qed
      have end_ep: "ep (xws (snd (tval ?tail))) \<le> ep (xws W) + (1 + (ttime ?a + (2 + (ttime ?b + ttime ?tail))))"
        using tail ep unfolding seek_safe_def by arith
      show ?thesis using flag am bm tail end_ep
        by (simp only: rseek.simps(2) tick_simps tmag_simps if_P[OF on(1)] if_not_P[OF on(2)]
             node rnode.case seek_safe_def max.bounded_iff mag_simps; auto)
    qed
  qed
qed

end

ML_val \<open>
  Deep_Audit.check @{context} @{const_name band_ram.rseek};
  if null (Thm_Deps.all_oracles @{thms band_ram.rseek_result band_ram.rseek_safe})
  then () else error "Unexpected oracle in the residual search"
\<close>

end
