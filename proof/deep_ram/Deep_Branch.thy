section \<open>Retaining the center of a local division\<close>
theory Deep_Branch
  imports Deep_Audit "Mikan_Deep.Deep_Assembly" "Mikan_RAM.Shape_Mag"
begin

text \<open>The ordinary band solver needs only the node. During residual
  division the child of smaller diameter must also retain the index of
  the center. Obtain this index from the same collection of cuts.\<close>

fun branch_tag :: "rcover option \<Rightarrow> nat option" where
  "branch_tag (Some (RCenter s)) = Some s"
| "branch_tag _ = None"

context band_ram
begin

definition rbranch :: "nat list \<Rightarrow> rws \<Rightarrow> (nat option \<times> rnode \<times> rws) tick" where
  rbranch_flat: "rbranch Ps xw = (case xw of (ua,wa,pa,qa,bk,ws) \<Rightarrow> do {
     T \<leftarrow> Tick.tsum 2 ((!) mass) Ps 0;
     ua1 \<leftarrow> tfoldl 3 (\<lambda>v a. a[v := True]) Ps ua;
     wa1 \<leftarrow> tfoldl 3 (\<lambda>v a. a[v := True]) Ps wa;
     y \<leftarrow> rcollect T Ps ua1 wa1 T T ws;
     R \<leftarrow> (case fst y of Some (RSide sd zs) \<Rightarrow> tfilter 2 (\<lambda>v. (if sd then fst (snd y) else fst (snd (snd y))) ! v) Ps
          | _ \<Rightarrow> do { _ \<leftarrow> step (3 * length Ps) (); step 1 [] });
     ua3 \<leftarrow> tfoldl 3 (\<lambda>v a. a[v := False]) Ps (fst (snd y));
     wa3 \<leftarrow> tfoldl 3 (\<lambda>v a. a[v := False]) Ps (fst (snd (snd y)));
     (case fst y of
        Some (RCenter s) \<Rightarrow> do {
          h \<leftarrow> rheavy Ps s ua3 pa qa (snd (snd (snd y)));
          tret (Some s, fst h, (fst (snd h), wa3, fst (snd (snd h)), fst (snd (snd (snd h))), bk, snd (snd (snd (snd h))))) }
      | Some (RSide sd zs) \<Rightarrow> do {
          z \<leftarrow> rside Ps sd zs R (ua3,wa3,pa,qa,bk,snd (snd (snd y)));
          tret (None,z) }
      | None \<Rightarrow> tret (None, RNode Ps [] 1 0 [] 0 0, (ua3,wa3,pa,qa,bk,snd (snd (snd y))))) })"

lemmas rbranch_def = rbranch_flat[unfolded tsum0_eq tmark_eq rrest_eq]

abbreviation branch_collection where
  "branch_collection Ps ua wa ws \<equiv>
    let T = sum_list (map ((!) mass) Ps)
    in rcollect T Ps (fold (\<lambda>v a. a[v := True]) Ps ua)
       (fold (\<lambda>v a. a[v := True]) Ps wa) T T ws"

lemma branch_parts:
  "tval (rbranch Ps (ua,wa,pa,qa,bk,ws)) =
    (branch_tag (fst (tval (branch_collection Ps ua wa ws))),tval (rshape Ps (ua,wa,pa,qa,bk,ws)))"
  "ttime (rbranch Ps (ua,wa,pa,qa,bk,ws)) = ttime (rshape Ps (ua,wa,pa,qa,bk,ws))"
  unfolding rbranch_def rshape_def prod.case tick_simps Let_def
  by (simp_all split: option.split rcover.split)

lemma branch_projection:
  "snd (tval (rbranch Ps xw)) = tval (rshape Ps xw)"
  "ttime (rbranch Ps xw) = ttime (rshape Ps xw)"
  by (cases xw; simp add: branch_parts)+

lemma branch_center:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and xw: "rws_ok xw"
  shows "fst (tval (rbranch Ps xw)) = B.band_center budget_trial P"
proof -
  obtain ua wa pa qa bk ws where e: "xw = (ua,wa,pa,qa,bk,ws)" by (cases xw) auto
  have w0: "cleared ua" "cleared wa" "ws_ok ws" using xw e by (simp_all add: rws_ok_def)
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = G.vol P"
    using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  have order: "sorted_list_of_set P = Ps" using Ps sorted_set_list by blast
  let ?u = "fold (\<lambda>v a. a[v := True]) Ps ua" and ?w = "fold (\<lambda>v a. a[v := True]) Ps wa"
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" "length wa = N" "\<forall>v<N. \<not> wa ! v"
    using w0(1,2) by (simp_all add: cleared_def)
  note MU = fold_mark[OF u0(1) PsN, of True] and MW = fold_mark[OF u0(3) PsN, of True]
  have mu: "marked ?u = P" "marked ?w = P" using MU MW u0 PN Ps(2) by (auto simp: marked_def)
  note C = rcollect_spec[OF P TT subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu TT TT w0(3), of Ps,
      unfolded collect_ok_def, THEN conjunct1]
  have tag: "branch_tag cv = (case map_option (rcabs a b) cv of Some (Band_Center s) \<Rightarrow> Some s | _ \<Rightarrow> None)"
    for cv a b by (cases cv rule: branch_tag.cases) (simp_all add: rcabs_def)
  show ?thesis unfolding e branch_parts(1) fst_conv B.band_center_def order Let_def
    unfolding C[symmetric] by (rule tag)
qed

lemma branch_children:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and xw: "rws_ok xw"
    and node: "fst (snd (tval (rbranch Ps xw))) = RNode vs ks t bi os grid_width bo"
  shows "map (\<lambda>(xs,e). (set xs,if e<d then fst (tval (rbranch Ps xw)) else None)) ks
       = B.division_children budget_trial P"
proof -
  have n: "nabs (RNode vs ks t bi os grid_width bo) = B.band_shape budget_trial P"
    using node rshape_spec(1)[OF P Ps xw] by (simp only: branch_projection)
  show ?thesis unfolding B.division_children_def n[symmetric] branch_center[OF P Ps xw]
    by (simp add: nabs_def comp_def case_prod_unfold)
qed

lemma branch_mag:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and xw: "rws_ok xw"
    and M: "wmag B (xws xw)" and C: "bconst B" and tB: "ep (xws xw) + ttime (rbranch Ps xw) \<le> B"
  shows "tmag (rbranch Ps xw) \<le> B"
proof -
  have center: "mag (fst (tval (rbranch Ps xw))) \<le> B"
    unfolding branch_center[OF P Ps xw] B.band_center_def
    using region P bconst_facts(3)[OF C]
    by (cases rule: budget_collect_cases[OF P]) auto
  have right: "i \<le> j \<Longrightarrow> i \<le> max k j" for i j k :: nat by (simp add: le_max_iff_disj)
  have side: "mag (tval (rside Ps sd zs R u)) \<le> tmag (rside Ps sd zs R u)" for sd zs R u
    by (cases u) (simp only: rside_def prod.case tick_simps tmag_simps; intro right order_refl)
  have shape: "tmag (rshape Ps xw) \<le> B"
    by (rule rshape_mag(1)[OF P Ps xw M C tB[unfolded branch_projection]])
  obtain ua wa pa qa bk ws where e: "xw = (ua,wa,pa,qa,bk,ws)" by (cases xw) auto
  have sideB: "tmag (rside Ps sd zs R u) \<le> B \<Longrightarrow> mag (tval (rside Ps sd zs R u)) \<le> B"
    for sd zs R u by (rule order_trans[OF side])
  show ?thesis
    using center shape
    unfolding e rbranch_def rshape_def prod.case tick_simps tmag_simps
    apply (cases "fst (tval (rcollect (sum_list (map ((!) mass) Ps)) Ps
          (fold (\<lambda>v a. a[v := True]) Ps ua) (fold (\<lambda>v a. a[v := True]) Ps wa)
          (sum_list (map ((!) mass) Ps)) (sum_list (map ((!) mass) Ps)) ws))" rule: branch_tag.cases)
    apply (simp_all only: option.case rcover.case tmag_simps tick_simps fst_conv mag_simps(5)
          max.bounded_iff)
    by (fast intro: sideB)+
qed

end

ML_val \<open>Deep_Audit.check @{context} @{const_name band_ram.rbranch}\<close>

end
