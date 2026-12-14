section \<open>Sorted tables for the leaves and numbered pieces of a cut tree\<close>
theory Local_Tags
  imports Chain_Arrange_W
begin

definition flat_outer where
  "flat_outer = (\<lambda>v. (tagab (fst (the v)),set (snd (the v))))"

lemma flat_outer_exact:
  fixes os :: "nat set list"
  assumes size: "length os = 2*z+1" and fin: "\<forall>A\<in>set os. finite A"
  shows "map flat_outer (map Some (core_table z os)) = number_cores 0 os"
proof -
  have len: "length (map sorted_list_of_set os) \<le> 2*Suc z" by (simp add: size)
  have eq: "map (map_prod id set) (number_cores j ys) = number_cores j (map set ys)"
    for j and ys :: "nat list list" by (induction j ys rule: number_cores.induct) simp_all
  have out: "flat_outer \<circ> Some = (map_prod id set \<circ> decode_core :: nat \<times> nat list \<Rightarrow> _)"
    by (auto simp: fun_eq_iff flat_outer_def decode_core_def tagab_def)
  have restore_sets: "map set (map sorted_list_of_set os) = os" using fin by (simp add: map_map comp_def map_idI)
  show ?thesis by (simp only: map_map out, simp only: map_map[symmetric] core_decode[OF len] eq restore_sets)
qed

definition flat_child where "flat_child = (\<lambda>v. (set (fst (the v)),snd (the v)))"

lemma flat_children_exact:
  assumes "\<forall>k\<in>set ks. finite (fst k)"
  shows "map flat_child (map Some (child_table ks)) = ks"
  using assms by (induction ks) (auto simp: flat_child_def map_prod_def)

lemma sorted_core_table:
  "\<forall>v\<in>set (core_table z os). sorted_wrt (<) (snd v)"
proof -
  have "\<forall>v\<in>set (map snd (core_table z os)). sorted_wrt (<) v"
    by (simp add: core_values strict_sorted_iff)
  then show ?thesis by simp
qed

lemma sizes_from_node:
  assumes full: "wnode_full (ka,t,ni,oa,w,no)"
    and sorted: "nsorted (wnab Ps (ka,t,ni,oa,w,no))"
    and data: "nabs (wnab Ps (ka,t,ni,oa,w,no)) = Band_Node P ks u a (number_cores 0 os) v b"
    and size: "length os = 2*z+1" and fin: "\<forall>A\<in>set os. finite A"
  shows "ka = map Some (child_table ks)" "oa = map Some (core_table z os)"
proof -
  have read: "map flat_child ka = ks" "map flat_outer oa = number_cores 0 os"
    using data by (simp_all add: nabs_def wnab_def map_map comp_def case_prod_unfold flat_child_def flat_outer_def)
  have ok: "None \<notin> set ka" "None \<notin> set oa" using full by (simp_all add: wnode_full_def)
  have ord: "\<forall>v\<in>set ka. sorted_wrt (<) (fst (the v))" "\<forall>v\<in>set oa. sorted_wrt (<) (snd (the v))"
    using sorted by (simp_all add: nsorted_def wnab_def)
  show "ka = map Some (child_table ks)" unfolding read(1)[symmetric] map_map comp_def
  proof (rule sym, rule map_idI)
    fix v assume mem: "v \<in> set ka"
    obtain xs d where h: "v=Some (xs,d)" using mem ok(1) by (cases v rule: option.exhaust) auto
    have "sorted_wrt (<) xs" using mem ord(1) h by auto
    then show "Some (map_prod sorted_list_of_set id (flat_child v)) = v"
      by (simp add: flat_child_def h sorted_set_list)
  qed
  let ?enc = "\<lambda>(t,S). Some (case t of None \<Rightarrow> 0 | Some i \<Rightarrow> Suc i, sorted_list_of_set S)"
  have restore: "map ?enc (map flat_outer zs) = zs"
    if "None \<notin> set zs" "\<forall>v\<in>set zs. sorted_wrt (<) (snd (the v))" for zs :: "wouter_array"
  proof (unfold map_map, rule map_idI)
    fix v assume mem: "v \<in> set zs"
    note clean = that(1)
    obtain t xs where h: "v=Some (t,xs)" using mem clean by (cases v rule: option.exhaust) auto
    have "sorted_wrt (<) xs" using mem that(2) h by auto
    then show "(?enc \<circ> flat_outer) v = v" by (cases t) (simp_all add: h flat_outer_def tagab_def sorted_set_list)
  qed
  have src: "None \<notin> set (map Some (core_table z os))"
      "\<forall>v\<in>set (map Some (core_table z os)). sorted_wrt (<) (snd (the v))"
    by (simp_all add: sorted_core_table)
  show "oa = map Some (core_table z os)"
    by (metis restore[OF ok(2) ord(2)] restore[OF src] read(2) flat_outer_exact[OF size fin])
qed

lemma child_finite:
  assumes "finite P"
  shows "\<forall>k\<in>set (deep_children P plan). finite (fst k)"
  using assms
proof (induction plan arbitrary: P)
  case (Deep_Leaf d) then show ?case by simp
next
  case (Deep_Cut h r out p a b)
  have l: "finite (low_pad P h r out p)" and u: "finite (high_pad P h r out p)"
    using Deep_Cut.prems by (simp_all add: low_pad_def high_pad_def)
  show ?case using Deep_Cut.IH(1)[OF l] Deep_Cut.IH(2)[OF u] by (simp; blast)
qed

lemma pieces_finite:
  assumes "finite P"
  shows "\<forall>A\<in>set (pieces w (deep_exact P plan)). finite A"
  using pieces_union[of w "deep_exact P plan"] assms deep_exact_verts[of P plan]
  by (auto intro!: finite_subset[OF _ assms] simp: subset_iff; blast)

lemma item_fields:
  assumes "chain_item (cutab u) = (out,A,B,Z)"
  shows "fst u = out" "rcut (cutab u) = (A,B,Z)"
  using assms by (cases u; simp add: chain_item_def cutab_def rtabs_def)+

context band_csr
begin

definition single_node where
  "single_node P = deep_band_node P (cap_plan P) cap_skin cap_peel (128*cap_shells) (512*Gr.N0)"

abbreviation "mid_plan X q \<equiv> (case q of None \<Rightarrow> Deep_Leaf d | Some s \<Rightarrow> Inner.thin_plan X {s})"
abbreviation "mid_k X q \<equiv> deep_children X (mid_plan X q)"
abbreviation "mid_o X q \<equiv> pieces cap_peel (deep_exact X (mid_plan X q))"
abbreviation "mid_z q \<equiv> (if q=None then 0 else (2::nat))"

lemma middle_counts:
  "length (mid_k X q) = mid_z q + 1"
  "length (mid_o X q) = 2 * mid_z q + 1" "mid_z q \<le> 2"
  by (cases q; simp add: Inner.thin_plan_def)+

lemma chain_stop:
  assumes P: "P\<subseteq>V" and R: "R\<subseteq>P" and ok: "valid_chain P R tr" and tag: "chain_tag tr = Some s"
  shows "s \<in> chain_tail tr \<and> divider.large_balls (chain_tail tr) s"
  using R ok tag
proof (induction tr arbitrary: R)
  case (Local_Stop X q)
  have q: "q=Some s" using Local_Stop.prems(3) by simp
  have h: "X=R" "s\<in>R" "cap_budget_trial P R R s = Band_Heavy" using Local_Stop.prems(2) q by simp_all
  show ?case using common_heavy[OF P Local_Stop.prems(1) h(2,3)] h by simp
next
  case (Local_Cut v b A B Z tr)
  have sub: "R-A\<subseteq>P" using Local_Cut.prems(1) by blast
  show ?case using Local_Cut.IH[OF sub] Local_Cut.prems by simp
qed

lemma chain_tables:
  assumes P: "P\<subseteq>V" and R: "R\<subseteq>P" and ok: "valid_chain P R tr"
    and rows: "map chain_item (map cutab us) = chain_rows tr"
  shows "chain_kids P R tr =
           chain_children d (side_rows True us) (mid_k (chain_tail tr) (chain_tag tr)) (side_rows False us) \<and>
     pieces cap_peel (deep_exact R (chain_plan P R tr)) =
           chain_pieces (side_rows True us) (mid_o (chain_tail tr) (chain_tag tr)) (side_rows False us)"
  using R ok rows
proof (induction tr arbitrary: R us)
  case (Local_Stop X q)
  have e: "us=[]" using Local_Stop.prems(3) by simp
  show ?case using Local_Stop.prems(2) e by (cases q) auto
next
  case (Local_Cut s out A B Z tr)
  have sub: "R-A\<subseteq>P" using Local_Cut.prems(1) by blast
  have data: "s\<in>R" "cap_budget_trial P R R s = Band_Cut out A B Z" "valid_chain P (R-A) tr"
    using Local_Cut.prems(2) by simp_all
  obtain u vs where us: "us=u#vs" using Local_Cut.prems(3) by (cases us) auto
  have rows: "chain_item (cutab u) = (out,A,B,Z)" "map chain_item (map cutab vs) = chain_rows tr"
    using Local_Cut.prems(3) by (simp_all add: us del: map_map)
  note rec = Local_Cut.IH[OF sub data(3) rows(2)]
  note plan = chain_cut(2,3)[OF P Local_Cut.prems(1) data(1,2), where tr=tr]
  show ?case unfolding plan conjunct1[OF rec] conjunct2[OF rec] us
    by (cases out; cases "chain_tag tr") (simp_all add: item_fields[OF rows(1)] del: map_map)
qed

end

end
