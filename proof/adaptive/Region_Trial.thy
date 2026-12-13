section \<open>Signed rows and the potential of a region\<close>
theory Region_Trial
  imports "Mikan_Staged.Staged_Merge" "Mikan_Math.Potential_Model"
begin

type_synonym region_labels = "nat list \<times> int list"
definition valid_region where
  "valid_region E c P vs ys \<longleftrightarrow> distinct vs \<and> set vs=P \<and> length ys=length vs \<and>
    (\<forall>i<length vs. -2*int(length vs)\<le>ys!i \<and> ys!i\<le>0) \<and>
    (\<forall>i<length vs. \<forall>j<length vs. (vs!i,vs!j)\<in>E \<longrightarrow> ys!j\<le>ys!i+c (vs!i) (vs!j))"

locale signed_rows =
  fixes N :: nat and st to eid :: "nat list" and cst :: "int list"
    and E :: "(nat\<times>nat) set" and c :: "nat\<Rightarrow>nat\<Rightarrow>int"
  assumes csr: "length st = Suc N" "sorted st" "st!N=length to" "length eid=length to"
    and heads: "\<And>e. e<length to \<Longrightarrow> to!e<N \<and> eid!e<length cst"
    and edge: "\<And>x e. x<N \<Longrightarrow> e\<in>set(out_edges st x) \<Longrightarrow> (x,to!e)\<in>E \<and> cst!(eid!e)=c x (to!e)"
    and incident: "\<And>x y. (x,y)\<in>E \<Longrightarrow> x<N \<and> (\<exists>e\<in>set(out_edges st x). to!e=y)"
    and lower: "\<And>x y. (x,y)\<in>E \<Longrightarrow> -2\<le>c x y"
begin

definition combine where
  "combine vs ks bound = (if vs=[] then Return [] else
    merge_ctx.merge st to eid cst vs (potential_ops.region vs (replicate N 0))
       (filter (\<lambda>z. fst z\<noteq>[]) ks) bound)"

text \<open>Both merges use the same indexing and validity argument. Their
  covers differ in how they force the final round to leave all labels
  unchanged. Only that step depends on the shape of the cover.\<close>

lemma edge_lower: "\<forall>(u,v)\<in>E. -2 \<le> c u v" using lower by auto

lemma combine_settled:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}"
    and kids: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) As ks"
    and un: "\<Union>(set As) = set vs"
    and settled: "\<And>l f. restricted E c \<Longrightarrow> set vs \<noteq> {} \<Longrightarrow>
      rounds E c (set vs) (nonempty As) (min (Suc b) (card (set vs))) l f \<Longrightarrow>
      (\<forall>v\<in>set vs. l (min (Suc b) (card (set vs))) v = f (min (Suc b) (card (set vs)) - 1) v)"
  shows "(\<forall>ys. combine vs ks b=Return ys \<longrightarrow> valid_region E c (set vs) vs ys) \<and>
    (restricted E c \<longrightarrow> (\<exists>ys. combine vs ks b=Return ys))"
proof (cases "vs=[]")
  case True then show ?thesis by (simp add: combine_def valid_region_def)
next
  case ne: False
  let ?ks="filter (\<lambda>z. fst z\<noteq>[]) ks"
  let ?ix="potential_ops.region vs (replicate N 0)"
  have ix: "length ?ix=N" "\<And>i. i<length vs \<Longrightarrow> ?ix!(vs!i)=i"
    by (rule potential_ops.region_props[OF vs]; simp)+
  have labels: "\<forall>(us,ys)\<in>set ks. valid_region E c (set us) us ys" using kids
    by (induction rule: list_all2_induct) (auto simp: valid_region_def split: prod.splits)
  have sets: "map (set o fst) ks=As" using kids
    by (induction rule: list_all2_induct) (auto simp: valid_region_def split: prod.splits)
  have sub: "set us\<subseteq>set vs" if "(us,ys)\<in>set ks" for us ys
  proof -
    have "set us\<in>set As" using imageI[OF that, of "set o fst"] by (simp only: sets[symmetric] set_map comp_apply fst_conv)
    then show ?thesis using un by blast
  qed
  have inside: "fst (?ks!j)\<noteq>[] \<and> set(fst(?ks!j))\<subseteq>set vs \<and>
      valid_region E c (set(fst(?ks!j))) (fst(?ks!j)) (snd(?ks!j))" if j: "j<length ?ks" for j
  proof -
    have mem: "?ks!j\<in>set ?ks" by (rule nth_mem[OF j])
    obtain us ys where pair: "?ks!j=(us,ys)" by (cases "?ks!j")
    from mem have k: "us\<noteq>[]" "(us,ys)\<in>set ks" by (simp_all add: pair)
    show ?thesis using k(1) bspec[OF labels k(2)] sub[OF k(2)] by (simp add: pair)
  qed
  interpret M: merge_graph N st to eid cst vs ?ix ?ks b E c
    apply unfold_locales
    apply (rule csr | rule heads | rule edge | rule incident | rule lower | rule vs | rule ix | assumption)+
    by (use inside in \<open>auto simp: merge_ctx.n_def merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def valid_region_def\<close>)
  have run: "combine vs ks b=M.merge" by (simp add: combine_def ne)
  have n: "1\<le>M.n" unfolding M.n_def using ne by (cases vs) auto
  have valid: "valid_region E c (set vs) vs ys" if "M.merge=Return ys" for ys
  proof -
    note labels=M.merge_valid(1)[OF n that]
    have feas: "ys!j\<le>ys!i+c (vs!i) (vs!j)" if ij: "i<length vs" "j<length vs" and arc: "(vs!i,vs!j)\<in>E" for i j
    proof -
      have "M.lf ys (vs!j)\<le>M.lf ys (vs!i)+c (vs!i) (vs!j)"
        using labels nth_mem[OF ij(1)] nth_mem[OF ij(2)] arc unfolding feasible_def M.P_def by blast
      then show ?thesis by (simp only: M.lf_def ix(2)[OF ij(1)] ix(2)[OF ij(2)])
    qed
    show ?thesis using labels vs(1) feas by (auto simp: valid_region_def M.n_def)
  qed
  have prune: "map (set o fst) ?ks = nonempty As" unfolding sets[symmetric] nonempty_def
    by (induction ks) auto
  have cs: "M.cs'=nonempty As" unfolding prune[symmetric] M.cs'_def M.cvs_def M.m_def
    by (rule nth_equalityI) simp_all
  have solved: "\<exists>ys. M.merge=Return ys" if R: "restricted E c"
  proof (cases M.merge)
    case (Return lab) then show ?thesis by blast
  next
    case NegCycle
    have fin: "finite M.P" and nonempty: "M.P \<noteq> {}" using ne by (simp_all add: M.P_def)
    have nf: "\<not> M.below_floor"
      using walk_floor[OF R edge_lower fin] unfolding M.below_floor_iff by fastforce
    let ?k = "min (Suc b) M.n"
    obtain l f where rounds: "rounds E c M.P M.cs' ?k l f"
      and changing: "\<forall>r<?k. \<exists>v\<in>M.P. l (Suc r) v \<noteq> f r v"
      using M.merge_valid(2)[OF n NegCycle] nf by blast
    have stable: "\<forall>v\<in>M.P. l ?k v = f (?k-1) v"
      by (rule settled[folded M.P_def, unfolded M.card_P, OF R nonempty rounds[unfolded cs]])
    have k: "Suc (?k-1) = ?k" using n by simp
    have "?k-1 < ?k" using k by (metis lessI)
    with changing stable k show ?thesis by metis
  qed
  show ?thesis unfolding run using valid solved by blast
qed

theorem combine_labels:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}"
    and kids: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) As ks"
    and ref: "padded_refinement E c t (set vs) As"
    and parent: "set vs\<subseteq>X" "finite X" "call_inv E c X d"
    and cap: "1\<le>d" "1\<le>t" "2*d\<le>Suc b*t"
  shows "(\<forall>ys. combine vs ks b=Return ys \<longrightarrow> valid_region E c (set vs) vs ys) \<and>
    (restricted E c \<longrightarrow> (\<exists>ys. combine vs ks b=Return ys))"
proof -
  have un: "\<Union>(set As)=set vs" using ref by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
  have padded: "segment (nonempty As) Q" if "Correctness.walk E Q" "set Q \<subseteq> set vs" "posc c Q < t" for Q
    unfolding segment_nonempty by (rule padded_refinement_segment[OF ref that])
  have cov: "covers (set vs) (nonempty As)"
  proof (unfold covers_def, intro ballI)
    fix x assume "x \<in> set vs"
    then have "segment (nonempty As) [x]" using padded[of "[x]"] cap(2) by simp
    then show "\<exists>j<length (nonempty As). x \<in> (nonempty As) ! j" by (auto simp: segment_def)
  qed
  show ?thesis
    by (rule combine_settled[OF vs kids un],
        rule stage_merge_returns[OF _ edge_lower parent(2,3,1) _ cap(1,2) cov padded cap(3)]) assumption+
qed
end

fun done_labels where "done_labels (Return ys)=Some ys" | "done_labels NegCycle=None"

definition region_answer where
  "region_answer E c A vs r=(case r of NegCycle \<Rightarrow> \<not>restricted E c
    | Return ys \<Rightarrow> valid_region E c A vs ys)"

subsection \<open>Trying a bounded number of relaxation passes\<close>

definition trial_region where
  "trial_region N st to eid cst vs=potential_ops.gs_loop st to eid cst vs
    (potential_ops.region vs (replicate N 0)) (if length vs\<le>16 then length vs else 2)
      (replicate (length vs) 0)"

context pot_ctx
begin

theorem trial_region_correct:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}" "vs\<noteq>[]"
    and bound: "1\<le>d" "call_inv E cw (set vs) d"
  defines "r\<equiv>trial_region N st0 to0 eid0 cst vs"
  shows "(case r of GDone ys \<Rightarrow> valid_region E cw (set vs) vs ys
    | GNeg \<Rightarrow> \<not>restricted E cw
    | GMore \<Rightarrow> restricted E cw \<longrightarrow> 16<length vs \<and> 2\<le>min d (4*length vs))"
proof -
  let ?n="length vs"
  let ?k="if ?n\<le>16 then ?n else 2"
  let ?ix="region vs (replicate N 0)"
  have idx: "\<And>i. i<?n \<Longrightarrow> ?ix!(vs!i)=i" by (rule region_props[OF vs(1,2)]) simp_all
  interpret P: pot_piece N st0 to0 eid0 st1 to1 eid1 cst mass L S E cw vs ?ix
    by unfold_locales (use vs idx in auto)
  interpret C: calls E cw 1 by unfold_locales simp
  have card: "card(set vs)=?n" using vs(1) by (simp add: distinct_card)
  have defs: "P.P=set vs" "P.n=?n" by (simp_all add: P.P_def P.n_def)
  have init: "passes E cw (set vs) 0 (\<lambda>_. P.lf (replicate ?n 0)) (\<lambda>_. False)"
    unfolding passes_def using P.ixP by (simp add: P.lf_def P.P_def P.n_def)
  note run=P.gs_loop_cases[of 0 "\<lambda>_. P.lf (replicate ?n 0)" "\<lambda>_. False" "replicate ?n 0" ?k]
  have result: "(r=GNeg \<longrightarrow> (\<exists>r'<C.np(set vs). \<exists>Ls ch. passes E cw (set vs) r' Ls ch \<and> C.floor_hit (set vs))) \<and>
    (r=GMore \<longrightarrow> (\<exists>Ls ch. passes E cw (set vs) (C.np(set vs)) Ls ch \<and> (\<forall>i<C.np(set vs). ch i))) \<and>
    (\<forall>ys. r=GDone ys \<longrightarrow> length ys=?n \<and> (\<forall>i<?n. -2*int ?n\<le>ys!i \<and> ys!i\<le>0) \<and> feasible E cw (set vs) (P.lf ys))"
    using run init by (cases "length vs\<le>16"; simp_all add: r_def trial_region_def defs C.np_def card P.floor_hit_def C.floor_hit_def P.P_def; simp only: numeral_2_eq_2; blast)
  have impossible: "\<not>restricted E cw" if "C.throws (set vs) d"
  proof
    assume R: "restricted E cw"
    have low: "\<forall>(u,v)\<in>E. -2\<le>cw u v" using lowc by auto
    show False by (rule C.never_throws[OF that R low _ _ bound(1)])
        (use vs(3) C.call_inv_min[OF bound(2)] in \<open>simp_all add: C.dP_def\<close>)
  qed
  show ?thesis
  proof (cases r)
    case GNeg
    then obtain k ls changed where "passes E cw (set vs) k ls changed" "k<C.np(set vs)" "C.floor_hit(set vs)"
      using result by blast
    from C.in_pass[OF this] impossible GNeg show ?thesis by simp
  next
    case GMore
    have neg: "\<not>restricted E cw" if "length vs\<le>16 \<or> min d (4*length vs)<2"
    proof -
      obtain ls ch where pass: "passes E cw (set vs) (C.np(set vs)) ls ch" "\<forall>i<C.np(set vs). ch i" using result GMore by blast
      have guard: "card(set vs)\<le>16 \<or> C.dP (set vs) d<2" using that by (simp add: card C.dP_def)
      show ?thesis by (rule impossible[OF C.exit[OF pass guard]])
    qed
    have ok: "restricted E cw \<longrightarrow> 16<length vs \<and> 2\<le>min d (4*length vs)"
      using neg by (cases "length vs\<le>16"; cases "min d (4*length vs)<2"; auto)
    show ?thesis using ok by (simp only: GMore gres.case)
  next
    case (GDone ys)
    have ok: "feasible E cw (set vs) (P.lf ys)" using result GDone by blast
    have edges: "ys!j\<le>ys!i+cw (vs!i) (vs!j)" if i: "i<?n" and j: "j<?n" and a: "(vs!i,vs!j)\<in>E" for i j
    proof -
      have "P.lf ys (vs!j)\<le>P.lf ys (vs!i)+cw (vs!i) (vs!j)"
        using ok nth_mem[OF i] nth_mem[OF j] a unfolding feasible_def by blast
      then show ?thesis by (simp only: P.lf_def idx[OF i] idx[OF j])
    qed
    show ?thesis using result GDone vs edges by (auto simp: valid_region_def)
  qed
qed
end

end
