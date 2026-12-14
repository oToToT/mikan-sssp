section \<open>Producing sorted lists for the wide cuts\<close>
theory Deep_Wide_Lists_W
  imports Wide_Order
begin

text \<open>Use the band solver's distribution routines once per direction.
  Each occupied slot produces three arrays in order: the removed core,
  the padded child and the peel. One scan of the sorted parent puts
  all three kinds of lists in vertex order.\<close>

type_synonym wone_buffer = "nat \<times> wcut option list"
abbreviation "wone_buffer_assn TY \<equiv> wbcw TY \<times>\<^sub>a eoarray_assn (wcut_assn TY)"

definition wwide_lists :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wone_buffer \<Rightarrow>
    nat list option list \<Rightarrow> (nat list option list \<times> nat list option list,ecost) nrest" where
  "wwide_lists TY Ps np buf bk = (case buf of (n,cs) \<Rightarrow> doN {
     bk \<leftarrow> wdmk TY n cs bk;
     ASSERT (3*n < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     m \<leftarrow> SPECc2 ''mul'' (*) 3 n;
     wdist TY Ps np m bk })"

sepref_register "wwide_lists TYPE('l::len2)"

sepref_def wwide_lists_impl is "uncurry3 (PR_CONST (wwide_lists TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wone_buffer_assn TYPE('l))\<^sup>d
      *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wwide_lists_def wdmk_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition sorted_cut where
  "sorted_cut z = [sorted_list_of_set (fst (rcut z)),
     sorted_list_of_set (fst (snd (rcut z))),sorted_list_of_set (snd (snd (rcut z)))]"

abbreviation "cut_lists zs \<equiv> concat (map sorted_cut zs)"
abbreviation "cut_entries zs \<equiv> sum_list (map length (concat (map cut3 zs)))"
abbreviation "cut_allowance np zs \<equiv> 2*cut_entries zs + 18*length zs + 10*np + 6"

lemma sorted_cut_sets:
  assumes good: "rgood P z"
  shows "sorted_cut z = map (\<lambda>vs. sorted_list_of_set (set vs)) (cut3 z)"
  by (simp only: sorted_cut_def cut3_good(2)[OF good] fst_conv snd_conv cut3_def list.map)

lemma sorted_cut_lists:
  assumes order: "sorted_wrt (<) Ps" and good: "\<forall>z\<in>set zs. rgood (set Ps) z"
  shows "map (\<lambda>vs. filter (\<lambda>v. v \<in> set vs) Ps) (concat (map cut3 zs)) = cut_lists zs"
proof -
  have eq: "filter (\<lambda>v. v \<in> set vs) Ps = sorted_list_of_set (set vs)"
    if "vs \<in> set (cut3 z)" "z \<in> set zs" for vs z
    by (rule sorted_filter_set[OF order, symmetric]) (use cut3_good(1)[OF bspec[OF good that(2)]] that(1) in blast)
  show ?thesis unfolding map_concat map_map
    apply (rule arg_cong[where f=concat], rule map_cong[OF refl])
    subgoal premises z for x
      unfolding comp_def sorted_cut_sets[OF bspec[OF good z]]
      by (rule map_cong[OF refl], rule eq[OF _ z], assumption)
    done
qed

lemma buffer_fields:
  fixes zs :: "wcut list"
  assumes size: "length zs \<le> n" and good: "\<forall>z\<in>set (map cutab zs). rgood P z"
    and fin: "finite P" and fit: "card P < M"
  defines "cs \<equiv> snd (cut_buffer n zs)"
  shows "length zs \<le> length cs" "\<forall>q<length zs. cs!q \<noteq> None"
    "\<forall>q. length zs \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs!q = None"
    "czs (length zs) cs = map cutab zs" "\<forall>q<length zs. length (fst (snd (the (cs!q)))) < M"
proof -
  have nth: "cs!q = Some (zs!q)" if "q < length zs" for q
    using that by (simp add: cs_def nth_append)
  show "length zs \<le> length cs" "\<forall>q<length zs. cs!q \<noteq> None"
    "\<forall>q. length zs \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs!q = None"
    "czs (length zs) cs = map cutab zs"
    using size by (auto simp: cs_def nth_append comp_def)
  show "\<forall>q<length zs. length (fst (snd (the (cs!q)))) < M"
  proof (intro allI impI)
    fix q assume q: "q < length zs"
    have ok: "rgood P (cutab (zs!q))" by (rule bspec[OF good]) (use nth_mem[OF q] in simp)
    have sz: "rsize (cutab (zs!q)) \<le> card P"
      by (rule wide_group_size[OF fin ok])
    show "length (fst (snd (the (cs!q)))) < M"
      using le_less_trans[OF sz fit] by (simp add: nth[OF q] cutab_def split_beta)
  qed
qed

theorem wwide_lists_bound:
  assumes ps: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}" and init: "emptied N bk"
    and size: "length us \<le> n" and good: "\<forall>z\<in>set (map cutab us). rgood (set Ps) z"
    and fit: "6*length us + 5 < max_snat LENGTH('l::len2)"
      "length Ps + length Ps + 1 < max_snat LENGTH('l)"
  shows "wwide_lists TYPE('l) Ps (length Ps) (cut_buffer n us) (map Some bk) \<le>
    SPECT (emb (\<lambda>y. y = (map Some (cut_lists (map cutab us)), map Some bk))
       (lift_acost (cut_allowance (length Ps) (map cutab us) *m Kshape0)))"
proof -
  let ?k = "length us" and ?cs = "snd (cut_buffer n us)"
  let ?zs = "map cutab us" and ?m = "3*length us"
  let ?Ls = "concat (map cut3 ?zs)"
  let ?b = "dist_mk 0 ?Ls bk"
  let ?out = "dout_fw Ps ?b (replicate ?m [])"
  let ?bs = "fold (\<lambda>v a. a[v := []]) Ps ?b"
  note K = Kshape0_parts
  have dis: "distinct Ps" using ps(1) by (simp add: strict_sorted_iff)
  have cf: "card (set Ps) < max_snat LENGTH('l)" using fit(2) unfolding distinct_card[OF dis] by arith
  note F = buffer_fields[OF size good finite_set cf, unfolded snd_conv]
  have len: "length ?Ls = ?m" by (simp only: len_cut3 length_map)
  have b0: "length bk = N" "\<forall>v<length bk. bk ! v = []" using init by (simp_all add: emptied_def)
  have pn: "set Ps \<subseteq> {..<length bk}" using ps(2) b0(1) by simp
  have sub: "\<forall>l\<in>set ?Ls. distinct l \<and> set l \<subseteq> set Ps" using good cut3_good(1) by fastforce
  have vl: "\<forall>l\<in>set ?Ls. distinct l \<and> set l \<subseteq> {..<length bk}" using sub pn by blast
  have vb: "?b ! v = filter (\<lambda>i. v \<in> set (?Ls ! i)) [0..<?m]" if "v < length bk" for v
    using dist_mk_spec[OF vl that, of 0] b0(2) that len by simp
  have wm: "\<forall>v\<in>set Ps. v < length ?b \<and> distinct (?b ! v) \<and> set (?b ! v) \<subseteq> {..<?m}
      \<and> length (?b ! v) < max_snat LENGTH('l)"
  proof (intro ballI)
    fix v assume "v \<in> set Ps"
    then have v: "v < length bk" using pn by auto
    have "length (filter (\<lambda>i. v \<in> set (?Ls ! i)) [0..<?m]) \<le> ?m" by (rule order_trans[OF length_filter_le]) simp
    then show "v < length ?b \<and> distinct (?b ! v) \<and> set (?b ! v) \<subseteq> {..<?m}
      \<and> length (?b ! v) < max_snat LENGTH('l)"
      using v fit(1) unfolding vb[OF v] by (auto simp: dist_mk_length; linarith)
  qed
  have out: "?out = dist_out ?b Ps (replicate ?m [])" by (rule dout_fw_out) (use wm in blast)
  have val: "tval (distribute Ps ?Ls bk) = (?out,?bs)" by (simp only: distribute_def tick_simps len out)
  note ds = distribute_spec[OF init dis ps(2) sub, unfolded val fst_conv snd_conv]
  have sorted: "?out = cut_lists ?zs" by (rule trans[OF ds(1) sorted_cut_lists[OF ps(1) good]])
  have clear: "?bs = bk" using ds(2) init unfolding emptied_def by (intro nth_equalityI) auto
  have s0: "sum_list (map (\<lambda>v. length (bk ! v)) Ps) = 0"
    using b0(2) pn by (simp add: sum_list_eq_0_iff) blast
  have total: "sum_list (map (\<lambda>v. length (?b ! v)) Ps) = cut_entries ?zs"
    using dist_mk_sum[OF sub dis pn, of 0] s0 by simp
  have fl: "length Ps < max_snat LENGTH('l)" "?m < max_snat LENGTH('l)" "3 < max_snat LENGTH('l)"
    using fit by linarith+
  note mk = wdmk_spec[OF F(1-3) good[folded F(4)] pn b0(2) fit(1) F(5) K(1-6) wfR2_Kshape0, unfolded F(4)]
  note di = wdist_spec[OF refl fl(1,2) wm fit(2) K(1,2,5,7,8,9,10) wfR2_Kshape0, unfolded sorted clear total]
  show ?thesis unfolding wwide_lists_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF mk], hypsubst)
     apply (rule spec_assertK[OF conjI[OF fl(2,3)]])
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule di)
    by (simp only: length_map; linarith)
qed

lemmas wwide_lists_llvm =
  llvm_costed_refinement[OF wwide_lists_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wwide_lists_bound]

abbreviation "sorted_core z \<equiv> sorted_list_of_set (fst (rcut z))"

lemma cut_lists_length [simp]: "length (cut_lists zs) = 3*length zs"
  by (induction zs) (simp_all add: sorted_cut_def)

lemma cut_lists_nth:
  assumes i: "i < length zs"
  shows "cut_lists zs ! (3*i) = sorted_core (zs!i)"
    "cut_lists zs ! (3*i+1) = sorted_list_of_set (fst (snd (rcut (zs!i))))"
    "cut_lists zs ! (3*i+2) = sorted_list_of_set (snd (snd (rcut (zs!i))))"
proof -
  have eq: "trip (cut_lists zs) =
    map (\<lambda>z. (sorted_core z,sorted_list_of_set (fst (snd (rcut z))),sorted_list_of_set (snd (snd (rcut z))))) zs"
    unfolding sorted_cut_def by (rule trip_map3)
  have n: "i < length (cut_lists zs) div 3" using i by simp
  show "cut_lists zs ! (3*i) = sorted_core (zs!i)"
    "cut_lists zs ! (3*i+1) = sorted_list_of_set (fst (snd (rcut (zs!i))))"
    "cut_lists zs ! (3*i+2) = sorted_list_of_set (snd (snd (rcut (zs!i))))"
    using trip_nth[OF n, unfolded eq nth_map[OF i] prod.inject] by simp_all
qed

end
