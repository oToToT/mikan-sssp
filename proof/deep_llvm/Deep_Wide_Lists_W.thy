section \<open>Producing sorted lists for the wide cuts\<close>
theory Deep_Wide_Lists_W
  imports Deep_Group_W
begin

text \<open>Use the band solver's distribution routines once per direction.
  Each occupied slot produces three arrays in order: the removed core,
  the padded child and the peel. One scan of the sorted parent puts
  all three kinds of lists in vertex order.\<close>

definition wwide_lists :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcut_buffer \<Rightarrow>
    nat list option list \<Rightarrow> (nat list option list \<times> nat list option list,ecost) nrest" where
  "wwide_lists TY Ps np buf bk = (case buf of (n,cs) \<Rightarrow> doN {
     bk \<leftarrow> wdmk TY n cs bk;
     ASSERT (3*n < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     m \<leftarrow> SPECc2 ''mul'' (*) 3 n;
     wdist TY Ps np m bk })"

sepref_register "wwide_lists TYPE('l::len2)"

sepref_def wwide_lists_impl is "uncurry3 (PR_CONST (wwide_lists TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wcut_buffer_assn TYPE('l))\<^sup>d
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
      using wide_group_size[OF fin, of "[cutab (zs!q)]"] ok by simp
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

subsection \<open>Both groups from the final pass\<close>

type_synonym wwide_arrays = "nat \<times> nat \<times> nat list option list \<times> nat list option list \<times> nat list option list"
abbreviation "wwide_arrays_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a bk_assn TY"

definition wgroup_lists :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wwide_output \<Rightarrow>
    nat list option list \<Rightarrow> (wwide_arrays,ecost) nrest" where
  "wgroup_lists TY Ps np num rows bk = doN {
     ((nl,ls),(nr,rs)) \<leftarrow> wgroup TY num rows;
     (lefts,bk) \<leftarrow> wwide_lists TY Ps np (nl,ls) bk;
     (rights,bk) \<leftarrow> wwide_lists TY Ps np (nr,rs) bk;
     RETURN (nl,nr,lefts,rights,bk) }"

sepref_register "wgroup_lists TYPE('l::len2)"

sepref_def wgroup_lists_impl is "uncurry4 (PR_CONST (wgroup_lists TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wwide_output_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wwide_arrays_assn TYPE('l)"
  unfolding PR_CONST_def wgroup_lists_def
  by sepref_solver

definition group_list_ticks :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "group_list_ticks np n = 6*n*np + 26*n + 20*np + 15"

lemma group_list_charge:
  assumes n: "length ls + length rs \<le> num" and fin: "finite P"
    and good: "\<forall>z \<in> set (ls@rs). rgood P z"
  shows "(8*num+3) + (cut_allowance (card P) ls + (cut_allowance (card P) rs + 0))
      \<le> group_list_ticks (card P) num"
proof -
  have bound: "cut_entries zs \<le> 3 * (length zs * card P)" if "\<forall>z\<in>set zs. rgood P z" for zs
    by (rule order_trans[OF cut_sum[OF that] mult_le_mono2[OF wide_group_size[OF fin that]]])
  have l: "cut_entries ls \<le> 3 * (length ls * card P)"
    and r: "cut_entries rs \<le> 3 * (length rs * card P)" by (rule bound, use good in simp)+
  have sz: "length ls * card P + length rs * card P \<le> num * card P"
    using mult_le_mono1[OF n, of "card P"] by (simp only: add_mult_distrib)
  show ?thesis unfolding group_list_ticks_def mult.assoc using sz n l r by linarith
qed

context candidate_attempt
begin

abbreviation "filled_groups ls rs bk \<equiv>
  (length ls,length rs,map Some (cut_lists ls),map Some (cut_lists rs),map Some bk)"

definition list_result where
  "list_result sol num bk y \<longleftrightarrow>
    (\<exists>cs fs ls rs. let R = attempt_region cs in
      y = filled_groups ls rs bk \<and> length ls + length rs \<le> num \<and>
      num < 2^(2^e) \<and> attempt_centers_ok cs \<and>
      (\<forall>z \<in> set (ls @ rs). rgood P z) \<and>
      wide_order wide_peel P (wide_tree cs) d R ls rs \<and>
      R \<notin> set (group_pads ls @ group_pads rs) \<and>
      computed_division P (2^e) R = Inr fs \<and>
      sol = Some (Inr (arranged_node ls rs R,R,fs)))"

lemma group_list_fit:
  assumes c: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and num: "num < 2^(2^e)"
  shows "6*num + 5 < max_snat LENGTH('l)" "card P + card P + 1 < max_snat LENGTH('l)"
proof -
  have "(2::nat)^(2^e) \<le> (2^b)^2" by (rule retry_limit[OF large])
  also have "\<dots> \<le> B.bG" unfolding B.bG_def by simp
  also have "\<dots> \<le> B" by (rule band_mags(1)[OF c])
  finally have big: "num \<le> B" using num by arith
  have "6*num + 5 \<le> (B+8)*(B+8)" using big unfolding distrib_left distrib_right by linarith
  also have "\<dots> \<le> (B+8)*(B+8)*(B+8)" by simp
  finally show "6*num + 5 < max_snat LENGTH('l)" by (rule le_less_trans[OF _ fit])
  have "card P \<le> N" using card_mono[OF _ subset_trans[OF P(1) region]] by simp
  then show "card P + card P + 1 < max_snat LENGTH('l)"
    using bconst_facts(3)[OF c] cube_fit(3)[OF fit] by linarith
qed

text \<open>The saved table may have many skipped centers. Even charging
  every slot for the full parent scan leaves the factor b times tau
  squared in the denominator. No such product is stored in a word.\<close>

lemma group_list_rate:
  assumes large: "6 \<le> b" "e = deep_exponent b" and num: "num < 2^(2^e)"
  shows "group_list_ticks (card P) num * (b * ((2::nat)^e)^2) \<le>
     35 * G.vol P * ((2::nat)^b)^2"
proof -
  let ?M = "G.vol P" and ?t = "(2::nat)^e" and ?n = "(2::nat)^(2^e)"
  have m: "1 \<le> ?M" using G.vol_pos[OF P(1,2)] by simp
  have p: "card P \<le> ?M" by (rule card_le_vol) (use region P(1) in blast)
  have h: "num*card P \<le> num*?M" "num*1 \<le> num*?M" by (rule mult_le_mono2[OF p], rule mult_le_mono2[OF m])
  have bound: "group_list_ticks (card P) num \<le> 35 * ?M * Suc num"
    using m p h unfolding group_list_ticks_def
    by (simp only: mult.assoc mult_Suc_right mult_1_right mult.commute[of ?M num]; linarith)
  have rest: "?n * ?t^2 * b \<le> ((2::nat)^b)^2"
    by (rule deep_exponent_choice(2)[OF large(1), folded large(2)])
  have "group_list_ticks (card P) num * (b * ?t^2) \<le> 35 * ?M * ?n * (b * ?t^2)"
    by (rule mult_le_mono1, rule order_trans[OF bound], rule mult_le_mono2) (use num in simp)
  also have "\<dots> = 35 * ?M * (?n * ?t^2 * b)" by (simp only: mult_ac)
  also have "\<dots> \<le> 35 * ?M * ((2::nat)^b)^2" by (rule mult_le_mono2[OF rest])
  finally show ?thesis .
qed

theorem wgroup_lists_bound:
  assumes result: "drive_answer sol Ps a B epoch_max (False,nd,num,rows,ps,marks,m)"
    and a: "length a = N" "marked a = P" and C: "bconst B"
    and large: "6 \<le> b" "e = deep_exponent b"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and ps: "sorted_wrt (<) Ps" "set Ps = P" and init: "emptied N bk"
  shows "wgroup_lists TYPE('l) Ps (length Ps) num rows (map Some bk) \<le> SPECT
    (emb (list_result sol num bk) (lift_acost (group_list_ticks (card P) num *m Kwide_replay)))"
proof -
  have len: "length Ps = card P" using ps distinct_card[of Ps] by (simp add: strict_sorted_iff)
  have sub: "set Ps \<subseteq> {..<N}" unfolding ps(2) by (rule subset_trans[OF P(1) region])
  have K: "Kwide_pass \<le> Kwide_replay" "Kshape0 \<le> Kwide_replay"
    unfolding Kwide_replay_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  note group = spec_weaken[OF wgroup_frontier_bound[OF result a C large fit] costmult_mono_right[OF K(1)]]
  have base: "8*num+3 \<le> group_list_ticks (card P) num" unfolding group_list_ticks_def by linarith
  have split: "group_list_ticks (card P) num = (8*num+3) + (group_list_ticks (card P) num - (8*num+3))"
    using base by arith
  show ?thesis unfolding wgroup_lists_def
    apply (subst split)
    apply (rule spec_bindK[OF group])
    subgoal premises assm for y
    proof -
      obtain cs fs us vs where y: "y = (cut_buffer num us,cut_buffer num vs)"
        and n: "length us + length vs \<le> num" "num < 2^(2^e)" and good: "attempt_centers_ok cs"
        and cuts: "\<forall>z \<in> set (map cutab us @ map cutab vs). rgood P z"
        and order: "wide_order wide_peel P (wide_tree cs) d (attempt_region cs) (map cutab us) (map cutab vs)"
        and unique: "attempt_region cs \<notin> set (group_pads (map cutab us) @ group_pads (map cutab vs))"
        and run: "computed_division P (2^e) (attempt_region cs) = Inr fs"
        and sol: "sol = Some (Inr (arranged_node (map cutab us) (map cutab vs) (attempt_region cs),attempt_region cs,fs))"
        using assm unfolding group_result_def Let_def
        apply (elim exE conjE)
        subgoal for cs fs us vs by (rule that[of us vs cs fs], assumption+)
        done
      note F = group_list_fit[OF C large fit n(2)]
      have one: "wwide_lists TYPE('l) Ps (length Ps) (cut_buffer num zs) (map Some bk) \<le>
          SPECT (emb (\<lambda>z. z = (map Some (cut_lists (map cutab zs)),map Some bk))
             (lift_acost (cut_allowance (card P) (map cutab zs) *m Kwide_replay)))"
        if sz: "length zs \<le> num" and ok: "\<forall>z\<in>set (map cutab zs). rgood P z" for zs
      proof -
        have f: "6*length zs+5 < max_snat LENGTH('l)" using F(1) sz by linarith
        note spec = wwide_lists_bound[OF ps(1) sub init sz ok[folded ps(2)] f F(2)[folded len]]
        show ?thesis by (rule spec_weaken[OF spec]) (simp only: len, rule costmult_mono_right[OF K(2)])
      qed
      have size: "length us \<le> num" "length vs \<le> num" using n(1) by arith+
      note valid = cuts[unfolded set_append ball_Un]
      have pay: "length (map cutab us) + length (map cutab vs) \<le> num" using n by simp
      note price = group_list_charge[OF pay G.finite_sub[OF P(1)] cuts]
      show ?thesis unfolding y prod.case
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF one[OF size(1) conjunct1[OF valid]]], hypsubst)
         apply (simp only: prod.case)
         apply (rule spec_bindK[OF one[OF size(2) conjunct2[OF valid]]], hypsubst)
         apply (simp only: prod.case)
         apply (rule spec_retK[where n=0])
         apply (unfold list_result_def)
         apply (rule exI[of _ cs], rule exI[of _ fs], rule exI[of _ "map cutab us"], rule exI[of _ "map cutab vs"])
         apply (unfold Let_def)
         apply (intro conjI pay n(2) good cuts order unique run sol)
         apply (simp only: length_map)
        using price by arith
    qed
    done
qed

lemmas wgroup_lists_llvm =
  llvm_costed_refinement[OF wgroup_lists_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wgroup_lists_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wwide_lists_llvm candidate_attempt.wgroup_lists_llvm candidate_attempt.group_list_rate})
  then () else error "Unexpected oracle in the construction of the sorted wide lists"
\<close>

end
