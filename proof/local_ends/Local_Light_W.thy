section \<open>The light ending of a division step\<close>
theory Local_Light_W
  imports Local_Words
begin

definition wreside :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool
    \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> bool list \<Rightarrow> nat list option list
    \<Rightarrow> (wsized_node \<times> nat list option list,ecost) nrest" where
  "wreside TY D d g Ps np sd nc cs a bk = (case g of (_,n,hs,bw) \<Rightarrow> doN {
     R1 \<leftarrow> wbfilt TY Ps np a;
     R2 \<leftarrow> wbfilt TY Ps np a;
     (nd,bk) \<leftarrow> wside TY D d hs bw n Ps np sd nc cs R1 R2 bk;
     ASSERT (nc+1 < max_snat LENGTH('l) \<and> nc+nc < max_snat LENGTH('l) \<and> nc+nc+1 < max_snat LENGTH('l));
     nk \<leftarrow> SPECc2 ''add'' (+) nc 1;
     tmp \<leftarrow> SPECc2 ''add'' (+) nc nc;
     no \<leftarrow> SPECc2 ''add'' (+) tmp 1;
     RETURN ((nk,no,nd),bk) })"

sepref_register "wreside TYPE('l::len2)"

sepref_def wreside_impl is "uncurry9 (PR_CONST (wreside TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (eoarray_assn (wcut_assn TYPE('l)))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wreside_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma each_cut_size:
  assumes nc: "nc \<le> length cs" and pay: "2 * sum_list (map rsize (czs nc cs)) \<le> al"
    and fit: "al < M"
  shows "\<forall>q<nc. length (fst (snd (the (cs!q)))) < M"
proof (intro allI impI)
  fix q assume q: "q<nc"
  have i: "q < length (take nc cs)" using q nc by simp
  have sub: "rsize (cutab (the (cs!q))) \<in> set (map rsize (czs nc cs))"
    by (rule set_map[of rsize, THEN equalityD2, THEN subsetD], rule imageI,
        simp only: set_map, rule image_eqI[OF _ nth_mem[OF i]], simp add: q)
  have size: "rsize (cutab c) = length (fst (snd c))" for c by (cases c) (simp add: cutab_def)
  show "length (fst (snd (the (cs!q)))) < M"
    using member_le_sum_list[OF sub] pay fit unfolding size[of "the (cs!q)"] by arith
qed

lemma side_count: "length (side_outs sd xs R) = length xs + length xs + 1"
  using arg_cong[OF side_tag_order[of sd xs R], of length] by simp

lemma light_arithmetic:
  fixes t n size m nc al :: nat
  assumes "t \<le> 8*n+30*size+40 * m + 20" "2*size \<le> al" "m=nc" "nc \<le> n"
  shows "n+2+(n+2+(2*t+(1+(1+(1+0))))) \<le> 100*(n+1)+30*al"
proof -
  have a: "2*t \<le> 2*(8*n+30*size+40 * m +20)" by (rule mult_le_mono2[OF assms(1)])
  have b: "30*(2*size) \<le> 30*al" by (rule mult_le_mono2[OF assms(2)])
  have c: "80 * m \<le> 80*n" using mult_le_mono2[OF assms(4), of 80] by (simp only: assms(3))
  show ?thesis using a b c by (simp only: distrib_left mult.assoc[symmetric] mult_1_right; linarith)
qed

context local_grid_ram
begin

definition light_post where
  "light_post P Ps result \<longleftrightarrow> (case result of (nd,bk) \<Rightarrow> sized_node Ps (single_node P) nd \<and>
    (\<exists>bs. bk=map Some bs \<and> emptied N bs))"

theorem wreside_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and side: "cap_collection P = Some (Band_Side sd (map rcut (czs nc cs)) (marked a))"
    and mask: "mask_ok P a" and bk: "emptied N bs"
    and cs: "length cs=length Ps" "nc \<le> length Ps" "\<forall>q<length cs. (cs!q \<noteq> None) = (q<nc)"
    and G: "\<forall>z\<in>set (czs nc cs). rgood P z"
    and pay: "2 * sum_list (map rsize (czs nc cs)) \<le> single_al P"
  shows "wreside TYPE('l) D d (grid_words D Gr.G0 Gr.N0) Ps (length Ps) sd nc cs a (map Some bs)
    \<le> piece_cost (light_post P Ps) (100*(length Ps+1)+30*single_al P)"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?n = "length Ps"
  let ?R = "filter ((!) a) Ps"
  let ?zs = "czs nc cs"
  let ?s = "rside Ps sd ?zs ?R bs"
  note f = piece_fit[OF P Ps]
  note F = filtered_mask[OF Ps f(2) mask]
  have sub: "set ?R \<subseteq> P" using mask F(2) unfolding mask_ok_def by simp
  have v: "\<forall>v\<in>set Ps. v < length a" using Ps(2) mask f(2) unfolding mask_ok_def by auto
  have ds: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have nc: "nc \<le> length cs" using cs(1,2) by simp
  have live: "\<forall>q<nc. cs!q \<noteq> None" "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs!q=None"
  proof -
    show "\<forall>q<nc. cs!q \<noteq> None"
    proof (intro allI impI)
      fix q assume q: "q < nc"
      show "cs!q \<noteq> None" by (rule iffD2[OF mp[OF spec[OF cs(3), of q] less_le_trans[OF q nc]] q])
    qed
    show "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs!q=None"
    proof (intro allI impI)
      fix q assume q: "nc \<le> q" "q < length cs"
      show "cs!q=None"
      proof (rule ccontr)
        assume "cs!q \<noteq> None"
        then have "q<nc" by (rule iffD1[OF mp[OF spec[OF cs(3), of q] q(2)]])
        then show False using q(1) by arith
      qed
    qed
  qed
  have fit: "6*nc+5 < ?M" "nc+1 < ?M \<and> nc+nc < ?M \<and> nc+nc+1 < ?M" using f(5) cs(2) by arith+
  note filt = wbfilt_spec[OF refl f(3) v f(4) Kpiece_ops(15,2,8)]
  note side_run = wside_spec[OF nc live G ds Ps(2) f(2) bk refl fit(1) f(4)
    each_cut_size[OF nc pay f(12)] f(6-10), where sd=sd and R="?R"]
  note run = spec_weaken[OF side_run costmult_mono_right[OF Kpiece_parts(1)]]
  note out = rside_spec[OF Ps f(2) G F(1) sub bk, where sd=sd]
  have len: "length ?zs=nc" using nc by simp
  have shape: "nabs (fst (tval ?s)) = single_node P" unfolding out(1) single_node_side[OF P side] F(2) ..
  have counts: "nc+1 = length (node_kids (single_node P))"
    "nc+nc+1 = length (node_outer (single_node P))"
    by (simp_all add: single_node_side[OF P side] side_kids_length side_count len min_absorb2[OF nc])
  have bill: "?n+2+(?n+2+(2*ttime ?s+(1+(1+(1+0))))) \<le> 100*(?n+1)+30*single_al P"
    by (rule light_arithmetic[OF out(4) pay len cs(2)])
  note add = specc2_K[OF Kpiece_ops(4)]
  show ?thesis unfolding wreside_def prod.case cap_width(2)[symmetric]
    apply (rule spec_moreK[OF _ bill])
    apply (rule spec_bindK[OF filt], hypsubst)
    apply (rule spec_bindK[OF filt], hypsubst)
    apply (rule spec_bindK[OF run])
    subgoal premises h for _ _ x
    proof -
      obtain nd bk' where x: "x=(nd,bk')" by (cases x)
      have post: "wnode_full nd \<and> fst (tval ?s) = wnab Ps nd \<and> bk'=map Some (snd (tval ?s))"
        using h by (simp only: x prod.case Let_def case_prod_unfold fst_conv snd_conv)
      note y = conjunct1[OF post] conjunct1[OF conjunct2[OF post]] conjunct2[OF conjunct2[OF post]]
      show ?thesis unfolding x prod.case
        apply (rule spec_assertK[OF fit(2)])
        apply (rule spec_bindK[OF add], hypsubst)
        apply (rule spec_bindK[OF add], hypsubst)
        apply (rule spec_bindK[OF add], hypsubst)
        apply (rule spec_retK)
        unfolding light_post_def sized_node_def prod.case y(2)[symmetric]
        using y(1,3) counts out(2,3) shape by blast
    qed
    done
qed

lemmas wreside_llvm =
  llvm_costed_refinement[OF wreside_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wreside_spec]

end
end
