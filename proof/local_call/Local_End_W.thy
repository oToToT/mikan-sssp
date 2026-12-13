section \<open>Choosing the local continuation\<close>
theory Local_End_W
  imports "Mikan_Local_Ends.Local_Center_W" "Mikan_Local_Ends.Local_Light_W"
begin

text \<open>A flag of two represents a centre. A flag of three chooses
  the forward remainder, and a flag of four the reverse remainder.
  The collection theorem excludes all other flag values on a legal call.\<close>

definition wvend :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> grid_config
  \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list option list \<Rightarrow> vcover
  \<Rightarrow> (wsized_node \<times> wrws,ecost) nrest" where
  "wvend TY D widths0 cfg f g heavy d Ps np T pa qa bk result =
   (case result of (fk,sc,cs,nc,ua,wa,Y) \<Rightarrow> doN {
     ASSERT (3 < max_snat LENGTH('l));
     hv \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
     MIf hv
       (doN {
         wfcuts TY nc cs;
         (nd,u,pa,qa,Z) \<leftarrow> wrecenter TY D widths0 cfg f g heavy d Ps np T sc ua pa qa Y;
         RETURN (nd,u,wa,pa,qa,bk,Z) })
       (doN {
         sd \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 3;
         (nd,bk) \<leftarrow> MIf sd (wreside TY D d widths0 Ps np sd nc cs ua bk)
                             (wreside TY D d widths0 Ps np sd nc cs wa bk);
         RETURN (nd,ua,wa,pa,qa,bk,Y) }) })"

sepref_register "wvend TYPE('l::len2)"
sepref_def wvend_impl is "uncurry13 (PR_CONST (wvend TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a
     (vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
     (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d *\<^sub>a (vcover_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wvend_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context local_grid_ram
begin

abbreviation "small_grid \<equiv> grid_words D Gr.G0 Gr.N0"

definition end_post where
  "end_post P Ps t result \<longleftrightarrow> (case result of (nd,u,w,p,q,bk,Z) \<Rightarrow>
    sized_node Ps (single_node P) nd \<and> mask_ok P u \<and> mask_ok P w \<and> zeroed p \<and> zeroed q \<and>
    (\<exists>bs. bk=map Some bs \<and> emptied N bs) \<and>
    (\<exists>j. t \<le> j \<and> j \<le> t+single_al P+2 \<and> vq_local m j Z))"

abbreviation "end_price P Ps \<equiv>
   110*(length Ps+1) + 30*single_al P + 7800*(G.vol P+1)"

lemma resolve_flag:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d"
    and eq: "map_option (rcabs ua wa) (rcab fk sc cs nc) = cap_collection P"
  shows "(fk=2 \<longrightarrow> cap_collection P = Some (Band_Center sc) \<and> sc\<in>P \<and> divider.large_balls P sc)"
    "(fk\<noteq>2 \<longrightarrow> rcab fk sc cs nc = Some (RSide (fk=3) (czs nc cs)) \<and>
        cap_collection P = Some (Band_Side (fk=3) (map rcut (czs nc cs)) (marked (if fk=3 then ua else wa))))"
proof -
  have flag: "fk = 2 \<or> fk = 3 \<or> fk = 4"
    by (cases rule: cap_cases[OF P inv]) (use eq in \<open>auto simp: rcab_def split: if_splits\<close>)
  have ctr: "fk=2 \<Longrightarrow> cap_collection P = Some (Band_Center sc)"
    using eq by (simp add: rcab_def rcabs_def)
  show "fk=2 \<longrightarrow> cap_collection P = Some (Band_Center sc) \<and> sc\<in>P \<and> divider.large_balls P sc"
  proof
    assume h: "fk=2"
    show "cap_collection P = Some (Band_Center sc) \<and> sc\<in>P \<and> divider.large_balls P sc"
      by (cases rule: cap_cases[OF P inv]) (use ctr[OF h] in auto)
  qed
  show "fk\<noteq>2 \<longrightarrow> rcab fk sc cs nc = Some (RSide (fk=3) (czs nc cs)) \<and>
        cap_collection P = Some (Band_Side (fk=3) (map rcut (czs nc cs)) (marked (if fk=3 then ua else wa)))"
    using eq flag by (elim disjE; simp add: rcab_def rcabs_def)
qed

theorem wvend_spec:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and scratch: "zeroed pa" "zeroed qa" "emptied N bs"
    and epoch: "t + single_al P + 2 < max_snat LENGTH('l)"
    and base: "chosen_post P Ps t cover"
  shows "wvend TYPE('l) D small_grid side_params (side_row True) (side_row False) heavy_grid d Ps
      (length Ps) (G.vol P) pa qa (map Some bs) cover \<le> piece_cost (end_post P Ps t) (1+(end_price P Ps+1))"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?al = "single_al P"
  let ?n = "length Ps"
  obtain fk sc cs nc ua wa Y where cover: "cover=(fk,sc,cs,nc,ua,wa,Y)" by (cases cover)
  note f = piece_fit[OF P Ps]
  have three: "3 < ?M" using f(6) by arith
  note z = base[unfolded cover chosen_post_def prod.case Let_def ps_canonical[OF Ps, symmetric]]
  have nc: "fk=2 \<longrightarrow> nc=0" "length cs=?n" "nc \<le> ?n" "\<forall>q<length cs. (cs!q \<noteq> None) = (q<nc)"
    and masks: "mask_ok P ua" "mask_ok P wa"
    and val: "map_option (rcabs ua wa) (rcab fk sc cs nc) = cap_collection P"
    and more: "collect_more P ?al ?n P P (rcab fk sc cs nc)"
    using z unfolding mask_ok_def ps_canonical[OF Ps] by blast+
  obtain j where j: "t\<le>j" "j\<le>t+?al" "vq_local m j Y" using z unfolding ps_canonical[OF Ps] by blast
  note flag = resolve_flag[OF P inv val]
  note cmp = specc2_K[OF Kpiece_ops(19)]
  show ?thesis unfolding cover wvend_def prod.case
    apply (rule spec_assertK[OF three])
    apply (rule spec_bindK[OF cmp], hypsubst)
    apply (rule mif_K[OF _ _ Kpiece_ops(13)])
    subgoal premises h
    proof -
      have hv: "fk=2" using h by simp
      note center = mp[OF flag(1) hv]
      have hit: "cap_collection P = Some (Band_Center sc)" "sc\<in>P" "divider.large_balls P sc" using center by blast+
      have low: "nc=0" by (rule mp[OF nc(1) hv])
      have okay: "nc \<le> length cs" "nc < ?M" "\<forall>i<nc. cs!i \<noteq> None"
        "\<forall>i. nc \<le> i \<longrightarrow> i < length cs \<longrightarrow> cs!i=None"
      proof -
        show "nc \<le> length cs" "nc < ?M" "\<forall>i<nc. cs!i \<noteq> None" using three by (simp_all add: low)
        show "\<forall>i. nc \<le> i \<longrightarrow> i < length cs \<longrightarrow> cs!i=None"
        proof (intro allI impI)
          fix i assume "nc \<le> i" and i: "i < length cs"
          show "cs!i=None"
          proof (rule ccontr)
            assume "cs!i \<noteq> None"
            then have "i < nc" by (rule iffD1[OF mp[OF spec[OF nc(4), of i] i]])
            then show False using low by arith
          qed
        qed
      qed
      have next_ok: "j+2 < ?M" using epoch j(2) by arith
      note free = wfcuts_spec[OF okay Kpiece_ops(16,2)]
      note run = wrecenter_spec[OF P Ps hit masks(1) scratch(1,2) next_ok j(3)]
      have bill: "nc+1 + (3*?n+1+(7800*(G.vol P+1)+(1+(1+(1+(1+0)))))+0) \<le> end_price P Ps"
        using low by (simp only: distrib_left mult_1_right; linarith)
      show ?thesis
        apply (rule spec_moreK[OF _ bill])
        apply (rule spec_bindK[OF free], hypsubst)
        apply (rule spec_bindK[OF run])
        subgoal premises hh for _ x
        proof -
          obtain nd u p q Z where x: "x=(nd,u,p,q,Z)" by (cases x)
          have post: "center_post P Ps j (nd,u,p,q,Z)" using hh unfolding x by simp
          have times: "t\<le>j+2" "j+2 \<le> t+?al+2" using j(1,2) by arith+
          show ?thesis unfolding x prod.case
            apply (rule spec_retK)
            unfolding end_post_def prod.case
            using post[unfolded center_post_def prod.case] masks(2) scratch(3) times by blast
        qed
        done
    qed
    subgoal premises h
    proof -
      let ?a = "if fk=3 then ua else wa"
      have no: "fk\<noteq>2" using h by simp
      note side = mp[OF flag(2) no]
      have good: "\<forall>z\<in>set (czs nc cs). rgood P z" "2*sum_list (map rsize (czs nc cs)) \<le> ?al"
        using more[unfolded collect_more_def conjunct1[OF side]] by blast+
      have mask: "mask_ok P ?a" using masks by simp
      note run = wreside_spec[OF P Ps conjunct2[OF side] mask scratch(3) nc(2-4) good]
      have A: "MIf (fk=3) (wreside TYPE('l) D d small_grid Ps ?n (fk=3) nc cs ua (map Some bs))
          (wreside TYPE('l) D d small_grid Ps ?n (fk=3) nc cs wa (map Some bs))
          \<le> piece_cost (light_post P Ps) (100*(?n+1)+30*?al+1)"
        by (rule mif_K[OF _ _ Kpiece_ops(13)]) (use run in simp_all)
      have bill: "1+((100*(?n+1)+30*?al+1)+0) \<le> end_price P Ps" by (simp only: distrib_left mult_1_right; linarith)
      show ?thesis
        apply (rule spec_moreK[OF _ bill])
        apply (rule spec_bindK[OF cmp], hypsubst)
        apply (rule spec_bindK[OF A])
        subgoal premises hh for _ x
        proof -
          obtain nd bk where x: "x=(nd,bk)" by (cases x)
          have post: "light_post P Ps (nd,bk)" using hh unfolding x by simp
          have next_ok: "j \<le> t+?al+2" using j(2) by arith
          show ?thesis unfolding x prod.case
            apply (rule spec_retK)
            unfolding end_post_def prod.case
            using post[unfolded light_post_def prod.case] masks scratch(1,2) j(1,3) next_ok by blast
        qed
        done
    qed
    done
qed

lemmas wvend_llvm =
  llvm_costed_refinement[OF wvend_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvend_spec]

end
end
