section \<open>Choosing the local continuation\<close>
theory Local_End_W
  imports "Mikan_Local_Ends.Local_Light_W"
begin

text \<open>The flag chooses the middle subtree. The same two-ended layout
  retains every earlier light cut, including those in the other direction.\<close>

definition wvend :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> grid_config \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> grid_config
  \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list option list \<Rightarrow> vcover
  \<Rightarrow> (wsized_node \<times> wrws,ecost) nrest" where
  "wvend TY D widths0 cfg f g heavy d Ps np pa qa bk result =
   (case result of (fk,sc,cs,nc,ua,wa,Y) \<Rightarrow> case widths0 of (_,n,hs,bw) \<Rightarrow> doN {
     ASSERT (2 < max_snat LENGTH('l));
     hv \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
     (z,slots,a,bx,Z) \<leftarrow> MIf hv (wrecenter TY cfg f g heavy d Ps np ua sc pa qa Y)
          (wlight_end TY Ps np d ua pa qa Y);
     ((nk,no,ks,os),bk) \<leftarrow> warrange TY Ps np d z slots (nc,cs) bk;
     ASSERT (128 < max_snat LENGTH('l) \<and> 512 < max_snat LENGTH('l) \<and>
        128*hs < max_snat LENGTH('l) \<and> 512*n < max_snat LENGTH('l));
     j \<leftarrow> wdivz D hs;
     ASSERT (j+1 < max_snat LENGTH('l));
     skin \<leftarrow> SPECc2 ''add'' (+) j 1;
     bi \<leftarrow> SPECc2 ''mul'' (*) 128 hs;
     bo \<leftarrow> SPECc2 ''mul'' (*) 512 n;
     RETURN ((nk,no,ks,skin,bi,os,bw,bo),ua,wa,a,bx,bk,Z) })"

sepref_register "wvend TYPE('l::len2)"
sepref_def wvend_impl is "uncurry12 (PR_CONST (wvend TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a
     (vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
     (grid_config_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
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
   128*(length Ps+1) + 30*single_al P + 7800*(G.vol P+1)"

lemma select_middle:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and mask: "mask_ok P ua" "marked ua=chain_tail (cap_collection P)"
    and tag: "(if fk=2 then Some sc else None) = cap_center P"
    and scratch: "zeroed pa" "zeroed qa"
    and epoch: "j+2 < max_snat LENGTH('l)" and ok: "vq_local m j Y"
  shows "MIf (fk=2) (wrecenter TYPE('l) side_params (side_row True) (side_row False) heavy_grid d
      Ps (length Ps) ua sc pa qa Y)
       (wlight_end TYPE('l) Ps (length Ps) d ua pa qa Y)
    \<le> piece_cost (middle_post (chain_tail (cap_collection P)) (cap_center P) j)
      (middle_charge (length Ps) (G.vol P)+1)"
proof (rule mif_K[OF _ _ Kpiece_ops(13)])
  assume "fk=2"
  then have eq: "cap_center P = Some sc" using tag by auto
  note h = chain_stop[OF P subset_refl collection_valid[OF P] eq]
  show "wrecenter TYPE('l) side_params (side_row True) (side_row False) heavy_grid d Ps (length Ps)
     ua sc pa qa Y \<le> piece_cost (middle_post (chain_tail (cap_collection P)) (cap_center P) j)
       (middle_charge (length Ps) (G.vol P))"
    unfolding eq by (rule wrecenter_spec[OF P Ps mask conjunct1[OF h] conjunct2[OF h] scratch epoch ok])
next
  assume "fk\<noteq>2"
  then have eq: "cap_center P = None" using tag by auto
  show "wlight_end TYPE('l) Ps (length Ps) d ua pa qa Y \<le>
     piece_cost (middle_post (chain_tail (cap_collection P)) (cap_center P) j)
       (middle_charge (length Ps) (G.vol P))"
    unfolding eq by (rule wlight_end_spec[OF P Ps mask scratch ok])
qed

theorem wvend_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and scratch: "zeroed pa" "zeroed qa" "emptied N bs"
    and epoch: "t + single_al P + 2 < max_snat LENGTH('l)"
    and base: "chosen_post P Ps t cover"
  shows "wvend TYPE('l) D small_grid side_params (side_row True) (side_row False) heavy_grid d Ps
      (length Ps) pa qa (map Some bs) cover \<le> piece_cost (end_post P Ps t) (1+(end_price P Ps+1))"
proof -
  let ?M = "max_snat LENGTH('l)" and ?al = "single_al P" and ?n = "length Ps"
  let ?R = "chain_tail (cap_collection P)" and ?q = "cap_center P"
  let ?ks = "mid_k ?R ?q" and ?os = "mid_o ?R ?q"
  obtain fk sc cs nc ua wa Y where cover: "cover=(fk,sc,cs,nc,ua,wa,Y)" by (cases cover)
  note f = piece_fit[OF P Ps]
  have two: "2 < ?M" using f(6) by arith
  have fit: "128 < ?M \<and> 512 < ?M \<and> 128 * cap_shells < ?M \<and> 512 * Gr.N0 < ?M"
    using f(6-9) by blast
  note z = base[unfolded cover chosen_post_def prod.case Let_def]
  have nc: "length cs=?n" "nc \<le> ?n" "\<forall>q<length cs. (cs!q \<noteq> None) = (q<nc)"
    and masks: "mask_ok P ua" "marked ua=?R" "mask_ok P wa"
    and tag: "(if fk=2 then Some sc else None) = ?q"
    and g: "\<forall>v\<in>set (czs nc cs). rgood P v" "2*sum_list (map rsize (czs nc cs)) \<le> ?al"
       "map chain_item (czs nc cs) = chain_rows (cap_collection P)"
    using z unfolding mask_ok_def ps_canonical[OF Ps] by blast+
  obtain j where j: "t\<le>j" "j\<le>t+?al" "vq_local m j Y" using z unfolding ps_canonical[OF Ps] by blast
  have ep: "j+2 < ?M" using epoch j(2) by arith
  note mid = select_middle[OF P Ps masks(1,2) tag scratch(1,2) ep j(3)]
  let ?us = "map the (take nc cs)"
  have size: "length ?us \<le> ?n" using nc(1) by simp
  have ncs: "nc \<le> length cs" using nc by simp
  note buf = buffer_canonical[OF ncs nc(3), unfolded nc(1)]
  have mem: "set Ps\<subseteq>{..<N}" using f(2) Ps(2) by simp
  have rows: "map cutab ?us = czs nc cs" by (simp only: map_map)
  note raw = arrange_bound[OF Ps(1) mem scratch(3) size g(1)[folded rows, folded Ps(2)]
    g(2)[folded rows] middle_counts(1,2)[where X="?R" and q="?q"] middle_counts(3)[of ?q] f(13), folded buf]
  note arr = spec_weaken[OF raw costmult_mono_right[OF Kpiece_parts(1)]]
  note shape = local_sized[OF P Ps g(3)[folded rows]]
  note dv = spec_oneK[OF wdivz_spec Kpiece_ops(14)]
  note add = specc2_K[OF Kpiece_ops(4)]
  note mul = specc2_K[OF Kpiece_ops(6)]
  have price: "1+(middle_charge ?n (G.vol P)+1+(arrange_charge ?n ?al+(1+(1+(1+(1+0))))))
     \<le> 1+(end_price P Ps+1)" unfolding distrib_left by linarith
  show ?thesis unfolding cover wvend_def prod.case
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_assertK[OF two])
    apply (rule spec_bindK[OF specc2_K[OF Kpiece_ops(19)]], hypsubst)
    apply (rule spec_bindK[OF mid])
    subgoal premises h for _ x
    proof -
      obtain zz slots a bx Z where x: "x=(zz,slots,a,bx,Z)" by (cases x)
      have data: "zz=mid_z ?q" "slots=(map Some (child_table ?ks),map Some (core_table (mid_z ?q) ?os))"
        "zeroed a" "zeroed bx" "vq_local m (j+mid_z ?q) Z"
        using h unfolding x middle_post_def prod.case by auto
      have clock: "\<exists>u. t\<le>u \<and> u\<le>t+?al+2 \<and> vq_local m u Z"
        by (rule exI[of _ "j+mid_z ?q"], intro conjI, use j(1) in arith,
            use j(2) middle_counts(3)[of ?q] in arith, rule data(5))
      show ?thesis unfolding x prod.case data(1,2)
        apply (rule spec_bindK[OF arr], hypsubst, simp only: prod.case)
        apply (rule spec_assertK[OF fit])
        apply (rule spec_bindK[OF dv], hypsubst)
        apply (rule spec_assertK[OF f(10)])
        apply (rule spec_bindK[OF add], hypsubst)
        apply (rule spec_bindK[OF mul], hypsubst)
        apply (rule spec_bindK[OF mul], hypsubst)
        apply (rule spec_retK)
        unfolding end_post_def prod.case
        using shape masks(1,3) data(3,4) scratch(3) clock
        by (simp only: cap_width(2)[symmetric] add_0_right add_Suc_right One_nat_def; blast)
    qed
    done
qed

lemmas wvend_llvm = llvm_costed_refinement[
  OF wvend_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvend_spec]

end

end
