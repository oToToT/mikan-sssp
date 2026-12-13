section \<open>Collection from the region masks to the chosen side\<close>
theory Local_Output_W
  imports Keep_W
begin

hide_const (open) Correctness.cost
sepref_register mop_oarray_new "wvcloop TYPE('l::len2) (wvtrial TYPE('l))"
declare wvcloop_local_refine[sepref_fr_rules]

type_synonym vcover = "nat \<times> nat \<times> wcut option list \<times> nat \<times> bool list \<times> bool list \<times> vworkspace"
abbreviation "vcover_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a eoarray_assn (wcut_assn TY) \<times>\<^sub>a
    snat_assn' TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a vworkspace_assn TY"

definition wvcollect :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> vrow \<Rightarrow> vrow \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list
   \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> vworkspace \<Rightarrow> (vcover,ecost) nrest" where
  "wvcollect TY cfg f g n T Ps np ua wa X = doN {
     cs \<leftarrow> mop_oarray_new np;
     (i,(ua,wa,vU,vW),Y,cs,nc,fk,sc) \<leftarrow>
       wvcloop TY (wvtrial TY) cfg f g n T Ps np (0,(ua,wa,T,T),X,cs,0,0,0);
     ASSERT (3 < max_snat LENGTH('l));
     kp \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) 3 fk;
     sd \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 3;
     (k,cs) \<leftarrow> wkeep TY kp sd nc cs;
     RETURN (fk,sc,cs,k,ua,wa,Y) }"

sepref_register "wvcollect TYPE('l::len2)"
sepref_def wvcollect_impl is "uncurry9 (PR_CONST (wvcollect TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a (vrow_assn TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a
      (vworkspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vcover_assn TYPE('l)"
  unfolding PR_CONST_def wvcollect_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kvcollect :: "(char list,nat) acost" where
  "Kvcollect = Kvs (Kvc Kvtrial) + (blk_kb + for_it_cost) + for_exit_cost + cost'_narray_new 1"

lemma wfR2_Kvcollect: "wfR2 Kvcollect"
  unfolding Kvcollect_def
  by (simp add: wfR2_Kvc wfR2_Kvtrial wfR2_blk_kb for_it_cost_def for_exit_cost_def)

lemma Kvcollect_parts:
  "Kvs (Kvc Kvtrial) \<le> Kvcollect"
  "blk_kb + for_it_cost \<le> Kvcollect" "for_exit_cost \<le> Kvcollect"
  "cost'_narray_new 1 \<le> Kvcollect"
  unfolding Kvcollect_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "chosen_cost P n \<equiv> SPECT (emb P (lift_acost (n *m Kvcollect)))"

lemma vc_new:
  "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n None) (lift_acost (cost'_narray_new n)))"
  unfolding mop_oarray_new_def mop_olist_new_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?))+

lemma keep_cuts_exact:
  assumes cuts: "cuts_ok nc cs zs" and fk: "fkab fk sc = Some base" "fk \<le> 4"
    and lm: "length cs < max_snat LENGTH('l::len2)"
  shows "wkeep TYPE('l) (3 \<le> fk) (fk=3) nc cs \<le>
    chosen_cost (\<lambda>(k,ds). length ds=length cs \<and> k \<le> nc \<and>
      (\<forall>q<length ds. (ds!q \<noteq> None) = (q<k)) \<and>
      (fk=2 \<longrightarrow> k=0) \<and> rcab fk sc ds k = map_option (fold rj zs) base) (nc+1)"
proof -
  let ?ys = "kept (3 \<le> fk) (fk=3) nc cs"
  let ?k = "length ?ys"
  let ?rest = "replicate (nc-?k) None @ drop nc cs"
  let ?ds = "map Some ?ys @ ?rest"
  have parts: "nc \<le> length cs" "\<forall>q<nc. cs!q \<noteq> None" "\<forall>q<length cs. nc \<le> q \<longrightarrow> cs!q=None"
    "zs=rev (map (cutab \<circ> the) (take nc cs))" using cuts unfolding cuts_ok_def by blast+
  note run = wkeep_spec[OF parts(1,2) lm, where kp="3 \<le> fk" and sd="fk=3", unfolded kfold[OF parts(1,2)]]
  have bill: "nc *m (blk_kb + for_it_cost) + for_exit_cost \<le> (nc+1) *m Kvcollect"
    unfolding costmult_add_left costmult_one
    by (rule acost_add_mono_nat[OF costmult_mono_right[OF Kvcollect_parts(2)] Kvcollect_parts(3)])
  have le: "?k \<le> nc" using length_filter_le[of _ "map the (take nc cs)"] by simp
  have size: "length ?ds=length cs" using le parts(1) by (simp; arith)
  have none: "drop nc cs = replicate (length cs - nc) None"
    by (rule nth_equalityI) (use parts(3) in auto)
  have valid: "\<forall>q<length ?ds. (?ds!q \<noteq> None) = (q<?k)"
  proof (intro allI impI)
    fix q assume q: "q < length ?ds"
    show "(?ds!q \<noteq> None) = (q<?k)"
    proof (cases "q < ?k")
      case True then show ?thesis by (simp add: nth_append)
    next
      case False
      have short: "q-?k < length ?rest" using q False by (simp only: length_append length_map; arith)
      have sub: "set ?rest \<subseteq> {None}" by (auto simp: none set_replicate)
      have "?rest!(q-?k) = None" using nth_mem[OF short] sub by blast
      then show ?thesis using False by (subst nth_append, simp only: length_map if_not_P False, blast)
    qed
  qed
  have hv: "fk=2 \<longrightarrow> ?k=0" by (auto simp: kkeep_def)
  have ans: "rcab fk sc ?ds ?k = map_option (fold rj zs) base"
    unfolding parts(4) by (rule rcab_fold[OF fk parts(1), symmetric])
  show ?thesis
    apply (rule spec_postK[OF spec_weaken[OF run bill]], hypsubst)
    by (simp only: prod.case, intro conjI size le valid hv ans)
qed

context local_grid_ram
begin

definition chosen_post where
  "chosen_post P Ps t (result::vcover) \<longleftrightarrow>
    (case result of (fk,sc,ds,k,ua,wa,Y) \<Rightarrow>
     let al = cap_allowance P Ps P P in
       fk \<le> 4 \<and> (fk=2 \<longrightarrow> k=0) \<and> length ds = length Ps \<and> k \<le> length Ps \<and>
       (\<forall>q<length ds. (ds!q \<noteq> None) = (q<k)) \<and>
       length ua=N \<and> length wa=N \<and> marked ua\<subseteq>P \<and> marked wa\<subseteq>P \<and>
       (\<exists>u. t \<le> u \<and> u \<le> t+al \<and> vq_local m u Y) \<and>
       map_option (rcabs ua wa) (rcab fk sc ds k) = vc_answer P Ps P P \<and>
       collect_more P al (length Ps) P P (rcab fk sc ds k))"

theorem wvcollect_spec:
  assumes P: "P \<subseteq> V" "set Ps \<subseteq> P" "length Ps < max_snat LENGTH('l)"
    and ua: "marked ua = P" "length ua = N" and wa: "marked wa = P" "length wa = N"
    and ok: "vq_local m t X"
    and epoch: "t+cap_allowance P Ps P P < max_snat LENGTH('l)"
  shows "wvcollect TYPE('l) side_params (side_row True) (side_row False) N (G.vol P)
       Ps (length Ps) ua wa X \<le> chosen_cost (chosen_post P Ps t)
       (44*(length Ps+1)+(8000+10)*cap_allowance P Ps P P)"
proof -
  let ?T = "G.vol P"
  let ?n = "length Ps"
  let ?al = "cap_allowance P Ps P P"
  let ?rr = "(ua,wa,?T,?T)"
  have r: "vcreg P P ?rr" by (simp add: vcreg_def ua wa)
  note alloc = spec_weaken[OF vc_new narray_new_K[OF Kvcollect_parts(4)]]
  note loop = spec_weaken[OF wvcloop_spec[OF P r ok epoch] costmult_mono_right[OF Kvcollect_parts(1)]]
  note le = specc2_K[OF acost_le_trans_nat[OF vccost[OF vccost_parts(6)] Kvcollect_parts(1)]]
  note cmp = specc2_K[OF acost_le_trans_nat[OF Kvs_ops(7) Kvcollect_parts(1)]]
  have price: "(?n+1) + (vc_price Ps ?al + (1+(1+((?n+1)+0)))) \<le> 44*(?n+1)+(8000+10)*?al" by (simp only: distrib_left mult_1_right; linarith)
  show ?thesis unfolding wvcollect_def
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_bindK[OF alloc], hypsubst)
    apply (rule spec_bindK[OF loop])
    subgoal for _ state
    proof -
      assume final: "vc_final P ?al ?n ?n t (vc_answer P Ps P P) state"
      obtain i a w Y cs nc fk sc u zs base where
        st: "state = (i,(a,w,G.vol (marked a),G.vol (marked w)),Y,cs,nc,fk,sc)"
        and masks: "length a=N" "length w=N" "marked a \<subseteq> P" "marked w \<subseteq> P"
        and mem: "t \<le> u" "u \<le> t+?al" "vq_local m u Y"
        and c: "length cs=?n" "cuts_ok nc cs zs" "nc \<le> ?n"
        and f: "fkab fk sc=Some base" "fk \<le> 4"
        and ans: "map_option (rcabs a w) (map_option (fold rj zs) base) = vc_answer P Ps P P"
        and more: "collect_more P ?al ?n P P (map_option (fold rj zs) base)"
        using final unfolding vc_final_def by blast
      have fit: "length cs < max_snat LENGTH('l)" using c(1) P(3) by simp
      note compact = spec_moreK[OF keep_cuts_exact[OF c(2) f fit] add_right_mono[OF c(3)]]
      have three: "3 < max_snat LENGTH('l)" using cube_fit(1)[OF word(1)] by arith
      show ?thesis unfolding st prod.case
        apply (rule spec_assertK[OF three])
        apply (rule spec_bindK[OF le], hypsubst)
        apply (rule spec_bindK[OF cmp], hypsubst)
        apply (rule spec_bindK[OF compact])
        subgoal for _ _ y
        proof -
          obtain k ds where y: "y = (k,ds)" by (cases y)
          assume packed: "(case y of (j,z) \<Rightarrow> length z=length cs \<and> j \<le> nc \<and>
            (\<forall>q<length z. (z!q \<noteq> None) = (q<j)) \<and> (fk=2 \<longrightarrow> j=0) \<and>
            rcab fk sc z j = map_option (fold rj zs) base)"
          note d = packed[unfolded y prod.case]
          have low: "k \<le> ?n" by (rule order_trans[OF _ c(3)]) (use d in blast)
          have ok: "\<exists>v. t \<le> v \<and> v \<le> t+?al \<and> vq_local m v Y" using mem by blast
          have answer: "rcab fk sc ds k = map_option (fold rj zs) base" using d by blast
          show ?thesis unfolding y prod.case
            apply (rule spec_retK)
            unfolding chosen_post_def prod.case Let_def answer
            by (intro conjI; (rule f(2) | rule masks | rule ok | rule ans | rule more | rule low
                 | rule trans[OF conjunct1[OF d] c(1)] | use d in blast))
        qed
        done
    qed
    done
qed

lemmas wvcollect_llvm =
  llvm_costed_refinement[OF wvcollect_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvcollect_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms local_grid_ram.wvcollect_llvm wfR2_Kvcollect})
  then () else error "Unexpected oracle in local collection"
\<close>

end
