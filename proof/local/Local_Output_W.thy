section \<open>Collection from the masks to the common remainder\<close>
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
     RETURN (fk,sc,cs,nc,ua,wa,Y) }"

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
  "Kvcollect = Kvs (Kvc Kvtrial) + cost'_narray_new 1"

lemma wfR2_Kvcollect: "wfR2 Kvcollect"
  unfolding Kvcollect_def
  by (simp add: wfR2_Kvc wfR2_Kvtrial)

lemma Kvcollect_parts:
  "Kvs (Kvc Kvtrial) \<le> Kvcollect"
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

context local_grid_ram
begin

definition chosen_post where
  "chosen_post P Ps t (result::vcover) \<longleftrightarrow>
    (case result of (fk,sc,ds,k,ua,wa,Y) \<Rightarrow>
     let al = cap_allowance P Ps P; tr = cap_sweep P Ps P in
       fk \<le> 4 \<and> length ds = length Ps \<and> k \<le> length Ps \<and>
       (\<forall>q<length ds. (ds!q \<noteq> None) = (q<k)) \<and>
       length ua=N \<and> length wa=N \<and> marked ua\<subseteq>P \<and> marked wa=marked ua \<and>
       (\<exists>u. t \<le> u \<and> u \<le> t+al \<and> vq_local m u Y) \<and>
       (\<forall>z\<in>set (czs k ds). rgood P z) \<and> 2*sum_list (map rsize (czs k ds)) \<le> al \<and>
       (fk=2 \<longrightarrow> sc\<in>marked ua \<and> 2*G.vol P \<le> al) \<and>
       map chain_item (czs k ds) = chain_rows tr \<and> marked ua = chain_tail tr \<and>
       (if fk=2 then Some sc else None) = chain_tag tr)"

theorem wvcollect_spec:
  assumes P: "P \<subseteq> V" "set Ps \<subseteq> P" "length Ps < max_snat LENGTH('l)"
    and ua: "marked ua = P" "length ua = N" and wa: "marked wa = P" "length wa = N"
    and ok: "vq_local m t X"
    and epoch: "t+cap_allowance P Ps P < max_snat LENGTH('l)"
  shows "wvcollect TYPE('l) side_params (side_row True) (side_row False) N (G.vol P)
       Ps (length Ps) ua wa X \<le> chosen_cost (chosen_post P Ps t)
       (44*(length Ps+1)+(8000+10)*cap_allowance P Ps P)"
proof -
  let ?T = "G.vol P"
  let ?n = "length Ps"
  let ?al = "cap_allowance P Ps P"
  let ?rr = "(ua,wa,?T,?T)"
  have r: "vcreg P P ?rr" by (simp add: vcreg_def ua wa)
  note alloc = spec_weaken[OF vc_new narray_new_K[OF Kvcollect_parts(2)]]
  note loop = spec_weaken[OF wvcloop_spec[OF P r ok epoch] costmult_mono_right[OF Kvcollect_parts(1)]]
  have price: "(?n+1) + (vc_price Ps ?al + 0) \<le> 44*(?n+1)+(8000+10)*?al"
    by (simp only: distrib_left mult_1_right; linarith)
  show ?thesis unfolding wvcollect_def
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_bindK[OF alloc], hypsubst)
    apply (rule spec_bindK[OF loop])
    subgoal for _ state
    proof -
      let ?tr = "cap_sweep P Ps P"
      assume final: "vc_final P ?al ?n ?n t (vc_acc [] ?tr) state"
      obtain i a w Y cs nc fk sc u zs where
        st: "state = (i,(a,w,G.vol (marked a),G.vol (marked w)),Y,cs,nc,fk,sc)"
        and masks: "length a=N" "length w=N" "marked a \<subseteq> P" "marked w=marked a"
        and mem: "t \<le> u" "u \<le> t+?al" "vq_local m u Y"
        and c: "length cs=?n" "cuts_ok nc cs zs" "nc \<le> ?n" "fk \<le> 4"
        and good: "\<forall>z\<in>set zs. rgood P z" "2*sum_list (map rsize zs) \<le> ?al"
        and hv: "fk=2 \<longrightarrow> sc\<in>marked a \<and> 2*G.vol P \<le> ?al"
        and ans: "(map chain_item (rev zs), marked a, if fk=2 then Some sc else None) = vc_acc [] ?tr"
        using final unfolding vc_final_def by blast
      have ok: "\<exists>v. t \<le> v \<and> v \<le> t+?al \<and> vq_local m v Y" using mem by blast
      note slots = cut_prefix[OF c(2)]
      show ?thesis unfolding st prod.case
        apply (rule spec_retK, unfold chosen_post_def prod.case Let_def)
        using good hv ok masks c(1,3,4) ans slots(2)
        by (simp only: slots(1)[symmetric] set_rev rev_map[symmetric] sum_list_rev list.map append_Nil prod.inject; blast)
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
