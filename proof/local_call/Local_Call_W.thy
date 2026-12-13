section \<open>A timed capped step from the active vertex list\<close>
theory Local_Call_W
  imports Local_Clear_W
begin

text \<open>The search parameters are shared by every centre of a
  region. The two additional grid records contain scalar words only.
  No copy of an input row or of the queue is needed.\<close>

type_synonym local_cfg_words =
  "nat \<times> nat \<times> grid_config \<times> vparams \<times> vrow \<times> vrow \<times> grid_config \<times> nat"

abbreviation "local_cfg_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a grid_config_assn TY \<times>\<^sub>a
   vparams_assn TY \<times>\<^sub>a vrow_assn TY \<times>\<^sub>a vrow_assn TY \<times>\<^sub>a grid_config_assn TY \<times>\<^sub>a snat_assn' TY"

definition wpsum :: "'l::len2 itself \<Rightarrow> vparams \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wpsum TY cfg Ps np = (case cfg of (_,_,_,mass,_,_,_,_,_) \<Rightarrow> wsum TY mass Ps np)"

sepref_register "wpsum TYPE('l::len2)"
sepref_def wpsum_impl is "uncurry2 (PR_CONST (wpsum TYPE('l::len2)))"
  :: "(vparams_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpsum_def by sepref_solver

definition wlocal_split :: "'l::len2 itself \<Rightarrow> local_cfg_words \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wrws
    \<Rightarrow> (wsized_node \<times> wrws,ecost) nrest" where
  "wlocal_split TY cfg Ps np mem =
    (case cfg of (N,D,widths0,params,f,g,heavy,d) \<Rightarrow> case mem of (ua,wa,pa,qa,bk,X) \<Rightarrow> doN {
       T \<leftarrow> wpsum TY params Ps np;
       u \<leftarrow> wmark TY Ps np True ua;
       w \<leftarrow> wmark TY Ps np True wa;
       chosen \<leftarrow> wvcollect TY params f g N T Ps np u w X;
       result \<leftarrow> wvend TY D widths0 params f g heavy d Ps np T pa qa bk chosen;
       wvclear TY Ps np result })"

sepref_register "wlocal_split TYPE('l::len2)"
sepref_def wlocal_split_impl is "uncurry3 (PR_CONST (wlocal_split TYPE('l::len2)))"
  :: "(local_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wrws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wlocal_split_def
  by sepref_solver

lemma split_price:
  fixes n T al :: nat
  assumes "n \<le> T" "0<T"
  shows "2*n+1+(3*n+1+(3*n+1+((44*(n+1)+(8000+10)*al)+
    ((1+((110*(n+1)+30*al+7800*(T+1))+1))+(3*n+1+(3*n+1+0)))))) \<le>
    16000*(al+T)"
  using assms by (simp only: distrib_left distrib_right mult.assoc; linarith)

context local_grid_ram
begin

abbreviation "local_cfg \<equiv> (N,D,small_grid,side_params,side_row True,side_row False,heavy_grid,d)"

theorem wlocal_split_spec:
  assumes P: "P \<subseteq> V" and inv: "call_inv E c P d" and pos: "0 < G.vol P"
    and Ps: "sorted_wrt (<) Ps" "set Ps=P"
    and mem: "scratch_ok t W" and epoch: "t+single_al P+2 < max_snat LENGTH('l)"
  shows "wlocal_split TYPE('l) local_cfg Ps (length Ps) W \<le> piece_cost (split_post P Ps t)
    (16000*(single_al P + G.vol P))"
proof -
  obtain ua wa pa qa bk X where W: "W=(ua,wa,pa,qa,bk,X)" by (cases W)
  obtain bs where z: "blank ua" "blank wa" "zeroed pa" "zeroed qa" "bk=map Some bs" "emptied N bs" "vq_local m t X"
    using mem unfolding W scratch_ok_def prod.case by blast
  note f = piece_fit[OF P Ps]
  have masks: "mask_ok P ua" "mask_ok P wa" using z(1,2) unfolding mask_ok_def by blast+
  have len: "set Ps \<subseteq> {..<length ua}" "set Ps \<subseteq> {..<length wa}"
    using Ps(2) f(2) masks unfolding mask_ok_def by simp_all
  note u = mask_mark[OF f(2) Ps(2) masks(1)]
  note w = mask_mark[OF f(2) Ps(2) masks(2)]
  have v: "set Ps \<subseteq> P" using Ps(2) by simp
  have ep: "t+cap_allowance P Ps P P < max_snat LENGTH('l)"
    using epoch[unfolded ps_canonical[OF Ps]] by arith
  note collect = wvcollect_spec[OF P v f(3) u(1,2) w(1,2) z(7) ep]
  note chosen = spec_weaken[OF collect costmult_mono_right[OF Kpiece_parts(3)]]
  note finish = wvend_spec[OF P inv Ps z(3,4,6) epoch]
  note price = split_price[OF f(1) pos, where al="single_al P", unfolded ps_canonical[OF Ps]]
  show ?thesis unfolding wlocal_split_def prod.case W z(5) wpsum_def ps_canonical[OF Ps]
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_bindK[OF piece_sum[OF P Ps]], hypsubst)
    apply (rule spec_bindK[OF piece_mark[OF f(3) len(1)]], hypsubst)
    apply (rule spec_bindK[OF piece_mark[OF f(3) len(2)]], hypsubst)
    apply (rule spec_bindK[OF chosen])
    apply (rule spec_bindK[OF finish[unfolded ps_canonical[OF Ps]]], assumption)
    by (rule wvclear_spec[OF P Ps], assumption)
qed

lemmas wlocal_split_llvm =
  llvm_costed_refinement[OF wlocal_split_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wlocal_split_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms local_grid_ram.wlocal_split_llvm wfR2_Kpiece})
  then () else error "Unexpected oracle in the complete local split"
\<close>

end
