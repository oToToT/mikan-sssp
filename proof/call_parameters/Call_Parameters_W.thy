section \<open>Machine parameters for one recursive region\<close>
theory Call_Parameters_W
  imports "Mikan_Drive_Node.Drive_Node_W" "Mikan_Batch_Gridwords.Nested_Grids_W"
begin
hide_const (open) Correctness.cost

text \<open>The threshold in the last field is zero if no region can reach
  the large branch. The machine evaluates the power used for the stopping
  test only after the threshold test has succeeded.\<close>

type_synonym wscale_info = "nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat"
abbreviation "scale_info_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a
     wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"

type_synonym wparameters = "nat \<times> nat \<times> int \<times> grid_pair \<times> grid_config \<times> grid_pair"
abbreviation "parameters_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a sint_assn' TY \<times>\<^sub>a grid_pair_assn TY
  \<times>\<^sub>a grid_config_assn TY \<times>\<^sub>a grid_pair_assn TY"

definition wparameters :: "'l::len2 itself \<Rightarrow> wscale_info \<Rightarrow> nat \<Rightarrow> (wparameters,ecost) nrest" where
  "wparameters TY info d = (case info of (N,z,w,L,b,e,t,cutoff) \<Rightarrow> doN {
    ASSERT (32 < max_snat LENGTH('l) \<and> (32::nat) \<noteq> 0);
    D \<leftarrow> SPECc2 ''udiv'' (div) d 32;
    cD \<leftarrow> wcd TY D;
    (local,_,hg) \<leftarrow> wseparate_grids TY b D;
    grids \<leftarrow> wnested_grids TY b L e D;
    RETURN (d,D,cD,local,hg,grids) })"

definition wlimits :: "'l::len2 itself \<Rightarrow> wscale_info \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wlimits TY info = (case info of (N,z,w,L,b,e,t,cutoff) \<Rightarrow> doN {
    ASSERT (8 < max_snat LENGTH('l) \<and> 8*t < max_snat LENGTH('l));
    depth \<leftarrow> SPECc2 ''mul'' (*) 8 t;
    limit \<leftarrow> wpub_pow2 TY t;
    RETURN (depth,limit) })"

sepref_register "wparameters TYPE('l::len2)" "wlimits TYPE('l::len2)"

sepref_def wparameters_impl is "uncurry (PR_CONST (wparameters TYPE('l::len2)))"
  :: "(scale_info_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a parameters_assn TYPE('l)"
  unfolding PR_CONST_def wparameters_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wlimits_impl is "PR_CONST (wlimits TYPE('l::len2))"
  :: "(scale_info_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l)"
  unfolding PR_CONST_def wlimits_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

context nested_word_ram
begin

abbreviation "scale_data cutoff \<equiv> (N,vq_sentinel N,bits N,L,b,Gr.en,Gr.tn,cutoff)"
abbreviation "parameter_data \<equiv> (d,D,int (2*D),(small_grid,heavy_grid),wide_heavy_grid,Gr.nested_words D)"
abbreviation "sufficient_grid Ty \<equiv> 1736*Gr.L*Gr.G0 < max_snat (len_of Ty)"

lemma parameters_bound:
  assumes exact: "D = d div 32" and room: "sufficient_grid TYPE('l)"
  shows "wparameters TYPE('l) (scale_data cutoff) d \<le> grid_cost parameter_data 61"
proof -
  have f: "32 < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)" using wide_room by arith+
  have m: "2*D < max_snat LENGTH('l)" using wide_room bounds(1)[unfolded bconst_def] by linarith
  note cd = wcd_simr[OF f(2) m setup_parts(8), unfolded simr_def tick_simps]
  have eq: "(61::nat) = 1+(1+(39+(20+0)))" by simp
  show ?thesis unfolding wparameters_def prod.case
    apply (subst eq, rule spec_assertK, use f in simp)
    apply (rule spec_bindK[OF grid_div], hypsubst, unfold exact[symmetric])
    apply (rule spec_bindK[OF cd], hypsubst)
    apply (rule spec_bindK[OF Gr.wseparate_grids_spec[OF room]], hypsubst, simp only: prod.case)
    apply (simp only: L_band)
    apply (rule spec_bindK[OF Gr.wnested_grids_spec[OF room]], hypsubst)
    by (rule spec_retK, rule refl)
qed

lemma stopping_limits:
  assumes X: "X \<subseteq> V" and on: "enabled X"
  shows "wlimits TYPE('l) (scale_data cutoff) \<le> grid_cost (run_depth Gr.tn,2^Gr.tn) 2"
proof -
  have e: "Suc j \<le> (2::nat)^j" for j by (induction j, simp, subst power_Suc, linarith)
  have le: "Gr.tn \<le> G.vol X" using e[of "2*Gr.tn"] on by linarith
  have t: "2^Gr.tn < max_snat LENGTH('l)"
  proof -
    have a: "(2::nat)^Gr.tn \<le> 2^(2*Gr.tn)" by (rule power_increasing) simp_all
    then show ?thesis using wide_space(4)[OF X] on by linarith
  qed
  have f: "8 < max_snat LENGTH('l) \<and> 8*Gr.tn < max_snat LENGTH('l)"
    using wide_room wide_space(3)[OF X] le by arith
  show ?thesis unfolding wlimits_def prod.case
    apply (rule spec_assertK[OF f], rule spec_moreK)
     apply (rule spec_bindK[OF grid_mul], hypsubst)
     apply (rule spec_bindK[OF wbatch_power[OF t]], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

end

text \<open>A field with graph-size storage is transferred into a configuration and
  returned afterwards. The per-region parameters consist entirely of words.\<close>

type_synonym wlocal_input = "int list \<times> nat list \<times> nat list \<times> vrow \<times> vrow"
type_synonym wbatch_input = "nat list \<times> nat list \<times> int list \<times> nat list \<times> nat list \<times> nat list"
abbreviation "local_input_assn TY \<equiv> wgs_int TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a
    vrow_assn TY \<times>\<^sub>a vrow_assn TY"
abbreviation "batch_input_assn TY \<equiv> wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wgs_int TY \<times>\<^sub>a
    wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY"

definition winto_seek :: "'l::len2 itself \<Rightarrow> wscale_info \<Rightarrow> wparameters \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wlocal_input \<Rightarrow> (seek_config,ecost) nrest" where
  "winto_seek TY info pars M fuel A = (case info of (N,z,w,L,b,e,t,cutoff) \<Rightarrow>
     case pars of (d,D,cD,(small,heavy),hg,nest) \<Rightarrow>
     case A of (cst,ms,bt,row1,row2) \<Rightarrow>
       RETURN ((N,D,small,(z,w,cst,ms,bt,L,D,cD,small),row1,row2,heavy,d),M,fuel))"

definition wout_seek :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> (wlocal_input,ecost) nrest" where
  "wout_seek TY cfg = (case cfg of ((_,_,_,(_,_,cst,ms,bt,_,_,_,_),row1,row2,_,_),_,_) \<Rightarrow>
     RETURN (cst,ms,bt,row1,row2))"

definition winto_drive :: "'l::len2 itself \<Rightarrow> wscale_info \<Rightarrow> wparameters \<Rightarrow> nat \<Rightarrow>
   (nat \<times> nat) \<Rightarrow> wbatch_input \<Rightarrow> (wdrive_cfg,ecost) nrest" where
  "winto_drive TY info pars M limits A = (case info of (N,z,w,L,b,e,t,cutoff) \<Rightarrow>
     case pars of (d,D,cD,local,hg,(go,jo,den,outer),(gi,ji,dd,inner)) \<Rightarrow>
     case limits of (depth,fuel) \<Rightarrow> case A of (e1,e2,cs,ma,bt,ms) \<Rightarrow>
       RETURN (depth,((z,w,e1,e2,cs,ma,bt,(D,M,L,go,jo,den),N,outer,inner),
         (N,ms,t,M,fuel),D,d,hg),(d,D,(go,jo,den,outer),(gi,ji,dd,inner))))"

definition wout_drive :: "'l::len2 itself \<Rightarrow> wdrive_cfg \<Rightarrow> (wbatch_input,ecost) nrest" where
  "wout_drive TY cfg = (case cfg of (_,
      ((_,_,e1,e2,cs,ma,bt,_,_,_,_),(_,ms,_,_,_),_,_,_),_) \<Rightarrow> RETURN (e1,e2,cs,ma,bt,ms))"

sepref_register "winto_seek TYPE('l::len2)" "wout_seek TYPE('l::len2)"
  "winto_drive TYPE('l::len2)" "wout_drive TYPE('l::len2)"

sepref_def winto_seek_impl is "uncurry4 (PR_CONST (winto_seek TYPE('l::len2)))"
  :: "(scale_info_assn TYPE('l))\<^sup>k *\<^sub>a (parameters_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (local_input_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a seek_config_assn TYPE('l)"
  unfolding PR_CONST_def winto_seek_def by sepref_solver

sepref_def wout_seek_impl is "PR_CONST (wout_seek TYPE('l::len2))"
  :: "(seek_config_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a local_input_assn TYPE('l)"
  unfolding PR_CONST_def wout_seek_def by sepref_solver

sepref_def winto_drive_impl is "uncurry4 (PR_CONST (winto_drive TYPE('l::len2)))"
  :: "(scale_info_assn TYPE('l))\<^sup>k *\<^sub>a (parameters_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l))\<^sup>k *\<^sub>a (batch_input_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a drive_cfg_assn TYPE('l)"
  unfolding PR_CONST_def winto_drive_def by sepref_solver

sepref_def wout_drive_impl is "PR_CONST (wout_drive TYPE('l::len2))"
  :: "(drive_cfg_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a batch_input_assn TYPE('l)"
  unfolding PR_CONST_def wout_drive_def by sepref_solver

context nested_word_ram
begin

abbreviation "local_input \<equiv> (cst,mass,btab,side_row True,side_row False)"
abbreviation "batch_input \<equiv> (eid_ext True,eid_ext False,cst@[0],mass@[0,0],btab,mass)"

lemma seek_inputs:
  "winto_seek TYPE('l) (scale_data cutoff) parameter_data M fuel local_input =
      RETURNT (seek_cfg M fuel)"
  "wout_seek TYPE('l) (seek_cfg M fuel) = RETURNT local_input"
  by (simp_all only: winto_seek_def wout_seek_def prod.case)

lemma drive_inputs:
  "winto_drive TYPE('l) (scale_data cutoff) parameter_data (G.vol X) (run_depth Gr.tn,2^Gr.tn) batch_input =
      RETURNT (drive_cfg X)"
  "wout_drive TYPE('l) (drive_cfg X) = RETURNT batch_input"
  unfolding cut_width_eq by (simp_all only: winto_drive_def wout_drive_def prod.case L_band if_True if_False)

end

end
