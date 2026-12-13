section \<open>Reading and releasing a completed division\<close>
theory Batch_Node_W
  imports Batch_Pairing
begin

definition wdispose_sized :: "'l::len2 itself \<Rightarrow> wsized_node \<Rightarrow> (unit,ecost) nrest" where
  "wdispose_sized TY x = (case x of (nk,no,ks,t,bi,os,v,bo) \<Rightarrow> doN {
     wrelease TY (\<lambda>(vs,e). vforget vs) 0 nk ks;
     wrelease TY (\<lambda>(tag,xs). vforget xs) 0 no os })"

sepref_register "wdispose_sized TYPE('l::len2)"

sepref_def wdispose_sized_impl is "PR_CONST (wdispose_sized TYPE('l::len2))"
  :: "(wsized_node_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wdispose_sized_def wrelease_def wrelease_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma release_filled:
  assumes free: "\<And>x. dispose x = RETURNT ()" and fill: "xs = map (Some \<circ> the) xs"
    and fit: "length xs < max_snat LENGTH('l::len2)"
  shows "wrelease TYPE('l) dispose 0 (length xs) xs \<le>
     SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length xs+1) *m Kouter_drop)))"
proof -
  have len: "length xs = 0 + length (map the xs)" by simp
  note hit = wrelease_spec[OF free len fit]
  show ?thesis using hit by (simp only: replicate_0 append_Nil length_map map_map flip: fill)
qed

lemma dispose_filled:
  assumes full: "wnode_full (ks,t,bi,os,v,bo)"
    and fit: "length ks < max_snat LENGTH('l::len2)" "length os < max_snat LENGTH('l)"
  shows "wdispose_sized TYPE('l) (length ks,length os,ks,t,bi,os,v,bo) \<le>
    SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length ks+1+(length os+1)) *m Kouter_drop)))"
  unfolding wdispose_sized_def prod.case
  apply (rule spec_bindK[OF release_filled[OF _ wnode_full_tables(1)[OF full] fit(1)]])
  apply (simp add: split_beta vforget_ret_flat)
  apply (rule release_filled[OF _ wnode_full_tables(2)[OF full] fit(2)])
  by (simp add: split_beta vforget_ret_flat)

definition wnode_stage :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wsized_node \<Rightarrow> wcollected \<Rightarrow> wauxiliary
    \<Rightarrow> (bool \<times> wsized_node \<times> wremoval,ecost) nrest" where
  "wnode_stage TY r lt e1 e2 cst read_mass bt params N g mass tau M A x y aux =
    (case x of (nk,no,ks,t,bi,os,v,bo) \<Rightarrow> doN {
       (ok,(ks,os),result) \<leftarrow> wstage TY r lt e1 e2 cst read_mass bt params N g mass tau M A nk (ks,os) y aux;
       RETURN (ok,(nk,no,ks,t,bi,os,v,bo),result) })"

sepref_register "wnode_stage TYPE('l::len2)"

sepref_def wnode_stage_impl is "uncurry16 (PR_CONST (wnode_stage TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (wauxiliary_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wremoval_assn TYPE('l)"
  unfolding PR_CONST_def wnode_stage_def by sepref_solver


definition sized_layout :: "nat list \<Rightarrow> band_node \<Rightarrow> wsized_node \<Rightarrow> bool" where
  "sized_layout Ps tree x \<longleftrightarrow> (case x of (nk,no,nd) \<Rightarrow>
    (nk,no) = wnode_cards nd \<and> wnode_full nd \<and> nsorted (wnab Ps nd) \<and> nabs (wnab Ps nd) = tree)"

lemma layout_cases:
  assumes "sized_layout Ps tree x"
  obtains ks t bi os v bo where "x = (length ks,length os,ks,t,bi,os,v,bo)"
    "wnode_full (ks,t,bi,os,v,bo)" "nsorted (wnab Ps (ks,t,bi,os,v,bo))"
    "nabs (wnab Ps (ks,t,bi,os,v,bo)) = tree"
proof -
  obtain nk no nd where x: "x = (nk,no,nd)" by (cases x) auto
  obtain ks t bi os v bo where nd: "nd = (ks,t,bi,os,v,bo)" by (rule split6)
  show thesis using assms unfolding x nd sized_layout_def wnode_cards_def prod.case
    by (intro that[of ks os t bi v bo]) (simp_all add: x nd)
qed

context band_ram
begin

abbreviation "at_division Ps X A x \<equiv> sized_layout Ps (residual_band_node X (2^e_pass) A) x"

theorem discard_division:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and node: "at_division Ps X A x" and fit: "8*G.vol A + 2 < max_snat LENGTH('l::len2)"
  shows "wdispose_sized TYPE('l) x \<le>
    SPECT (emb (\<lambda>r. r = ()) (lift_acost ((12*G.vol A+4) *m Kouter_drop)))"
proof -
  obtain ks t bi os v bo where x: "x = (length ks,length os,ks,t,bi,os,v,bo)"
    and full: "wnode_full (ks,t,bi,os,v,bo)" and sort: "nsorted (wnab Ps (ks,t,bi,os,v,bo))"
    and nd: "nabs (wnab Ps (ks,t,bi,os,v,bo)) = residual_band_node X (2^e_pass) A"
    by (rule layout_cases[OF node])
  note tbl = node_division_rows[OF subset_trans[OF A X] full sort nd]
  have nk: "length ks \<le> 4*G.vol A+1" using slot_count[OF X inv A tbl(2)] by simp
  note no = tbl(3)
  show ?thesis unfolding x by (rule spec_moreK[OF dispose_filled[OF full]]) (use fit nk no in arith)+
qed

abbreviation "node_stage_at TY X A \<equiv> wnode_stage TY r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
    (visit_params X) N (batch_w e_pass) mass (2^e_pass) (G.vol X) (G.vol A)"

abbreviation "after_pass X A \<equiv> pass_rest X e_pass A"

definition pass_result where
  "pass_result n X A old t m \<longleftrightarrow>
    stop_ok (after_pass X A) (pass_end X e_pass A) (snd (fst m)) \<and>
    (\<exists>ts. stored_history A (pass_cuts X e_pass A) ts (after_pass X A) \<and>
      length ts \<le> length (exact_targets X A) \<and> collected n (after_pass X A) (old@ts) (fst (fst m))) \<and>
    auxiliary_ok (t + 18*G.vol A) (snd m)"

lemma aux_weaken:
  assumes "auxiliary_ok t aux" "t \<le> t'"
  shows "auxiliary_ok t' aux"
  using assms unfolding auxiliary_ok_def case_prod_unfold by (meson order_trans)

lemma stage_result:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and post: "stage_ok rows n X A old t (ok,rows',m)"
  shows "ok = accepts X e_pass A" "rows' = rows" "pass_result n X A old t m"
proof -
  let ?i = "if ok then 0 else length (exact_targets X A)"
  let ?res = "batch_round X e_pass A"
  show "ok = accepts X e_pass A" "rows' = rows" using post unfolding stage_ok_def by simp_all
  have prog: "progress_ok n A old ?i ?res (fst m)"
    and aux: "auxiliary_ok (visit_clock A t ?i ?res) (snd m)"
    using post unfolding stage_ok_def removal_ok_def fst_conv snd_conv by blast+
  have le: "?i \<le> length (exact_targets X A)" by simp
  have clk: "visit_clock A t ?i ?res \<le> t + 18*G.vol A"
    using le target_list_size(2)[OF X inv A] spent_cap[of A ?res] by arith
  show "pass_result n X A old t m"
    unfolding pass_result_def using prog[unfolded progress_ok_def case_prod_unfold]
      aux_weaken[OF aux clk] le by (auto intro: order_trans)
qed

definition node_stage_ok where
  "node_stage_ok x n X A old t z \<longleftrightarrow>
    fst z = accepts X e_pass A \<and> fst (snd z) = x \<and> pass_result n X A old t (snd (snd z))"

theorem node_stage_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab" and node: "at_division Ps X A x"
    and space: "length old + length (exact_targets X A) \<le> n"
    and st: "collected n A old y" and aux: "auxiliary_ok t aux"
    and C: "bconst B" and clk: "t + 18*G.vol A \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "node_stage_at TYPE('l) X A x y aux \<le>
    SPECT (emb (node_stage_ok x n X A old t) (lift_acost (stage_limit A *m Kstage)))"
proof -
  obtain ks ti bi os v bo where x: "x = (length ks,length os,ks,ti,bi,os,v,bo)"
    and full: "wnode_full (ks,ti,bi,os,v,bo)" and sort: "nsorted (wnab Ps (ks,ti,bi,os,v,bo))"
    and nd: "nabs (wnab Ps (ks,ti,bi,os,v,bo)) = residual_band_node X (2^e_pass) A"
    by (rule layout_cases[OF node])
  note tab = node_division_rows[OF subset_trans[OF A X] full sort nd]
  note s = stage_credits[OF X inv A on b data tab(1,2) space st aux C clk fit, unfolded candidate_count]
  show ?thesis unfolding x wnode_stage_def prod.case
    apply (rule spec_bindK[where b=0, OF s, unfolded add_0_right])
    subgoal premises h for z
    proof -
      obtain ok rows m where z: "z = (ok,rows,m)" by (cases z) auto
      note res = stage_result[OF X inv A h[unfolded z]]
      show ?thesis unfolding z res(2) prod.case
        by (rule spec_retK) (simp only: node_stage_ok_def fst_conv snd_conv res simp_thms)
    qed
    done
qed

lemmas wnode_stage_llvm =
  llvm_costed_refinement[OF wnode_stage_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] node_stage_bound]
lemmas wdispose_sized_llvm =
  llvm_costed_refinement[OF wdispose_sized_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] discard_division]

end

end
