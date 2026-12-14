section \<open>Ball search with the array-backed queue\<close>
theory Veb_Budget_W
  imports Veb_Queue_W Veb_Search
begin

abbreviation "wvx_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a wgs_nat T \<times>\<^sub>a aq_assn T"
abbreviation "wvs_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a wgs_nat T \<times>\<^sub>a aq_assn T
     \<times>\<^sub>a bkt_assn T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' T"
abbreviation "wvr_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a wgs_nat T \<times>\<^sub>a aq_assn T
     \<times>\<^sub>a bkt_assn T \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' T"

definition wvsrelax where
  "wvsrelax T z w = vsrelax T (waqguard T) (waqpush T z w)"

sepref_register "wvsrelax TYPE('l::len2)"
sepref_def wvsrelax_impl is "uncurry10 (PR_CONST (wvsrelax TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wvx_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wvx_assn TYPE('l)"
  unfolding PR_CONST_def wvsrelax_def vsrelax_def
  by sepref_solver

definition wvsstep where
  "wvsstep T z w = vsstep T (waqguard T) (waqpush T z w) (waqpop T z w)"

sepref_register "wvsstep TYPE('l::len2)"
sepref_def wvsstep_impl is "uncurry10 (PR_CONST (wvsstep TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wvs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wvs_assn TYPE('l)"
  unfolding PR_CONST_def wvsstep_def vsstep_def vsprocess_def vssettle_def wfor_def
  apply (fold wvsrelax_def)
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wvslive where
  "wvslive T z w = vslive (waqlive T z w)"

sepref_register "wvslive TYPE('l::len2)"
sepref_def wvslive_impl is "uncurry2 (PR_CONST (wvslive TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wvs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wvslive_def vslive_def
  by sepref_solver

definition wvsball where
  "wvsball T z w = vsball T (waqguard T) (waqpush T z w) (waqpop T z w) (waqlive T z w) (waqclear T z w)"

sepref_register "wvsball TYPE('l::len2)"
sepref_def wvsball_impl is "uncurry14 (PR_CONST (wvsball TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (array_assn (sint_assn' TYPE('l)))\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d *\<^sub>a (aq_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wvr_assn TYPE('l)"
  unfolding PR_CONST_def wvsball_def vsball_def
  apply (fold wvslive_def wvsstep_def)
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref_solver

subsection \<open>The budget of a concrete ball search\<close>

lemma aligned_search_price: "vsprice aqtime B \<le> 481*(B+1)"
  by (rule order_trans[OF vsprice_bound mult_le_mono1]) simp

lemma veb_credits: "Sum_any (the_acost Kveb) = 16"
  unfolding Kveb_def
  by (simp only: sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

lemma aligned_search_credits: "Sum_any (the_acost (Kvs Kveb)) = 437"
  unfolding Kvs_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost
        wfR2_costmult wfR2_Kveb veb_credits; simp)

lemma aligned_search_total:
  "Sum_any (the_acost ((481 * (B+1)) *m Kvs Kveb)) = 210197 * (B+1)"
  by (simp only: sum_credits_mult wfR2_Kvs wfR2_Kveb aligned_search_credits; simp add: mult.commute mult.left_commute mult.assoc)

context bsearch
begin

definition vball_post :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aqueue vsr \<Rightarrow> bool" where
  "vball_post z w C B s \<longleftrightarrow> (case s of (lab,seen,q,pts,stop,ik) \<Rightarrow>
     length lab=N \<and> length seen=N \<and> (\<forall>v<N. seen!v \<le> t) \<and>
     ball_post B (map hrec pts) (if stop then Some (int ik) else None) \<and>
     (stop \<longrightarrow> B < layer_volume (int ik)) \<and> aqrep z w C q {#} 0)"

theorem wvsball_spec:
  assumes degrees: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
    and active: "length ua = N" "\<forall>v<N. ok v \<longleftrightarrow> ua!v" and sizes: "length mass = N"
    and fit: "2*N+1 < max_snat LENGTH('l::len2)" "nat cap + mag cst < max_snat LENGTH('l)"
      "vqfits TYPE('l) z C"
    and keys: "nat cap < 2^w"
    and space: "length to < C"
    and len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen!v < t"
    and empty: "aqrep z w C q {#} 0"
  shows "wvsball TYPE('l) z w st to eid cst ua mass cap t c B lab seen q
    \<le> vspec Kveb (vball_post z w C B) (481*(B+1))"
proof -
  have edges: "length to < max_snat LENGTH('l)" using space fit(3) by arith
  have z: "z=2^w" using empty by (cases q) (simp add: aqrep_def)
  have key: "nat cap < z" using z keys by simp
  interpret V: vsearch N st to eid cst ok mass c cap t "TYPE('l)" ua C aqtime Kveb
    "aqrep z w C" "\<lambda>q. fst (snd q)" "waqguard TYPE('l)"
    "waqpush TYPE('l) z w" "waqpop TYPE('l) z w" "waqlive TYPE('l) z w"
    "waqclear TYPE('l) z w"
    apply unfold_locales
                 apply (rule degrees, assumption)
                apply (rule active(1))
               apply (rule active(2))
              apply (rule sizes)
             apply (rule fit(1))
            apply (rule edges)
           apply (rule fit(2))
          apply (rule wfR2_Kveb)
         subgoal for q by (cases q) (simp add: aqrep_def)
        subgoal premises P for q M u e lab seen a
        proof -
          have table: "fst q = map grain [0..<2*z]" using P(1) by (cases q) (simp add: aqrep_def)
          show ?thesis unfolding Let_def by (rule waqguard_spec[OF P(2) active P(3-5) key fit(3) table])
        qed
       apply (rule waqpush_spec[OF _ fit(3)], assumption, use keys in arith, assumption+)
      apply (rule spec_moreK[OF waqpop_cost[OF _ fit(3)]], assumption+, simp)
     apply (rule spec_moreK[OF waqlive_spec], assumption, simp)
    by (rule waqclear_spec[OF _ fit(3)], assumption)
  have eq: "V.vspost B = vball_post z w C B"
    by (rule ext, unfold V.vspost_def vball_post_def, simp only: conj_assoc)
  show ?thesis unfolding wvsball_def eq[symmetric]
    by (rule spec_moreK[OF V.vsball_spec[OF space len old empty] aligned_search_price])
qed

lemmas wvsball_llvm =
  llvm_costed_refinement[OF wvsball_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvsball_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms bsearch.wvsball_llvm aligned_search_total wfR2_Kvs wfR2_Kveb})
  then () else error "Unexpected oracle in the timed ball search"
\<close>

end
