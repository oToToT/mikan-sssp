section \<open>Reusing the timed trial with a clean workspace\<close>
theory Batch_Test_W
  imports Batch_Test
begin

definition wbatch_test :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wb_workspace
     \<Rightarrow> (nat \<times> int list \<times> nat \<times> wb_workspace,ecost) nrest" where
  "wbatch_test TY vs n incoming W = (case W of ((gr,rgr,tb,sc,defs),xw,mb,ix,mm,sq) \<Rightarrow> doN {
     (tag,ls,d,_,mb,ix) \<leftarrow> wbhead TY gr vs n incoming mb ix;
     RETURN (tag,ls,d,((gr,rgr,tb,sc,defs),xw,mb,ix,mm,sq)) })"

sepref_register "wbatch_test TYPE('l::len2)"

sepref_def wbatch_test_impl is "uncurry3 (PR_CONST (wbatch_test TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wb_workspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a mlab_assn TYPE('l)
      \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wb_workspace_assn TYPE('l)"
  unfolding PR_CONST_def wbatch_test_def by sepref_solver

context band_word_ram
begin

lemma merge_view:
  assumes mem: "merge_memory K cfg B p m"
  obtains work mm sq where "m = (cfg,work,blank_marks,blank_indices,mm,sq)"
proof -
  obtain W where w: "bws_ok W" "wbws_rel K cfg W m" using mem unfolding merge_memory_def by blast
  obtain ua wa pa qa bk ws mb ix mm sq where wd: "W = ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    by (cases W) auto
  obtain wm where md: "m = (cfg,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)"
    using wbws_view[OF w(2)[unfolded wd]] by blast
  have b: "mb = blank_marks" "ix = blank_indices" using w(1) wd by (simp_all add: bws_ok_def)
  show thesis by (rule that[OF md[unfolded b]])
qed

theorem batch_test:
  assumes vs: "sorted_wrt (<) vs" "set vs \<subseteq> V" and active: "batch_enabled (set vs)"
    and mem: "merge_memory RK.K wb_config_of B p m"
    and fit: "2*N \<le> B" "length (to True) \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
      "64 < max_snat LENGTH('l)" "mag cst \<le> B"
  shows "wbatch_test TYPE('l) vs (length vs) incoming m \<le>
    SPECT (emb (\<lambda>(tag,ls,d,m'). test_result (Suc f) vs incoming tag ls d \<and> m'=m)
      (lift_acost (test_ticks vs *m Kbhead)))"
proof -
  have ne: "vs \<noteq> []" using active by (auto simp: batch_enabled_def)
  have dis: "distinct vs" using vs(1) by (simp add: strict_sorted_iff)
  have sub: "set vs \<subseteq> {..<N}" using vs(2) by simp
  have n: "length vs \<le> N" using card_mono[OF _ sub] distinct_card[OF dis] by simp
  have blank: "length blank_marks=N" "\<forall>v<N. \<not>blank_marks!v" "length blank_indices=N" by simp_all
  have wd: "N < max_snat LENGTH('l)" "2 * length (to True) + 1 < max_snat LENGTH('l)"
      "64 < max_snat LENGTH('l)" "2 * length vs + mag cst < max_snat LENGTH('l)"
      "4 * length vs < max_snat LENGTH('l)" using n fit by linarith+
  obtain work mm sq where m: "m=(wb_config_of,work,blank_marks,blank_indices,mm,sq)" by (rule merge_view[OF mem])
  note S = Bs.rows.wbhead_simr[OF dis sub blank wd, where inc=incoming, unfolded simr_def]
  note time = trial_head_value(2)[OF vs ne, where incoming=incoming]
  show ?thesis
    unfolding m wbatch_test_def wb_config_of_def Let_def prod.case
    apply (rule spec_moreK[OF spec_bindK[OF spec_moreK[OF S time], where b=0]])
    apply (simp only: split_paired_all prod.case)
    subgoal for tag ls d legacy_d mb ix
      apply (rule spec_retK)
      using trial_head_result[OF vs ne active, where f=f and tag=tag and ls=ls and d=d and legacy_d=legacy_d
          and mb=mb and ix=ix and incoming=incoming] by (simp only: prod.case; blast)
    by simp
qed

lemmas batch_test_llvm = llvm_costed_refinement[OF
    wbatch_test_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] batch_test]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.batch_test_llvm
    band_word_ram.trial_head_value band_word_ram.trial_head_result wfR2_Kbhead})
  then () else error "Oracle in batch trial passes"
\<close>
end
