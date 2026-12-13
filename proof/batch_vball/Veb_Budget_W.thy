section \<open>The budget of a concrete ball search\<close>
theory Veb_Budget_W
  imports Veb_Ball_W "Mikan_Batch_Vsearch.Veb_Search_W"
begin

lemma veb_search_price:
  fixes b :: nat
  assumes b: "0 < b"
  shows "vsprice (vqcost (8*b)) B \<le> 3722*b*(B+1)"
proof -
  obtain t where bt: "b = Suc t" by (cases b) (use b in auto)
  have r: "7 * vqcost (8*b) + 33 \<le> 3722 * b"
    by (simp add: vqcost_def bt algebra_simps)
  show ?thesis by (rule order_trans[OF vsprice_bound mult_le_mono1[OF r]])
qed

lemma veb_credits: "Sum_any (the_acost Kveb) = 15"
  unfolding Kveb_def
  by (simp only: sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)

lemma veb_search_credits: "Sum_any (the_acost (Kvs Kveb)) = 106"
  unfolding Kvs_def rg_cost_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_mult sum_credits_add sum_credits_single wfR2_add wfR2_cost
        wfR2_costmult wfR2_Kveb veb_credits; simp)

lemma veb_search_total:
  "Sum_any (the_acost ((3722 * b * (B+1)) *m Kvs Kveb)) = 394532 * b * (B+1)"
  by (simp only: sum_credits_mult wfR2_Kvs wfR2_Kveb veb_search_credits; simp add: mult.commute mult.left_commute mult.assoc)

context bsearch
begin

definition vball_post :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vqueue vsr \<Rightarrow> bool" where
  "vball_post z w C B s \<longleftrightarrow> (case s of (lab,seen,q,pts,stop,ik) \<Rightarrow>
     length lab=N \<and> length seen=N \<and> (\<forall>v<N. seen!v \<le> t) \<and>
     ball_post B (map hrec pts) (if stop then Some (int ik) else None) \<and>
     (stop \<longrightarrow> B < layer_volume (int ik)) \<and> vqrep z w C q {#} 0)"

theorem wvsball_spec:
  assumes degrees: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
    and active: "length ua = N" "\<forall>v<N. ok v \<longleftrightarrow> ua!v" and sizes: "length mass = N"
    and fit: "2*N+1 < max_snat LENGTH('l::len2)" "nat cap + mag cst < max_snat LENGTH('l)"
      "vqfits TYPE('l) z C"
    and keys: "nat cap < 2^w" and depth: "w \<le> 2^(8*b)" and b: "0 < b"
    and space: "length to < C"
    and len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen!v < t"
    and empty: "vqrep z w C q {#} 0"
  shows "wvsball TYPE('l) z w st to eid cst ua mass cap t c B lab seen q
    \<le> vspec Kveb (vball_post z w C B) (3722*b*(B+1))"
proof -
  have edges: "length to < max_snat LENGTH('l)" using space fit(3) by arith
  interpret V: vsearch N st to eid cst ok mass c cap t "TYPE('l)" ua C "vqcost (8*b)" Kveb
    "vqrep z w C" "wvqpush TYPE('l) z w" "wvqpop TYPE('l) z w" "wvqlive TYPE('l) z w"
    "wvqclear TYPE('l) z w"
    apply unfold_locales
               apply (rule degrees, assumption)
              apply (rule active(1))
             apply (rule active(2))
            apply (rule sizes)
           apply (rule fit(1))
          apply (rule edges)
         apply (rule fit(2))
        apply (rule wfR2_Kveb)
       apply (rule wvqpush_spec[OF _ fit(3) _ _ depth], assumption, use keys in arith, assumption)
      apply (rule wvqpop_spec[OF _ fit(3) _ depth], assumption+)
     apply (rule spec_moreK[OF wvqlive_spec[OF _ fit(3)]], assumption, simp add: vqcost_def)
    by (rule wvqclear_spec[OF _ fit(3) depth], assumption)
  have eq: "V.vspost B = vball_post z w C B"
    by (rule ext, unfold V.vspost_def vball_post_def, simp only: conj_assoc)
  show ?thesis unfolding wvsball_def eq[symmetric]
    by (rule spec_moreK[OF V.vsball_spec[OF space len old empty] veb_search_price[OF b]])
qed

lemmas wvsball_llvm =
  llvm_costed_refinement[OF wvsball_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wvsball_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms bsearch.wvsball_llvm veb_search_total wfR2_Kvs wfR2_Kveb})
  then () else error "Unexpected oracle in the timed ball search"
\<close>

end
