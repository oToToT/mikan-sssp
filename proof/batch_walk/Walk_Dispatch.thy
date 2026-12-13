section \<open>Paying for one recursive call\<close>
theory Walk_Dispatch
  imports Walk_Data
begin

definition wwalk_split :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wfrontier
    \<Rightarrow> seek_config \<Rightarrow> wrws \<Rightarrow> (wwalk_state,ecost) nrest" where
  "wwalk_split TY vs xs depth buff cfg W = doN {
     ASSERT (1 \<le> depth);
     k \<leftarrow> SPECc2 ''sub'' (-) depth 1;
     (nk,rows,W) \<leftarrow> wwalk_expand TY cfg vs xs W;
     ASSERT (nk+nk < max_snat LENGTH('l));
     total \<leftarrow> SPECc2 ''add'' (+) nk nk;
     ASSERT (1 \<le> total);
     no \<leftarrow> SPECc2 ''sub'' (-) total 1;
     wsplice_loop TY (wwalk TY) k no rows (buff,cfg,W) }"

lemma walk_dispatch:
  assumes fit: "2 < max_snat LENGTH('l::len2)"
    and test: "wseek_route TYPE('l) cfg vs e 2 \<le>
      SPECT (emb (\<lambda>r. r = (big,is_compact)) (lift_acost (a *m Kwalk)))"
    and leaf: "\<not> big \<or> depth=0 \<or> is_compact \<Longrightarrow>
      (doN { y \<leftarrow> wemit_leaf TYPE('l) vs e xs buff; RETURN (y,cfg,W) }) \<le>
        SPECT (emb Q (lift_acost (n *m Kwalk)))"
    and branch: "big \<Longrightarrow> depth \<noteq> 0 \<Longrightarrow> \<not>is_compact \<Longrightarrow>
      wwalk_split TYPE('l) vs xs depth buff cfg W \<le> SPECT (emb Q (lift_acost (n *m Kwalk)))"
  shows "wwalk TYPE('l) (vs,e,xs,depth,buff,cfg,W) \<le>
    SPECT (emb Q (lift_acost ((1 + (a + (1 + (1 + ((n + 1) + 1))))) *m Kwalk)))"
proof -
  let ?body = "wwalk_body TYPE('l) (wwalk TYPE('l)) (vs,e,xs,depth,buff,cfg,W)"
  let ?C = "(a + (1 + (1 + ((n + 1) + 1)))) *m Kwalk"
  have body: "?body \<le> SPECT (emb Q (lift_acost ?C))"
    unfolding wwalk_body_def prod.case
    apply (rule spec_assertK[OF fit])
    apply (rule spec_bindK[OF test], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF specc2_K[OF walk_parts(7)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF walk_parts(10)]], hypsubst)
    apply (rule mif_K[OF _ _ walk_parts(11)])
     apply (rule mif_K[OF _ _ walk_parts(11)])
      apply (rule leaf, blast)
     apply (rule branch[unfolded wwalk_split_def])
       apply assumption
      apply fastforce
     apply fastforce
    by (rule spec_moreK[OF leaf]) auto
  have price: "NREST.consume ?body (cost ''call'' 1) \<le>
      SPECT (emb Q (lift_acost (cost ''call'' 1 + ?C)))"
    unfolding lift_acost_propagate lift_acost_cost one_enat_def
    by (subst consume_emb[symmetric])
       (rule consume_mono_ecost[OF order_refl body[unfolded lift_acost_propagate lift_acost_cost one_enat_def]])
  show ?thesis
    by (subst wwalk_unfold, rule spec_weaken[OF price], subst costmult_add_left,
        rule acost_add_mono_nat[OF _ acost_le_refl]) (simp only: costmult_one walk_parts(12))
qed

end
