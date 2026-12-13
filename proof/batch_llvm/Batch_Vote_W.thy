section \<open>Deciding a trial from two completed-block reports\<close>
theory Batch_Vote_W
  imports Batch_Install_W "Mikan_Batch_RAM.Batch_Doubling"
begin

type_synonym wvote = "bool \<times> bool \<times> bool"

definition vote_abs :: "wvote \<Rightarrow> bool option option" where
  "vote_abs r = (case r of (retry,both,out) \<Rightarrow> if retry then None else Some (if both then None else Some out))"

definition wbatch_vote :: "wbatch_answer \<Rightarrow> wbatch_answer \<Rightarrow> (wvote,ecost) nrest" where
  "wbatch_vote x y = (case x of (cx,hx,k,i,p) \<Rightarrow> case y of (cy,hy,l,j,q) \<Rightarrow> doN {
     ax \<leftarrow> SPECc2 ''or'' (\<or>) cx hx;
     ay \<leftarrow> SPECc2 ''or'' (\<or>) cy hy;
     both \<leftarrow> SPECc2 ''and'' (\<and>) ax ay;
     more \<leftarrow> SPECc2 ''or'' (\<or>) cx cy;
     retry \<leftarrow> SPECc2 ''and'' (\<and>) both more;
     cheaper \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) p q;
     prefer \<leftarrow> SPECc2 ''or'' (\<or>) ay cheaper;
     light \<leftarrow> SPECc1 ''add'' Not ax;
     out \<leftarrow> SPECc2 ''and'' (\<and>) light prefer;
     RETURN (retry,both,out) })"

abbreviation "vote_assn \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"

sepref_register wbatch_vote

sepref_def wbatch_vote_impl is "uncurry wbatch_vote"
  :: "(wbatch_answer_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wbatch_answer_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a vote_assn"
  unfolding wbatch_vote_def by sepref

definition Kvote :: "(char list,nat) acost" where
  "Kvote = cost ''or'' 1 + cost ''and'' 1 + cost ''icmp_sle'' 1 + cost ''add'' 1"

lemma wfR2_Kvote: "wfR2 Kvote" unfolding Kvote_def by simp

lemma vote_logic:
  "vote_abs (((cx \<or> hx) \<and> (cy \<or> hy)) \<and> (cx \<or> cy),
     (cx \<or> hx) \<and> (cy \<or> hy), \<not>(cx \<or> hx) \<and> ((cy \<or> hy) \<or> p \<le> q)) =
    batch_vote (batch_rank_abs (cx,hx,k,i,p)) (batch_rank_abs (cy,hy,l,j,q))"
  by (cases cx; cases cy; cases hx; cases hy; simp add: vote_abs_def batch_rank_abs_def)

lemma wbatch_vote_spec:
  "wbatch_vote x y \<le> SPECT (emb (\<lambda>r. vote_abs r = batch_vote (batch_rank_abs x) (batch_rank_abs y))
       (lift_acost (9 *m Kvote)))"
proof -
  have K: "cost ''or'' 1 \<le> Kvote" "cost ''and'' 1 \<le> Kvote" "cost ''icmp_sle'' 1 \<le> Kvote" "cost ''add'' 1 \<le> Kvote"
    unfolding Kvote_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have neg: "SPECc1 ''add'' Not v \<le> SPECT (emb (\<lambda>x. x = (\<not>v)) (lift_acost (1 *m Kvote)))" for v
    by (rule spec_oneK[OF _ K(4)]) (auto simp: SPECc1_def le_fun_def emb'_def lift_acost_cost one_enat_def)
  have time: "(9::nat) = 1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))" by simp
  obtain cx hx k i p where x: "x = (cx,hx,k,i,p)" by (cases x) auto
  obtain cy hy l j q where y: "y = (cy,hy,l,j,q)" by (cases y) auto
  show ?thesis unfolding x y time wbatch_vote_def prod.case
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
    apply (rule spec_bindK[OF neg], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
    by (rule spec_retK, rule vote_logic)
qed

lemmas wbatch_vote_llvm = llvm_costed_refinement[OF wbatch_vote_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbatch_vote_spec]

end
