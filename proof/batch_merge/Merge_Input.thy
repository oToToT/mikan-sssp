section \<open>Consuming a completed table\<close>
theory Merge_Input
  imports "Mikan_Batch_Credits.Pair_Total"
begin

abbreviation "kid_sets ks \<equiv> map (\<lambda>(vs,e). (set vs,e)) ks"
abbreviation "outer_sets os \<equiv> map (\<lambda>(q,vs). (q,set vs)) os"

lemma table_cases:
  assumes L: "sized_layout Ps tree x"
  obtains ks t bi os v bo where
    "x = (length ks,length os,map Some ks,t,bi,wb_outer_raw os,v,bo)"
    "nsorted (RNode Ps ks t bi os v bo)"
    "tree = nabs (RNode Ps ks t bi os v bo)"
proof -
  obtain cs t bi ds v bo where x: "x = (length cs,length ds,cs,t,bi,ds,v,bo)"
    and F: "wnode_full (cs,t,bi,ds,v,bo)" and S: "nsorted (wnab Ps (cs,t,bi,ds,v,bo))"
    and T: "nabs (wnab Ps (cs,t,bi,ds,v,bo)) = tree" by (rule layout_cases[OF L])
  obtain ks os where D: "wnab Ps (cs,t,bi,ds,v,bo) = RNode Ps ks t bi os v bo"
    by (simp add: wnab_def)
  have eq: "(cs,t,bi,ds,v,bo) = (map Some ks,t,bi,wb_outer_raw os,v,bo)"
    using wnab_full_recover[OF F D] by (simp add: wbout_tag_def case_prod_unfold)
  show thesis by (rule that[where ks=ks and t=t and bi=bi and os=os and v=v and bo=bo]) (use S T D eq x in simp_all)
qed

text \<open>For the logical list of answers we can use a read-only lookup.
  The real callbacks are charged separately. They own the workspace,
  may change it at each step, and may stop at the first failing child.\<close>

definition kid_answers where
  "kid_answers S ks = map (\<lambda>z. S (set (fst z)) (snd z)) ks"

definition kid_result where
  "kid_result Q F S ks y \<longleftrightarrow> (case y of (ok,cs,wm) \<Rightarrow>
    if ok then NegCycle \<notin> set (kid_answers S ks) \<and>
       cs = cp_children_of (band_word_ram.wbsk_children ks (kid_answers S ks)) \<and> Q (length ks) wm
    else NegCycle \<in> set (kid_answers S ks) \<and> cs = [] \<and> F wm)"

abbreviation "kid_post Q F S ks i \<equiv> \<lambda>(vs,ok,ls,w'). vs = fst (ks ! i) \<and>
   mround_result (ok,ls) = S (set (fst (ks ! i))) (snd (ks ! i)) \<and>
   (if ok then Q (Suc i) w' else F w')"

context band_word_ram
begin

abbreviation "answer_at S \<equiv> \<lambda>vs e (W::bws). tret (S (set vs) e,W)"

lemma lookup_answers:
  "tval (rsolve_kids (answer_at S) ks W) = (kid_answers S ks,W)"
  unfolding kid_answers_def by (induction ks) simp_all

lemma kid_table:
  assumes fit: "length ks < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (cost_at i)" and init: "Q 0 wm"
    and calls: "\<And>i m. i < length ks \<Longrightarrow> Q i m \<Longrightarrow>
        H (fst (ks ! i)) (length (fst (ks ! i))) (snd (ks ! i)) m \<le>
          SPECT (emb (kid_post Q F S ks i) (lift_acost (cost_at i)))"
  shows "wbsolve_kids TYPE('l) H (length ks) (wbsolve_rows ks) wm \<le>
    SPECT (emb (kid_result Q F S ks)
     (lift_acost (sum_list (map cost_at [0..<length ks]) + (8*length ks+5) *m Kbsolve)))"
proof -
  let ?Q = "\<lambda>i (_::bws). Q i"
  let ?F = "\<lambda>_::nat. F"
  have rec: "wbsk_weighted ?Q ?F (answer_at S) H cost_at ks undefined"
    by (intro allI impI) (simp only: tick_simps fst_conv; rule calls; assumption)
  show ?thesis
    apply (rule spec_postK[OF wbsolve_kids_weighted[where Q="?Q" and F="?F" and W=undefined and H=H and solve="answer_at S" and cost_at=cost_at and ks=ks, OF refl fit wf init rec]])
    by (auto simp only: split_paired_all wbsk_auth_result_def kid_result_def prod.case Let_def
          lookup_answers fst_conv split: if_splits)
qed

end

end
