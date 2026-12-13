section \<open>Executing both rounds of a merge after the children return\<close>
theory Merge_Finish_W
  imports Merge_Rows
begin

context band_word_ram
begin

definition merge_memory where
  "merge_memory K cfg B p m \<longleftrightarrow>
     (\<exists>W. bws_ok W \<and> bm B W \<and> bep W \<le> p \<and> wbws_rel K cfg W m)"

definition merge_result where
  "merge_result K cfg B p res y \<longleftrightarrow> (case y of (ok,ls,m) \<Rightarrow>
    mround_result (ok,ls) = res \<and> (if ok then merge_memory K cfg B p m else wbws_fail cfg m))"

lemma merge_memory_mono:
  "merge_memory K cfg B p m \<Longrightarrow> p \<le> q \<Longrightarrow> merge_memory K cfg B q m"
  unfolding merge_memory_def by (meson order_trans)

lemma finish_post:
  assumes a: "wb_exec_rel K cfg y (res,W)"
    and w: "bws_ok W" "bm B W" "bep W \<le> p"
  shows "merge_result K cfg B p res y"
proof -
  obtain ok ls m where y: "y=(ok,ls,m)" by (cases y rule: prod_cases3) blast
  show ?thesis using a w unfolding y merge_result_def wb_exec_rel_def merge_memory_def prod.case
    by (cases ok) (simp only: if_True if_False; blast)+
qed

abbreviation "node_answer S tree \<equiv> execute_band sorted_list_of_set Bs.rows.combine S tree"

lemma child_answers_ready:
  assumes nd: "nsorted (RNode Ps ks t bi os v bo)"
    and ans: "\<forall>(X,e)\<in>set (kid_sets ks).
          region_answer edges c X (sorted_list_of_set X) (S X e)"
  shows "\<And>vs e. (vs,e) \<in> set ks \<Longrightarrow> region_answer edges c (set vs) vs (S (set vs) e)"
    "NegCycle \<notin> set (kid_answers S ks) \<Longrightarrow> \<forall>i<length ks. \<exists>ys.
       kid_answers S ks ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
proof -
  show sub: "region_answer edges c (set vs) vs (S (set vs) e)" if hit: "(vs,e) \<in> set ks" for vs e
  proof -
    have inA: "(set vs,e) \<in> set (kid_sets ks)" using imageI[OF hit, of "\<lambda>(vs,e). (set vs,e)"] by simp
    have s: "sorted_wrt (<) vs" using nd hit by (force simp: nsorted_def)
    show ?thesis using bspec[OF ans inA] by (simp only: prod.case sorted_set_eq[OF s])
  qed
  assume ok: "NegCycle \<notin> set (kid_answers S ks)"
  show "\<forall>i<length ks. \<exists>ys. kid_answers S ks ! i = Return ys \<and>
      valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
  proof (intro allI impI)
    fix i assume i: "i < length ks"
    have m: "(fst (ks ! i),snd (ks ! i)) \<in> set ks" using i by simp
    have len: "i < length (kid_answers S ks)" using i by (simp add: kid_answers_def)
    have ne: "kid_answers S ks ! i \<noteq> NegCycle" using ok nth_mem[OF len] by metis
    have ans': "region_answer edges c (set (fst (ks ! i))) (fst (ks ! i)) (kid_answers S ks ! i)"
      using i sub[OF m] by (simp add: kid_answers_def)
    show "\<exists>ys. kid_answers S ks ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
      using ans' ne by (cases "kid_answers S ks ! i") (simp_all add: region_answer_def)
  qed
qed

lemma merge_finish_ready:
  assumes nd: "nsorted (RNode Ps ks t bi os v bo)"
    and law: "band_lawful edges c d (nabs (RNode Ps ks t bi os v bo))" and dom: "set Ps \<subseteq> V"
    and ans: "\<forall>(X,e)\<in>set (kid_sets ks).
          region_answer edges c X (sorted_list_of_set X) (S X e)"
    and ok: "NegCycle \<notin> set (kid_answers S ks)" and W: "bws_ok W"
  defines "tree \<equiv> nabs (RNode Ps ks t bi os v bo)"
    and "r0 \<equiv> rinner Ps ks bi os bo (kid_answers S ks) W"
  shows "fst (tval r0) = node_answer S tree" "bws_ok (snd (tval r0))" "ttime r0 \<le> merge_ticks tree"
proof -
  have kids: "fst (tval (answer_at S vs e w0)) = S (set vs) e \<and>
    bws_ok (snd (tval (answer_at S vs e w0))) \<and> ttime (answer_at S vs e w0) \<le> 0"
    if "(vs,e) \<in> set ks" "bws_ok w0" for vs e w0 using that by simp
  note A = rexec_spec[where solve="answer_at S" and F="\<lambda>_ _. 0" and S=S,
    OF nd law dom kids child_answers_ready(1)[where S=S, OF nd ans] W]
  show "fst (tval r0) = node_answer S tree" "bws_ok (snd (tval r0))"
    using A(1,2) unfolding r0_def tree_def rexec_counted_split(1) lookup_answers
    by (simp_all add: ok)
  have n: "sum_list (map (\<lambda>(x,y). (0::nat) + 1) ks) = length ks" by (induction ks) auto
  have t: "ttime r0 \<le> ttime (rexec (answer_at S) (RNode Ps ks t bi os v bo) W)"
    unfolding r0_def rexec_counted_split(2) lookup_answers by (simp add: ok)
  show "ttime r0 \<le> merge_ticks tree"
    unfolding tree_def by (rule order_trans[OF t order_trans[OF A(3)[unfolded n] merge_rows(5)[OF nd law dom]]])
qed


lemma kid_answer_negative:
  assumes n: "NegCycle \<in> set (kid_answers S ks)"
  shows "node_answer S (nabs (RNode Ps ks t bi os v bo)) = NegCycle"
proof -
  have nh: "NegCycle \<in> set (map (\<lambda>(xs,e). S (set xs) e) ks)"
    using n by (simp add: kid_answers_def case_prod_unfold)
  show ?thesis by (simp only: nabs_def rnode.case execute_band.simps Let_def
       map_ks_done none_done nh if_True)
qed

lemma merge_finish:
  assumes nd: "nsorted (RNode Ps ks t bi os v bo)"
    and law: "band_lawful edges c d (nabs (RNode Ps ks t bi os v bo))" and dom: "set Ps \<subseteq> V"
    and ans: "\<forall>(X,e)\<in>set (kid_sets ks).
          region_answer edges c X (sorted_list_of_set X) (S X e)"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
      "length os < max_snat LENGTH('l)"
    and res: "if ok then NegCycle \<notin> set (kid_answers S ks) \<and>
            cs = cp_children_of (wbsk_children ks (kid_answers S ks)) \<and> merge_memory K cfg B p m
        else NegCycle \<in> set (kid_answers S ks) \<and> cs = [] \<and> wbws_fail cfg m"
  defines "tree \<equiv> nabs (RNode Ps ks t bi os v bo)"
  assumes budget: "p + 16 * merge_ticks tree + mag cst + 5 * N + 4 \<le> B"
  shows "wbex_finish TYPE('l) Ps (length Ps) (length ks,length os,bi,bo)
           (ok,cs,wb_outer_raw os) m \<le>
       SPECT (emb (merge_result K cfg B p (node_answer S tree))
          (lift_acost ((4 * merge_ticks tree) *m Kbfinish)))"
proof (cases ok)
  case True
  have n: "NegCycle \<notin> set (kid_answers S ks)"
    and cs: "cs = cp_children_of (wbsk_children ks (kid_answers S ks))"
    and R: "merge_memory K cfg B p m" using res True by simp_all
  obtain W where W: "bws_ok W" "bm B W" "bep W \<le> p" "wbws_rel K cfg W m"
    using R unfolding merge_memory_def by blast
  let ?r = "rinner Ps ks bi os bo (kid_answers S ks) W"
  note facts = merge_rows[OF nd law dom]
  note ready = merge_finish_ready[where S=S, OF nd law dom ans n W(1), folded tree_def]
  have tok: "tok B W (ttime ?r)" using W(3) ready(3) budget by linarith
  have len: "length (kid_answers S ks) = length ks" by (simp add: kid_answers_def)
  note valid = child_answers_ready(2)[where S=S, OF nd ans n]
  note mag = rinner_mag[where bi=bi and bo=bo, OF facts(1-4) len valid W(1,2) fit(1) tok]
  have ep: "bep (snd (tval ?r)) \<le> p" by (simp only: mag(4) W(3))
  note cost = mult_le_mono2[OF ready(3), of 4]
  note F = wbex_finish_good[where bi=bi and bo=bo, OF cfg facts(1-4) len valid W(1,4) fit tok]
  show ?thesis
    apply (simp only: True cs)
    apply (rule spec_postK[OF spec_moreK[OF F cost]])
    apply (rule finish_post[OF _ ready(2) mag(3) ep])
    by (simp only: prod.collapse flip: ready(1))
next
  case False
  have n: "NegCycle \<in> set (kid_answers S ks)" and cs: "cs = []" and R: "wbws_fail cfg m"
    using res False by simp_all
  have neg: "node_answer S tree = NegCycle" unfolding tree_def by (rule kid_answer_negative[OF n])
  have cost: "length os + 3 \<le> 4 * merge_ticks tree" using merge_rows(7)[OF nd law dom]
    unfolding tree_def by linarith
  note F = wbex_finish_bad_exact[where K=K and W=undefined and Ps=Ps and np="length Ps"
    and nk="length ks" and bi=bi and bo=bo, OF R fit(4)]
  show ?thesis
    apply (simp only: False cs neg)
    apply (rule spec_postK[OF spec_moreK[OF F cost]])
    by (auto simp only: split_paired_all wb_exec_rel_def merge_result_def prod.case mround_result_def split: if_splits)
qed

end
end
