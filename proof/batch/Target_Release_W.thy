section \<open>Releasing discarded divisions and their target tables\<close>
theory Target_Release_W
  imports Batch_Pairing
begin

definition Kouter_drop :: "(char list,nat) acost" where
  "Kouter_drop = (mop_array_nth_cost + for_it_cost) + for_exit_cost"

lemma wfR2_Kouter_drop: "wfR2 Kouter_drop"
  unfolding Kouter_drop_def for_it_cost_def for_exit_cost_def by simp

definition wrelease_body where
  "wrelease_body dispose i xs = doN {
     (p,xs) \<leftarrow> mop_oarray_extract xs i;
     _ \<leftarrow> dispose p;
     RETURN xs }"

definition wrelease :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> (unit,ecost) nrest) \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> 'a option list \<Rightarrow> (unit,ecost) nrest" where
  "wrelease TY dispose lo hi xs = doN {
     ys \<leftarrow> wfor TY lo hi (wrelease_body dispose) xs;
     mop_oarray_free ys }"

lemma wrelease_body_spec:
  assumes free: "\<And>x. dispose x = RETURNT ()"
    and i: "i < length xs" "xs ! i \<noteq> None"
  shows "wrelease_body dispose i xs \<le> SPECT
    (emb (\<lambda>ys. ys = xs[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wrelease_body_def
  by (rule spec_bind[OF extract_spec[OF i], where C=0, simplified])
    (simp add: split_beta free ret_spec)

lemma wrelease_spec:
  assumes free: "\<And>x. dispose x = RETURNT ()" and top: "hi = lo + length xs" "hi < max_snat LENGTH('l::len2)"
  shows "wrelease TYPE('l) dispose lo hi (replicate lo None @ map Some xs) \<le>
     SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length xs+1) *m Kouter_drop)))"
proof -
  let ?rows = "replicate lo None @ map Some xs"
  let ?I = "\<lambda>j ys. ys = replicate j None @ drop j ?rows"
  have len: "length ?rows = hi" and le: "lo \<le> hi" using top by simp_all
  have L: "wfor TYPE('l) lo hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((sum_list (map (\<lambda>_. 1) [lo..<hi]) + 1) *m Kouter_drop)))"
  proof (rule wfor_nrule[OF le top(2), where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I lo ?rows" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m Kouter_drop"
      unfolding Kouter_drop_def costmult_one by (rule acost_le_add_right_trans[OF acost_le_refl])
    show "for_exit_cost \<le> Kouter_drop" unfolding Kouter_drop_def by (rule acost_le_add_left)
  next
    fix j ys assume j: "lo \<le> j" "j < hi" and ys: "?I j ys"
    have i: "j < length ?rows" using len j by simp
    have live: "?rows ! j \<noteq> None" using j top(1) by (simp add: nth_append)
    note E = rnone_step[OF i]
    have P: "j < length ys" "ys ! j \<noteq> None" using ys E i live by simp_all
    show "wrelease_body dispose j ys \<le> SPECT (emb (?I (Suc j)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wrelease_body_spec[OF free P]]) (simp only: ys E)
  qed
  have F: "set (replicate hi None @ drop hi ?rows) \<subseteq> {None}"
    by (simp add: top(1) set_replicate_conv_if)
  have B: "wfor TYPE('l) lo hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((length xs+1) *m Kouter_drop)))"
    using L by (simp add: sum_list_triv top(1))
  show ?thesis unfolding wrelease_def
    apply (rule spec_bindK[where b=0, OF B, unfolded add_0_right], hypsubst)
    by (rule oarray_free_K[OF F])
qed

definition wclear_targets :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wexact_table \<Rightarrow> (unit,ecost) nrest" where
  "wclear_targets TY n xs = wrelease TY (\<lambda>(vs,z). mop_free vs) 0 n xs"

sepref_register "wclear_targets TYPE('l::len2)"

sepref_def wclear_targets_impl is "uncurry (PR_CONST (wclear_targets TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wexact_table_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wclear_targets_def wrelease_def wrelease_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma release_prefix:
  assumes free: "\<And>x. dispose x = RETURNT ()" and top: "hi = length xs" "hi < max_snat LENGTH('l::len2)"
  shows "wrelease TYPE('l) dispose 0 hi (map Some xs @ replicate spare None) \<le>
     SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length xs+1) *m Kouter_drop)))"
proof -
  let ?rows = "map Some xs @ replicate spare None"
  let ?I = "\<lambda>j ys. ys = replicate j None @ drop j ?rows"
  have len: "hi \<le> length ?rows" and le: "0 \<le> hi" using top by simp_all
  have L: "wfor TYPE('l) 0 hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<hi]) + 1) *m Kouter_drop)))"
  proof (rule wfor_nrule[OF le top(2), where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I 0 ?rows" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m Kouter_drop"
      unfolding Kouter_drop_def costmult_one by (rule acost_le_add_right_trans[OF acost_le_refl])
    show "for_exit_cost \<le> Kouter_drop" unfolding Kouter_drop_def by (rule acost_le_add_left)
  next
    fix j ys assume j: "0 \<le> j" "j < hi" and ys: "?I j ys"
    have i: "j < length ?rows" using len j by arith
    have live: "?rows ! j \<noteq> None" using j top(1) by (simp add: nth_append)
    note E = rnone_step[OF i]
    have P: "j < length ys" "ys ! j \<noteq> None" using ys E i live by simp_all
    show "wrelease_body dispose j ys \<le> SPECT (emb (?I (Suc j)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wrelease_body_spec[OF free P]]) (simp only: ys E)
  qed
  have F: "set (replicate hi None @ drop hi ?rows) \<subseteq> {None}"
    by (simp add: top(1) set_replicate_conv_if)
  have B: "wfor TYPE('l) 0 hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((length xs+1) *m Kouter_drop)))"
    using L by (simp add: sum_list_triv top(1))
  show ?thesis unfolding wrelease_def
    apply (rule spec_bindK[where b=0, OF B, unfolded add_0_right], hypsubst)
    by (rule oarray_free_K[OF F])
qed

lemma clear_targets:
  assumes fit: "length ts < max_snat LENGTH('l::len2)"
  shows "wclear_targets TYPE('l) (length ts) (exact_cells n ts) \<le> SPECT
     (emb (\<lambda>r. r = ()) (lift_acost ((length ts+1) *m Kouter_drop)))"
proof -
  let ?xs = "map (\<lambda>vs. (vs,length vs)) ts"
  have free: "(\<lambda>(vs,z). mop_free vs) x = RETURNT ()" for x :: "nat list \<times> nat"
    by (cases x, simp add: mop_free_def)
  have len: "length ts = length ?xs" by simp
  note clear = release_prefix[OF free len fit, where spare="n-length ts"]
  show ?thesis unfolding wclear_targets_def using clear by (simp only: comp_def map_map length_map)
qed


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

context grid_word_ram
begin

abbreviation "at_division Ps X h A x \<equiv> sized_layout Ps (cap_node X h A) x"

theorem discard_division:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and node: "at_division Ps X h A x" and fit: "8*G.vol A + 2 < max_snat LENGTH('l::len2)"
  shows "wdispose_sized TYPE('l) x \<le>
    SPECT (emb (\<lambda>r. r = ()) (lift_acost ((12*G.vol A+4) *m Kouter_drop)))"
proof -
  obtain ks t bi os v bo where x: "x = (length ks,length os,ks,t,bi,os,v,bo)"
    and full: "wnode_full (ks,t,bi,os,v,bo)" and sort: "nsorted (wnab Ps (ks,t,bi,os,v,bo))"
    and nd: "nabs (wnab Ps (ks,t,bi,os,v,bo)) = cap_node X h A"
    by (rule layout_cases[OF node])
  note tbl = node_division_rows[OF subset_trans[OF A X] full sort nd]
  have nk: "length ks \<le> 4*G.vol A+1" using slot_count[OF X inv A tbl(2)] by simp
  note no = tbl(3)
  show ?thesis unfolding x by (rule spec_moreK[OF dispose_filled[OF full]]) (use fit nk no in arith)+
qed

lemmas wdispose_sized_llvm = llvm_costed_refinement[OF
  wdispose_sized_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] discard_division]

end
end
