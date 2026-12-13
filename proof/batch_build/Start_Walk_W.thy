section \<open>Preparing the traversal of a sorted remainder\<close>
theory Start_Walk_W
  imports "Mikan_Batch_Output.Finish_Walk_W"
begin

text \<open>The current remainder survives the division. Create two owned
  copies of its vertex sequence, one for the padded domain and one
  for the exact domain. Clear only the marks touched by this call.\<close>

definition wroot_copies :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list
    \<Rightarrow> (nat list \<times> nat list \<times> bool list,ecost) nrest" where
  "wroot_copies TY vs n ua = doN {
     ua \<leftarrow> wmark TY vs n True ua;
     p \<leftarrow> wbfilt TY vs n ua;
     a \<leftarrow> wbfilt TY vs n ua;
     ua \<leftarrow> wmark TY vs n False ua;
     RETURN (p,a,ua) }"

definition wroot_buffer :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> (wfrontier,ecost) nrest" where
  "wroot_buffer TY ms vs n = doN {
     v \<leftarrow> wsum TY ms vs n;
     ASSERT (8 < max_snat LENGTH('l) \<and> 8*v < max_snat LENGTH('l));
     s \<leftarrow> SPECc2 ''mul'' (*) 8 v;
     m \<leftarrow> wsuc TY s;
     ks \<leftarrow> mop_oarray_new m;
     os \<leftarrow> mop_oarray_new m;
     RETURN (0,0,ks,os) }"

definition wstart_walk :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> wflat_vertices \<Rightarrow> wrws
    \<Rightarrow> (nat list \<times> nat list \<times> wfrontier \<times> wrws,ecost) nrest" where
  "wstart_walk TY ms xs W = (case (xs,W) of ((n,vs),(ua,rest)) \<Rightarrow> doN {
     buff \<leftarrow> wroot_buffer TY ms vs n;
     (p,a,ua) \<leftarrow> wroot_copies TY vs n ua;
     RETURN (p,a,buff,ua,rest) })"

sepref_register "wroot_copies TYPE('l::len2)" "wroot_buffer TYPE('l::len2)" "wstart_walk TYPE('l::len2)"

sepref_def wroot_copies_impl is "uncurry2 (PR_CONST (wroot_copies TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d
      \<rightarrow>\<^sub>a vs_assn TYPE('l) \<times>\<^sub>a vs_assn TYPE('l) \<times>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wroot_copies_def by sepref_solver

sepref_def wroot_buffer_impl is "uncurry2 (PR_CONST (wroot_buffer TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wfrontier_assn TYPE('l)"
  unfolding PR_CONST_def wroot_buffer_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wstart_walk_impl is "uncurry2 (PR_CONST (wstart_walk TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wflat_vertices_assn TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a vs_assn TYPE('l) \<times>\<^sub>a vs_assn TYPE('l) \<times>\<^sub>a wfrontier_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wstart_walk_def by sepref_solver

context band_ram
begin

lemma root_copies:
  assumes ua: "cleared ua" and xs: "set xs \<subseteq> {..<N}"
    and len: "length xs < max_snat LENGTH('l::len2)" "length xs + length xs + 1 < max_snat LENGTH('l)"
  shows "wroot_copies TYPE('l) xs (length xs) ua \<le>
    SPECT (emb (\<lambda>r. r = (xs,xs,ua)) (lift_acost ((8*length xs + 6) *m Kshape0)))"
proof -
  let ?on = "fold (\<lambda>v a. a[v:=True]) xs ua"
  let ?off = "fold (\<lambda>v a. a[v:=False]) xs ?on"
  have init: "length ua = N" "\<forall>v<N. \<not> ua ! v" using ua unfolding cleared_def by blast+
  note mark = fold_mark[OF init(1) xs, of True]
  note clear = fold_mark[OF conjunct1[OF mark] xs, of False]
  have reset: "?off = ua" by (rule nth_equalityI) (use mark clear init in auto)
  have dom: "\<forall>v\<in>set xs. v < length ua" "\<forall>v\<in>set xs. v < length ?on" using init mark xs by auto
  have eq: "filter ((!) ?on) xs = xs" by (rule filter_True) (use mark xs in auto)
  have mk: "blk_mk + for_it_cost \<le> 3 *m Kshape0" by (rule le_nK[OF Kshape0_parts(18)]) simp
  have ex: "for_exit_cost \<le> 1 *m Kshape0" by (simp add: costmult_one Kshape0_parts(2))
  note set = wmark_simr[OF refl len(1) dom(1) mk ex, of True, unfolded simr_def tick_simps]
  note copy = wbfilt_spec[OF refl len(1) dom(2) len(2) Kshape0_parts(15,2,8), unfolded eq]
  note unset = wmark_simr[OF refl len(1) dom(2) mk ex, of False, unfolded simr_def tick_simps reset]
  show ?thesis unfolding wroot_copies_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF set], hypsubst)
     apply (rule spec_bindK[OF copy], hypsubst)
     apply (rule spec_bindK[OF copy], hypsubst)
     apply (rule spec_bindK[OF unset], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by arith
qed


lemma root_buffer:
  assumes dom: "set xs \<subseteq> {..<N}" "distinct xs" and data: "length mass = N"
    and fit: "length xs < max_snat LENGTH('l::len2)" "8 < max_snat LENGTH('l)" "traversal_size (set xs) < max_snat LENGTH('l)"
  shows "wroot_buffer TYPE('l) mass xs (length xs) \<le>
    SPECT (emb (\<lambda>r. r = output_rows (traversal_size (set xs)) [] [])
       (lift_acost ((2 * length xs + 16 * G.vol (set xs) + 7) *m Kshape0)))"
proof -
  let ?v = "G.vol (set xs)"
  let ?n = "traversal_size (set xs)"
  have vs: "\<forall>v\<in>set xs. v < length mass" using dom data by auto
  have eq: "sum_list (map ((!) mass) xs) = ?v" unfolding G.vol_def by (rule sum_list_distinct_conv_sum_set[OF dom(2)])
  have size: "?v < max_snat LENGTH('l)" "8*?v < max_snat LENGTH('l)" using fit(3) by arith+
  have sm: "blk_sb + for_it_cost \<le> 2 *m Kshape0" by (rule le_nK[OF Kshape0_parts(17)]) simp
  have ex: "for_exit_cost \<le> 1 *m Kshape0" by (simp add: costmult_one Kshape0_parts(2))
  note scan = wsum_simr[OF refl fit(1) vs size(1)[folded eq] sm ex, unfolded simr_def tick_simps eq]
  note incr = wsuc_simr[OF fit(3) Kshape0_parts(4), unfolded simr_def tick_simps]
  note alloc = spec_weaken[OF oarray_new_spec narray_new_K[OF Kshape0_parts(10)]]
  show ?thesis unfolding wroot_buffer_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF scan], hypsubst)
     apply (rule spec_assertK[OF conjI[OF fit(2) size(2)]])
     apply (rule spec_bindK[OF specc2_K[OF Kshape0_parts(6)]], hypsubst)
     apply (rule spec_bindK[OF incr], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp add: output_rows_def written_def)
    by arith
qed

lemma buffer_fits:
  assumes A: "A \<subseteq> V" and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "traversal_size A < max_snat LENGTH('l)"
proof -
  have bound: "G.vol A \<le> B" using G.vol_mono[OF A subset_refl] Tm bconst_facts(13)[OF C] by linarith
  have le: "(B+8)*8*8 \<le> (B+8)*(B+8)*(B+8)" by (intro mult_le_mono) simp_all
  have large: "traversal_size A < (B+8)*8*8" using bound by (simp only: distrib_right; linarith)
  show ?thesis by (rule less_trans[OF less_le_trans[OF large le] fit])
qed

theorem start_walk:
  assumes P: "P \<subseteq> V" and mem: "split_memory B p W" and data: "length mass = N"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wstart_walk TYPE('l) mass (remaining_array P) W \<le>
     SPECT (emb (\<lambda>r. r = (sorted_list_of_set P,sorted_list_of_set P,output_rows (traversal_size P) [] [],W))
        (lift_acost ((26 * G.vol P + 13) *m Kshape0)))"
proof -
  let ?xs = "sorted_list_of_set P"
  obtain ua rest where w: "W=(ua,rest)" by (cases W) auto
  have ua: "cleared ua" using mem unfolding w split_memory_def rws_ok_def case_prod_unfold by auto
  have xs: "set ?xs = P" "card P = length ?xs" by (simp_all add: G.finite_sub[OF P])
  have pn: "set ?xs \<subseteq> {..<N}" using P region xs by blast
  have np: "length ?xs \<le> G.vol P" by (rule target_capacity(2)[OF distinct_sorted_list_of_set xs(1) P])
  have len: "length ?xs < max_snat LENGTH('l)" "length ?xs + length ?xs + 1 < max_snat LENGTH('l)"
      "8 < max_snat LENGTH('l)" using buffer_fits[OF P C fit] np shape_cube_fit(2)[OF fit] by arith+
  have cap: "traversal_size (set ?xs) < max_snat LENGTH('l)" unfolding xs(1) by (rule buffer_fits[OF P C fit])
  note alloc = root_buffer[OF pn distinct_sorted_list_of_set data len(1,3) cap, unfolded xs(1)]
  show ?thesis unfolding w wstart_walk_def prod.case xs(2)
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF root_copies[OF ua pn len(1,2)]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_retK[where n=0], rule refl)
    using np by arith
qed

end
end
