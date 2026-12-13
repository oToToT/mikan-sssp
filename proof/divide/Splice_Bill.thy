section \<open>Cost of a complete traversal of the local rows\<close>
theory Splice_Bill
  imports Splice_Step
begin

lemma splice_bill:
  "sum_list (map (\<lambda>i. block_time h (ts!i) + 6 + 1) [0..<length ts]) =
    elapsed h ts + 7 * length ts"
proof -
  have eq: "map (\<lambda>i. block_time h (ts!i) + 6 + 1) [0..<length ts] = map (\<lambda>t. block_time h t + 6 + 1) ts"
    by (subst map_map[symmetric, where g="(!) ts" and f="\<lambda>t. block_time h t+6+1", unfolded comp_def]) (simp only: map_nth)
  show ?thesis unfolding eq by (induction ts) (simp_all add: algebra_simps)
qed

lemma splice_scan:
  assumes order: "aligned_rows 0 0 ts"
    and fit: "length ts < max_snat LENGTH('l::len2)" "n < max_snat LENGTH('l)"
    and size: "length ks + length (issued f ts) \<le> n" "length os + length (listed g ts) \<le> n"
    and clock: "p + elapsed h ts \<le> B" and init: "R p env"
    and call: "\<And>P e A. Descend P e A \<in> set ts \<Longrightarrow> walk_call H depth n B R P e A (f (P,e)) (g (P,e) A) (h (P,e))"
  shows "wsplice_loop TYPE('l) H depth (length ts) (map Some (read_kids ts),map Some (read_sets ts)) (output_rows n ks os,env) \<le>
    SPECT (emb (walk_result n (ks @ issued f ts) (os @ listed g ts) R (p+elapsed h ts))
      (lift_acost ((elapsed h ts + 7 * length ts + 1) *m Kwalk)))"
proof -
  let ?m = "length ts"
  let ?I = "splice_inv ts f g h n ks os R p"
  let ?rate = "\<lambda>i. block_time h (ts!i) + 6"
  let ?input = "(0,(map Some (read_kids ts),map Some (read_sets ts)),output_rows n ks os,env)"
  have loop: "wfor TYPE('l) 0 ?m (wsplice_step TYPE('l) H depth) ?input \<le>
    SPECT (emb (?I ?m) (lift_acost ((sum_list (map (\<lambda>i. ?rate i+1) [0..<?m]) + 1) *m Kwalk)))"
  proof (rule wfor_nrule[OF zero_le fit(1), where I="?I" and C="\<lambda>i. ?rate i *m Kwalk"])
    show "?I 0 ?input" by (simp add: splice_inv_def walk_result_def unread_def init)
    show "wfR2 (?rate i *m Kwalk)" for i by (rule wfR2_costmult[OF wfR2_Kwalk])
    show "?rate i *m Kwalk + for_it_cost \<le> (?rate i+1) *m Kwalk" for i
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one walk_parts(13))
    show "for_exit_cost \<le> Kwalk" by (rule walk_parts(14))
  next
    fix i a assume "0 \<le> i" and i: "i < ?m" and a: "?I i a"
    show "wsplice_step TYPE('l) H depth i a \<le> SPECT (emb (?I (Suc i)) (lift_acost (?rate i *m Kwalk)))"
      by (rule splice_step[OF i order fit size clock call a])
  qed
  have frees: "set (fst (rest_rows ts ?m)) \<subseteq> {None}" "set (snd (rest_rows ts ?m)) \<subseteq> {None}"
    by (simp_all add: unread_def set_replicate_conv_if)
  show ?thesis unfolding wsplice_loop_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF loop[unfolded splice_bill]])
     apply (rename_tac x, case_tac x, simp only: splice_inv_def fst_conv snd_conv)
     apply (elim conjE, hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF frees(1)[unfolded fst_conv]]])
     apply (rule spec_bindK[OF oarray_free_K[OF frees(2)[unfolded snd_conv]]])
     apply (rule spec_retK[where n=0])
     apply simp
    by simp
qed


theorem splice_loop:
  assumes len: "Suc (length us) = 2 * length vs"
    and fit: "length us < max_snat LENGTH('l::len2)" "n < max_snat LENGTH('l)"
    and size: "length ks + length (concat (map f vs)) \<le> n" "length os + length (splice_pieces g vs us) \<le> n"
    and clock: "p + sum_list (map h vs) \<le> B" and init: "R p env"
    and call: "\<And>P e A. Descend P e A \<in> set (row_order vs us) \<Longrightarrow> walk_call H depth n B R P e A (f (P,e)) (g (P,e) A) (h (P,e))"
  shows "wsplice_loop TYPE('l) H depth (length us) (map Some (ordered_kids vs),map Some (ordered_outer us)) (output_rows n ks os,env) \<le>
    SPECT (emb (walk_result n (ks @ concat (map f vs)) (os @ splice_pieces g vs us) R (p+sum_list (map h vs)))
      (lift_acost ((sum_list (map h vs) + 7 * length us + 1) *m Kwalk)))"
proof -
  let ?ts = "row_order vs us"
  have fields: "action_keys ?ts = vs" "map action_set ?ts = us" "aligned_rows 0 0 ?ts"
    using row_order_fields[OF len, of 0] by simp_all
  have eq: "length ?ts = length us" using arg_cong[OF fields(2), of length] by simp
  show ?thesis by (rule splice_scan[OF fields(3) _ fit(2) _ _ _ init call,
        unfolded row_order_kids row_order_price row_order_splice fields(1,2) eq, OF fit(1) size clock])
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms splice_loop wsplice_loop_impl.refine})
  then () else error "Oracle in residual traversal"
\<close>

end
