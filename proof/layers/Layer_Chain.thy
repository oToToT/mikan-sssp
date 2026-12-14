section \<open>Executing the recursive merge equations\<close>
theory Layer_Chain
  imports Layer_Model
begin

abbreviation "encode_level os bo \<equiv> given_level (sorted_rows os) bo"

context layer_model
begin

abbreviation "short_price os bo \<equiv> one_price (sorted_list_of_set Q) srcs bi (sorted_rows os) bo"
abbreviation "long_price os bo xs bm \<equiv>
  pair_price (sorted_list_of_set Q) srcs bi (sorted_rows os) bo (sorted_rows xs) bm"

theorem short_bound:
  assumes ok: "layers_ok E c d ks Q [(os,w,bo)]"
    and mem: "layer_clear N W" and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (short_price os bo)"
  shows "wone_level TYPE('l) join_graph (sorted_list_of_set Q) (length (sorted_list_of_set Q))
     (length srcs) bi (cp_children_of srcs) (encode_level os bo) W \<le>
     SPECT (emb (layer_done N srcs (run_layer Q [(os,w,bo)])) (lift_acost (short_price os bo *m Kone_level)))"
  by (subst single_eq[OF ok subset_refl, symmetric],
      rule one_level_bound[OF ready[OF ok subset_refl] labels(2) initial[OF ok subset_refl] mem fit room])

theorem long_bound:
  assumes ok: "layers_ok E c d ks Q [(os,w,bo),(ms,h,bm)]"
    and full: "\<forall>z\<in>set xs. snd z \<subseteq> Q" and clip: "trim_rows (band_union os) xs = ms"
    and mem: "layer_clear N W" and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (long_price os bo xs bm)"
  shows "wtwo_levels TYPE('l) join_graph (sorted_list_of_set Q) (length (sorted_list_of_set Q))
     (length srcs) bi (cp_children_of srcs) (encode_level os bo) (encode_level xs bm) W \<le>
     SPECT (emb (layer_done N srcs (run_layer Q [(os,w,bo),(ms,h,bm)]))
       (lift_acost (long_price os bo xs bm *m Ktwo_levels)))"
proof -
  let ?vs = "sorted_list_of_set Q"
  let ?os = "sorted_rows os"
  let ?U = "active_band ?vs ?os"
  let ?mid = "active_rows ?os (sorted_rows xs)"
  let ?L = "level_result ?U srcs bi ?mid bm"
  note sub = layer_sub[OF ok subset_refl]
  note f = finite_layer[OF subset_refl]
  have gs: "\<forall>z\<in>set xs. finite (snd z)" using full f by (blast intro: finite_subset)
  have fs: "\<forall>z\<in>set (sorted_rows xs). distinct (snd z) \<and> set (snd z) \<subseteq> set ?vs"
    using full gs f by auto
  note U = union_active[OF ok subset_refl]
  note mid = sorted_band_rows[OF sub(2) gs, unfolded clip]
  have mok: "layers_ok E c d ks (band_union os) [(ms,h,bm)]" using ok unfolding layers_ok.simps by blast
  have r: "ready_level ?U srcs ?mid" unfolding U mid by (rule ready[OF mok sub(1)])
  have ini: "base_ready ?U srcs bi ?mid" unfolding U mid by (rule initial[OF mok sub(1)])
  have lower_eq: "?L = run_layer (band_union os) [(ms,h,bm)]"
    unfolding U mid by (rule single_eq[OF mok sub(1)])
  have res: "good_reply ?U ?L" by (subst lower_eq, unfold U, rule reply[OF sub(1) mok])
  have eq: "pair_result ?vs srcs bi ?os bo (sorted_rows xs) bm = run_layer Q [(os,w,bo),(ms,h,bm)]"
    by (subst lower_eq, rule ascent_eq[OF ok subset_refl])
  show ?thesis by (subst eq[symmetric],
     rule two_levels_bound[OF ready[OF ok subset_refl] r fs labels(2) ini res mem fit room])
qed

lemmas short_llvm =
  llvm_costed_refinement[OF wone_level_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] short_bound]
lemmas long_llvm =
  llvm_costed_refinement[OF wtwo_levels_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] long_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms layer_model.short_llvm layer_model.long_llvm})
  then () else error "Oracle in execution of the recursive merge equations"
\<close>

end
