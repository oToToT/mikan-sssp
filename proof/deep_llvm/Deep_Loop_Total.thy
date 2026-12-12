section \<open>Instruction allowances for the retry loops in all corrections\<close>
theory Deep_Loop_Total
  imports Deep_Loop_W "Mikan_Deep_RAM.Deep_Input_Bill"
begin

text \<open>Every call which reaches the loop has a nonempty recursive
  request. Otherwise filtering empty children would turn this call
  into a leaf and its loop would escape the internal-node charge.\<close>

context deep_word_call
begin

lemma loop_internal:
  fixes inc f :: nat
  assumes more: "trial_region N (st True) (to True) (eid True) cl (sorted_list_of_set X) = potential_ops.GMore"
    and many: "16 < card X" and clip: "min inc (4*card X) = delta"
  shows "children (deep_calls c (Suc f) X inc) \<noteq> []"
proof -
  let ?ks = "deep_requests (deep_shape_at c X delta)"
  have cover: "region_mass X \<le> (\<Sum>(K,k)\<leftarrow>?ks. region_mass K)"
    by (rule deep_node_facts(3)[OF low dom diam active])
  also have "\<dots> = (\<Sum>(K,k)\<leftarrow>filter (\<lambda>(K,k). K \<noteq> {}) ?ks. region_mass K)"
    by (rule sum_list_filter_zero[symmetric]) auto
  finally have live: "filter (\<lambda>(K,k). K \<noteq> {}) ?ks \<noteq> []"
    using A.G.vol_pos[OF dom(1,2)] unfolding A.G.vol_def ms
    by (cases "filter (\<lambda>(K,k). K \<noteq> {}) ?ks") simp_all
  show ?thesis
    unfolding deep_calls.simps Let_def clip cl
    using dom(2) active more many diam(1) live[unfolded cl] by simp
qed

end

abbreviation "loop_vector_size \<equiv> real (Sum_any (the_acost Klaunch))"

context word_rows
begin

definition loop_call_credits where
  "loop_call_credits Q s = (if children s = [] then 0 else
     real (Sum_any (the_acost (loop_limit Q (piece s) *m Klaunch))))"

definition loop_scale_credits where
  "loop_scale_credits Q c = (if 6 \<le> bandb then
     tsum (loop_call_credits Q) (deep_calls c (Suc (volume+4*N)) V (4*N)) else 0)"

lemma loop_scale_paid:
  "loop_scale_credits Q c \<le> loop_vector_size * deep_loop_scale (loop_factor Q) c"
proof (cases "6 \<le> bandb")
  case False then show ?thesis by (simp add: loop_scale_credits_def deep_loop_scale_def)
next
  case True
  show ?thesis
    unfolding loop_scale_credits_def deep_loop_scale_def if_P[OF True]
    apply (subst tsum_cmult[symmetric])
    apply (rule tsum_mono)
    subgoal for s
    proof (cases "children s = []")
      case True then show ?thesis by (simp add: loop_call_credits_def deep_loop_work_def)
    next
      case False
      show ?thesis
        unfolding loop_call_credits_def if_not_P[OF False]
        by (subst sum_credits_mult, subst of_nat_mult, subst mult.commute,
            rule mult_left_mono[OF loop_limit_paid[OF False]]) simp
    qed
    done
qed

end

context word_rows
begin

definition loop_epochs where
  "loop_epochs s = (if children s = [] then 0 else loop_limit 1270 (piece s))"

lemma loop_epoch_tree:
  "real (ntsum loop_epochs t) \<le> tsum (deep_loop_work (loop_factor 1270)) t"
proof (induction t)
  case (Call X d cs)
  have one: "real (loop_epochs (Call X d cs)) \<le> deep_loop_work (loop_factor 1270) (Call X d cs)"
  proof (cases "children (Call X d cs) = []")
    case True then show ?thesis by (simp add: loop_epochs_def deep_loop_work_def)
  next
    case False
    show ?thesis unfolding loop_epochs_def if_not_P[OF False] by (rule loop_limit_paid[OF False])
  qed
  have kids: "real (sum_list (map (ntsum loop_epochs) cs)) \<le>
      sum_list (map (tsum (deep_loop_work (loop_factor 1270))) cs)"
    unfolding real_sum_list by (rule sum_list_mono, rule Call.IH, assumption)
  show ?case unfolding ntsum.simps tsum.simps of_nat_add by (rule add_mono[OF one kids])
qed

end

context band_scaling_ram
begin

text \<open>The epoch allowance of all retry loops in a single correction
  fits within the existing band bound. The allowance for a call is a
  proof parameter. It suffices that the stored epoch can reach the
  indicated value.\<close>

lemma loop_epoch_bound:
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v" and large: "6 \<le> bandb"
  shows "ntsum loop_epochs (deep_calls c (Suc (volume+4*N)) V (4*N)) \<le> Ab"
proof -
  let ?t = "deep_calls c (Suc (volume+4*N)) V (4*N)"
  let ?F = "loop_factor 1270"
  let ?y = "72 * real ?F * real volume * (real bandL)^2"
  have one: "1 \<le> (real bandb)^2" using large by simp
  have nn: "0 \<le> ?y" by (simp del: of_nat_sum)
  have big: "72 * ?F \<le> 2740 * (3*2^25)" by (simp add: loop_factor_def)
  have cap: "72 * ?F * volume * bandL^2 \<le> Ab"
    by (rule order_trans[OF mult_le_mono1[OF mult_le_mono1[OF big]]])
       (simp only: Ab_def mult.assoc order_refl)
  have "real (ntsum loop_epochs ?t) \<le> deep_loop_scale ?F c"
    unfolding deep_loop_scale_def if_P[OF large] by (rule loop_epoch_tree)
  also have "\<dots> \<le> ?y/(real bandb)^2" by (rule deep_loop_scale_bound[OF low])
  also have "\<dots> \<le> ?y/1" by (rule divide_left_mono[OF one nn]) (use large in simp)
  also have "\<dots> \<le> real Ab" using of_nat_mono[OF cap, where 'a=real] by (simp del: of_nat_sum)
  finally show ?thesis by (simp only: of_nat_le_iff)
qed

end

context unbounded_compaction
begin

interpretation Loop: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

text \<open>This sums the actual precondition budgets of @{thm [source] deep_word_call.wloop_llvm}
  over the mathematical trees, using the radix constant from
  @{thm [source] band_word_ram.SHw_bound}. It does not assign a cost
  to the rest of the public entry.\<close>

theorem loop_input_credits:
  "sum_list (map (Loop.loop_scale_credits 1270) Loop.deep_scales) \<le>
     loop_vector_size * ((log 2 (real n * real (weight_bound A)) + 3) *
       (72 * real (loop_factor 1270) * real (3 * min (length A) (n*n) + 1) * (input_ratio n)^2))"
proof -
  let ?L = "Loop.deep_loop_scale (loop_factor 1270)"
  have "sum_list (map (Loop.loop_scale_credits 1270) Loop.deep_scales) \<le>
      sum_list (map (\<lambda>c. loop_vector_size * ?L c) Loop.deep_scales)"
    by (rule sum_list_mono, rule Loop.loop_scale_paid)
  also have "\<dots> = loop_vector_size * sum_list (map ?L Loop.deep_scales)"
    by (simp only: sum_list_const_mult)
  also have "\<dots> \<le> loop_vector_size * ((log 2 (real n * real (weight_bound A)) + 3) *
       (72 * real (loop_factor 1270) * real (3 * min (length A) (n*n) + 1) * (input_ratio n)^2))"
    by (rule mult_left_mono[OF deep_input_loop_charges]) simp
  finally show ?thesis .
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms deep_word_call.loop_internal
      unbounded_compaction.loop_input_credits band_scaling_ram.loop_epoch_bound})
  then () else error "Unexpected oracle in the aggregate loop credits"
\<close>

end
