section \<open>Deriving the correction tree from the recursive evaluator\<close>
theory Grid_Trace
  imports "Mikan_Batch_Total.Grid_Input"
begin

text \<open>The children in one frame are requested in list order with
  multiplicities. The outer merge uses the computed remainder, so that
  the list of requests excludes its placeholder in the wide cover.\<close>

lemma matching_labels:
  assumes same: "\<And>K e. (K,e)\<in>set ks \<Longrightarrow> f K e = g K e"
  shows "map (\<lambda>(K,e). done_labels (f K e)) ks = map (\<lambda>(K,e). done_labels (g K e)) ks"
  by (rule map_cong[OF refl]) (auto simp: same split: prod.splits)

lemma matching_layers:
  assumes same: "\<And>K e. (K,e)\<in>set ks \<Longrightarrow> f K e = g K e"
  shows "execute_layers order join f P ks bi ls = execute_layers order join g P ks bi ls"
  by (simp only: execute_layers_def matching_labels[OF same])

lemma matching_deep:
  assumes same: "\<And>K e. (K,e)\<in>set (deep_requests sh) \<Longrightarrow> f K e = g K e"
  shows "execute_deep_shape order join f sh = execute_deep_shape order join g sh"
proof (cases sh)
  case (Deep_Heavy nd)
  have m: "\<And>K e. (K,e)\<in>set (node_kids nd) \<Longrightarrow> f K e = g K e" using same by (simp add: Deep_Heavy)
  obtain P ks t bi out w bo where node: "nd=Band_Node P ks t bi out w bo" by (cases nd)
  have h: "\<And>K e. (K,e)\<in>set ks \<Longrightarrow> f K e = g K e" using m by (simp add: node)
  show ?thesis by (simp only: Deep_Heavy node execute_deep_shape.simps execute_band.simps matching_labels[OF h])
next
  case (Deep_Frontier res more wide ls)
  have m: "\<And>K e. (K,e)\<in>set (node_kids res) \<Longrightarrow> f K e = g K e"
    by (rule same) (simp add: Deep_Frontier)
  show ?thesis unfolding Deep_Frontier execute_deep_shape.simps execute_deep_def Let_def
    apply (rule matching_layers)
    subgoal for K e using same[of K e]
      by (simp only: matching_layers[OF m]) (auto simp: Deep_Frontier)
    done
qed

lemma requested_answer:
  assumes req: "x\<in>set ks"
  shows "map_of (map (\<lambda>k. (k,f k)) ks) x = Some (f x)"
  using req by (induction ks) auto

text \<open>One evaluation yields both answer and tree. The list of results
  supplies every recursive argument to the merge. Duplicate requests are
  evaluated separately and have identical answers. Empty requests are
  omitted from the charge tree. At the switch to the small solver, one
  leaf pays for the full subtree.\<close>

primrec traced_grid where
  "traced_grid order trial enabled fallback layout join 0 =
    (\<lambda>X inc. (NegCycle, Call X (min inc (4*length (order X))) []))"
| "traced_grid order trial enabled fallback layout join (Suc k) = (\<lambda>X inc.
    let vs = order X; d = min inc (4*length vs); leaf = Call X d [] in
    if vs = [] then (Return [],leaf)
    else if \<not> enabled X then (fallback (Suc k) X inc,leaf)
    else case trial vs of potential_ops.GNeg \<Rightarrow> (NegCycle,leaf)
      | potential_ops.GDone ys \<Rightarrow> (Return ys,leaf)
      | potential_ops.GMore \<Rightarrow> (if length vs \<le> 16 \<or> d < 2 then (NegCycle,leaf) else
          let sh = layout X d;
              results = map (\<lambda>z. (z,traced_grid order trial enabled fallback layout join k (fst z) (snd z)))
                 (deep_requests sh);
              answer = (\<lambda>K e. fst (the (map_of results (K,e))));
              kids = map (\<lambda>z. snd (snd z)) (filter (\<lambda>z. fst (fst z) \<noteq> {}) results)
          in (execute_deep_shape order join answer sh,Call X d kids)))"

lemma traced_grid_answer:
  "fst (traced_grid order trial enabled fallback layout join k X inc) =
     deep_regions order trial enabled fallback layout join k X inc"
proof (induction k arbitrary: X inc)
  case 0 show ?case by simp
next
  case (Suc k)
  let ?trace = "traced_grid order trial enabled fallback layout join k"
  let ?run = "deep_regions order trial enabled fallback layout join k"
  let ?f = "\<lambda>z. ?trace (fst z) (snd z)"
  have matching: "execute_deep_shape order join
        (\<lambda>K e. fst (the (map_of (map (\<lambda>z. (z,?f z)) (deep_requests sh)) (K,e)))) sh =
        execute_deep_shape order join ?run sh" for sh
    by (rule matching_deep) (simp only: requested_answer option.sel fst_conv snd_conv Suc.IH)
  have proj: "fst (if b then y else z) = (if b then fst y else fst z)" for b y z by simp
  show ?case by (cases "trial (order X)" rule: potential_ops.gres.exhaust)
    (simp_all only: traced_grid.simps deep_regions.simps Let_def potential_ops.gres.case
       fst_conv matching proj)
qed

context word_rows
begin

abbreviation "grid_trace c \<equiv> traced_grid sorted_list_of_set
    (trial_region N (st True) (to True) (eid True) (costs c)) grid_enabled
    (band_regions sorted_list_of_set (trial_region N (st True) (to True) (eid True) (costs c))
      (small_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c)))
    (grid_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c))"

lemma traced_grid_calls:
  "snd (grid_trace c k X inc) = grid_calls c k X inc"
proof (induction k arbitrary: X inc)
  case 0 show ?case by simp
next
  case (Suc k)
  have kids: "map (\<lambda>z. snd (snd z)) (filter (\<lambda>z. fst (fst z) \<noteq> {})
        (map (\<lambda>z. (z,grid_trace c k (fst z) (snd z))) ks)) =
     map (\<lambda>(K,e). grid_calls c k K e) (filter (\<lambda>(K,e). K \<noteq> {}) ks)" for ks
    by (simp add: filter_map case_prod_unfold comp_def Suc.IH)
  show ?case
  proof (cases "sorted_list_of_set X=[]")
    case True
    have "card X = 0" using arg_cong[OF True, where f=length] by simp
    then show ?thesis by (simp add: True Let_def)
  next
    case False
    then have ne: "X\<noteq>{}" by auto
    show ?thesis by (cases "trial_region N (st True) (to True) (eid True) (costs c)
              (sorted_list_of_set X)" rule: potential_ops.gres.exhaust)
      (simp_all add: Let_def potential_ops.gres.case potential_ops.gres.distinct kids ne False split: if_splits)
  qed
qed

theorem grid_trace_coupled:
  "grid_trace c (Suc (volume+4*N)) V (4*N) =
   (grid_solve c, grid_calls c (Suc (volume+4*N)) V (4*N))"
  by (rule prod_eqI, simp only: fst_conv traced_grid_answer, simp only: snd_conv traced_grid_calls)

end

context word_rows
begin

definition trace_charge where
  "trace_charge c = Recursion_Cost.tsum (grid_call_work c)
       (snd (grid_trace c (Suc (volume+4*N)) V (4*N)))"

lemma trace_charge_eq: "trace_charge c = grid_scale_charge c"
  by (simp only: trace_charge_def grid_scale_charge_def grid_trace_coupled snd_conv)

end

context unbounded_compaction
begin

interpretation Gs: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

theorem traced_correction_bound:
  "sum_list (map Gs.trace_charge Gs.grid_scales) \<le>
     2^56 * real (length A) * grid_order n *
     grid_log (real n * real (weight_bound A))"
  by (simp only: Gs.trace_charge_eq[abs_def] grid_log_correction_charges)

end

ML_val \<open>if null (Thm_Deps.all_oracles @{thms word_rows.grid_trace_coupled
  unbounded_compaction.traced_correction_bound}) then ()
  else error "Oracle in the evaluation trace or its bill"\<close>

end
