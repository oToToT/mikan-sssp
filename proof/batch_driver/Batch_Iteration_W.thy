section \<open>The invariant between residual divisions\<close>
theory Batch_Iteration_W
  imports Batch_Driver_W
begin

definition Kdriver :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kdriver K = K + Ktransition + (cost ''if'' 1 + cost ''call'' 1)"

lemma wfR2_Kdriver: "wfR2 K \<Longrightarrow> wfR2 (Kdriver K)" by (simp add: Kdriver_def wfR2_Ktransition)
lemma driver_parts: "K \<le> Kdriver K" "Ktransition \<le> Kdriver K" "cost ''if'' 1 + cost ''call'' 1 \<le> Kdriver K"
  unfolding Kdriver_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

context band_ram
begin

lemma stored_append:
  assumes first: "stored_history X cs ts A" and second: "stored_history A zs us U"
  shows "stored_history X (cs@zs) (ts@us) U"
  using second first
proof (induction rule: stored_history.induct)
  case (start A) then show ?case by simp
next
  case (extend A zs us U z t)
  show ?case using stored_history.extend[OF extend.IH[OF extend.prems] extend.hyps(2)]
    by (simp only: append_assoc)
qed

definition driver_env where
  "driver_env n X cs A t env \<longleftrightarrow> auxiliary_ok t (snd env) \<and>
    (\<exists>ts. stored_history X cs ts A \<and> collected n A ts (fst env))"

definition driver_pre where
  "driver_pre n X cs A t mem z \<longleftrightarrow>
    (case z of (((vs,retry,x,pa,qa),env),work) \<Rightarrow> vs = remaining_array A \<and>
      retry \<and> x = (0,0,vacant_node) \<and> zeroed pa \<and> zeroed qa \<and>
      driver_env n X cs A t env \<and> mem work)"

abbreviation "extend_cuts X cs A \<equiv> cs @ pass_cuts X e_pass A"

definition driver_post where
  "driver_post n X cs A t mem z \<longleftrightarrow>
    resolved_ok X A (fst (fst z)) \<and>
    driver_env n X (extend_cuts X cs A) (after_pass X A) (t+18*G.vol A) (snd (fst z)) \<and> mem (snd z) \<and>
    length (pass_cuts X e_pass A) \<le> length (exact_targets X A)"

lemma record_batch:
  assumes prev: "stored_history X cs old A" and step: "transition_ok n X A old t z" and m: "mem work"
  shows "driver_post n X cs A t mem (z,work)"
proof -
  obtain us where h: "stored_history A (pass_cuts X e_pass A) us (after_pass X A)"
    and len: "length us \<le> length (exact_targets X A)"
    and st: "collected n (after_pass X A) (old@us) (fst (snd z))"
    using step unfolding transition_ok_def pass_env_def by blast
  show ?thesis unfolding driver_post_def fst_conv snd_conv driver_env_def
    using step[unfolded transition_ok_def pass_env_def] stored_append[OF prev h] st m len history_size(1)[OF h] by (metis)
qed

lemma post_again:
  assumes post: "driver_post n X cs A t mem z" and go: "continuation X A = Some U"
  shows "U = after_pass X A"
    "driver_pre n X (extend_cuts X cs A) U (t+18*G.vol A) mem z"
proof -
  note p = post[unfolded driver_post_def resolved_ok_def case_prod_unfold]
  show "U = after_pass X A" using p go by (auto split: if_splits)
  show "driver_pre n X (extend_cuts X cs A) U (t+18*G.vol A) mem z"
    using p go unfolding driver_pre_def case_prod_unfold by (auto split: if_splits)
qed

lemma pre_guard:
  "driver_pre n X cs A t mem z \<Longrightarrow> wagain z = RETURNT True"
  by (simp add: driver_pre_def wagain_def case_prod_unfold)
lemma end_guard:
  "driver_post n X cs A t mem z \<Longrightarrow> continuation X A = None \<Longrightarrow> wagain z = RETURNT False"
  by (auto simp: driver_post_def resolved_ok_def wagain_def case_prod_unfold split: if_splits)

abbreviation "canonical_node X A \<equiv> at_division (sorted_list_of_set A) X A"

definition division_step where
  "division_step X A dc (build_div :: wdivide) mem mem' p K \<longleftrightarrow>
    (\<forall>work. mem work \<longrightarrow> build_div dc (remaining_array A) work \<le>
       SPECT (emb (\<lambda>z. canonical_node X A (fst z) \<and> mem' (snd z)) (lift_acost (p *m K))))"

theorem driver_step:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and pre: "driver_pre n X cs A t mem z"
    and div: "division_step X A dc build_div mem mem' p K"
    and space: "length cs + length (exact_targets X A) \<le> n"
    and C: "bconst B" and clk: "t + 18*G.vol A \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "wdriver_body TYPE('l) build_div dc (batch_cfg X) z \<le>
    SPECT (emb (driver_post n X cs A t mem') (lift_acost ((p + transition_limit A) *m Kdriver K)))"
proof -
  let ?Ps = "sorted_list_of_set A"
  obtain vs retry x pa qa env work where z: "z = (((vs,retry,x,pa,qa),env),work)"
    by (metis prod.collapse)
  have vs: "vs = remaining_array A" and x: "x = (0,0,vacant_node)" and scratch: "zeroed pa" "zeroed qa"
    and env: "driver_env n X cs A t env" and mem: "mem work"
    using pre unfolding driver_pre_def z prod.case by blast+
  have aux: "auxiliary_ok t (snd env)" using env unfolding driver_env_def by blast
  obtain old where prev: "stored_history X cs old A" and st: "collected n A old (fst env)"
    using env unfolding driver_env_def by blast
  have room: "length old + length (exact_targets X A) \<le> n" using space history_size(1)[OF prev] by simp
  have fin: "finite A" by (rule G.finite_sub[OF subset_trans[OF A X]])
  have ps: "sorted_wrt (<) ?Ps" "set ?Ps = A" using fin by (simp_all add: strict_sorted_iff)
  note run = spec_weaken[OF div[unfolded division_step_def, THEN spec, THEN mp, OF mem]
    costmult_mono_right[OF driver_parts(1)]]
  show ?thesis unfolding z x vs wdriver_body_def prod.case
    apply (rule spec_bindK[OF wdrop_node_spec, unfolded add_0_left])
    apply (rule spec_bindK[OF run])
    subgoal premises h for _ res
    proof -
      note hit = transition_bound[OF X inv A on b data ps conjunct1[OF h(2)] scratch room st aux C clk fit,
        unfolded length_sorted_list_of_set]
      show ?thesis unfolding case_prod_unfold
        apply (rule spec_bindK[OF spec_weaken[OF hit costmult_mono_right[OF driver_parts(2)]],
            where b=0, unfolded add_0_right])
        by (rule spec_retK, rule record_batch[OF prev], assumption, rule conjunct2[OF h(2)])
    qed
    done
qed

end

end
