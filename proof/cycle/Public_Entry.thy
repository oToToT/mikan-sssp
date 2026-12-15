section \<open>Timed refinement of the complete public search\<close>
theory Public_Entry
  imports Public_Core
begin
hide_const (open) Correctness.cost

definition Kentry :: "(char list,nat) acost" where
  "Kentry = Kcore + (Kpub_input + (Kpub_prep + (Kpub_condense + (Kdown_free +
    (5 *m Kpub_rest + Kpub_rest)))))"

lemma entry_parts:
  "Kcore \<le> Kentry" "Kpub_input \<le> Kentry" "Kpub_prep \<le> Kentry" "Kpub_condense \<le> Kentry"
  "Kdown_free \<le> Kentry" "5 *m Kpub_rest \<le> Kentry" "Kpub_rest \<le> Kentry"
  unfolding Kentry_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kentry: "wfR2 Kentry"
  unfolding Kentry_def by (simp add: wfR2_Kcore wfR2_Kpub_input wfR2_Kpub_prep
    wfR2_Kpub_condense wfR2_Kdown_free wfR2_Kpub_restore wfR2_Kpub_rest)

lemmas entry_if = acost_le_trans_nat[OF Kpub_rest_parts(7) entry_parts(7)]
lemmas entry_new = narray_new_K[OF acost_le_trans_nat[OF Kpub_rest_parts(5) entry_parts(7)]]

text \<open>The pre-check uses only operations that the rest of the search already pays for, so it
  is charged in the same unit @{const Kentry} and the unit count does not change.\<close>

lemma Kentry_qc: "qc_cost Kentry"
proof -
  have c5: "Kpub_cert \<le> 5 *m Kpub_cert"
    by (rule costmult_mono_left[of 1 5 Kpub_cert, unfolded costmult_one]) simp
  have c2: "Kpub_prep_component \<le> 2 *m Kpub_prep_component"
    by (rule costmult_mono_left[of 1 2 Kpub_prep_component, unfolded costmult_one]) simp
  have cert: "Kpub_cert \<le> Kentry"
    by (rule acost_le_trans_nat[OF c5 acost_le_trans_nat[OF core_parts(6) entry_parts(1)]])
  have trim: "Kcert_trim \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_cert_parts(5) cert])
  have rest: "Kpub_rest \<le> Kentry" by (rule entry_parts(7))
  have prep: "Kpub_prep_component \<le> Kentry"
    by (rule acost_le_trans_nat[OF c2[folded Kpub_prep_def] entry_parts(3)])
  show ?thesis
  proof (rule qc_cost.intro)
    show "wfR2 Kentry" by (rule wfR2_Kentry)
    show "mop_array_nth_cost \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_rest_parts(1) rest])
    show "mop_array_upd_cost \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_rest_parts(2) rest])
    show "cost ''icmp_slt'' 1 \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_cert_parts(4) cert])
    show "cost ''add'' 1 \<le> Kentry" by (rule acost_le_trans_nat[OF Kcert_trim_parts(4) trim])
    show "cost ''sub'' 1 \<le> Kentry" by (rule acost_le_trans_nat[OF Kcert_trim_parts(5) trim])
    show "cost ''and'' 1 \<le> Kentry" by (rule acost_le_trans_nat[OF Kcert_trim_parts(6) trim])
    show "cost ''if'' 1 \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_rest_parts(7) rest])
    show "cost ''call'' 1 \<le> Kentry" by (rule acost_le_trans_nat[OF Kcert_trim_parts(2) trim])
    show "for_it_cost \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_rest_parts(3) rest])
    show "for_exit_cost \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_rest_parts(4) rest])
    show "cost'_narray_new 1 \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_rest_parts(5) rest])
    show "2 *m Kpub_bucket \<le> Kentry" by (rule acost_le_trans_nat[OF Kpub_prep_components(1) prep])
    show "Kdown_free \<le> Kentry" by (rule entry_parts(5))
  qed
qed

interpretation entry_qc: qc_cost Kentry by (rule Kentry_qc)

context unbounded_compaction
begin

definition inside_cost where
  "inside_cost = compact_cost rN (length C) P.volume rW P.round_count + 23*rN + 52*length C + 35"

lemma condense_cost:
  assumes R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and adj: "\<And>u. u < n \<Longrightarrow> adj ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
  shows "ttime (tpub_condense n ns adj) \<le> 10*n + 9*length A + 5"
proof -
  have row: "length (adj ! u) = length (filter (\<lambda>a. fst a = u) A)" if "u \<in> set ns" for u
    using adj[OF R[OF that]] by simp
  have "map (\<lambda>i. length (adj ! (ns ! i))) [0..<rN] = map (\<lambda>u. length (adj ! u)) ns"
    by (rule map_nth_comp)
  also have "\<dots> = map (\<lambda>u. length (filter (\<lambda>a. fst a = u) A)) ns" by (rule map_cong[OF refl row])
  finally have len: "sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<rN]) \<le> length A"
    using bucket_count_distinct[OF ns(1), where kf=fst and xs=A] by simp
  have l: "9 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<rN]) \<le> 9*length A"
    by (rule mult_le_mono2[OF len])
  show ?thesis unfolding tpub_condense_def
    using tcid(2)[of n ns] tcompact(2)[of n ns "tval (tcid n ns)" adj] l compact_vertex_count
    by (simp only: tick_simps; linarith)
qed

end

definition search_cost :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat" where
  "search_cost n A s = (if valid_input n A s then
     case dfs_data.dfs A s of None \<Rightarrow> 0
       | Some (_,seen,_) \<Rightarrow> unbounded_compaction.inside_cost A (rev seen)
    else 0)"

definition public_time where
  "public_time n A s = 3*length A + 2 +
     (precheck_time n (length A) + ((33*n + 37*length A + 27 + search_cost n A s) + 1) + 1)"

lemma entry_room:
  assumes "public_max n m Y < max_snat LENGTH('l::len2)"
  shows "2 * (m + 2 * n) + 1 < max_snat LENGTH('l)"
    "m < max_snat LENGTH('l)" "n < max_snat LENGTH('l)" "3 < max_snat LENGTH('l)"
  using assms unfolding public_max_def distrib_left by linarith+

lemma entry_reject:
  assumes "\<not> valid_input n A s"
  shows "wpub_rejected TYPE('l::len2) \<le> SPECT
    (emb (\<lambda>z. wpub_observe z = grid_public n A s \<and> wpub_layout n z) (lift_acost (2 *m Kentry)))"
  unfolding wpub_rejected_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF spec_weaken[OF array_new_spec entry_new]], hypsubst)
   apply (rule spec_bindK[OF spec_weaken[OF wmsetup_labels_spec entry_new]], hypsubst)
   apply (rule spec_retK[where n=0], simp add: wpub_observe_def wpub_layout_def grid_public_def solve_reachable_def assms)
  by simp

theorem entry_valid:
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l::len2)"
    and V: "valid_input n A s"
  shows "wpub_entry_valid TYPE('l) n (length A) s A \<le>
    SPECT (emb (\<lambda>z. wpub_observe z = grid_public n A s \<and> wpub_layout n z)
      (lift_acost ((33*n + 37*length A + 27 + search_cost n A s) *m Kentry)))"
proof -
  obtain ns mk adj where H: "tval (tpub_prepare n A s) = (ns,mk,adj)"
    "unbounded_compaction n A s ns" "distinct ns"
    "\<And>v. v \<in> set ns \<Longrightarrow> v < n" "length mk = n"
    "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns" "length adj = n"
    "\<And>u. u < n \<Longrightarrow> adj ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    "\<exists>ord. dfs_data.dfs A s = Some ([],rev ns,ord)"
    "ttime (tpub_prepare n A s) \<le> 19 * n + 28 * length A + 20"
    by (rule tpub_prepare_ready[OF V], rule that, assumption+)
  obtain ord where dfs: "dfs_data.dfs A s = Some ([],rev ns,ord)" using H(9) by blast
  interpret G: public_graph n A s ns "TYPE('l)" by (rule public_graph.intro[OF H(2)],
    rule public_graph_axioms.intro[OF fit])
  note room = entry_room[OF fit]
  have price: "search_cost n A s = G.core_cost"
    unfolding search_cost_def by (simp only: V if_True dfs option.case prod.case rev_rev_ident G.inside_cost_def)
  let ?cid = "tval (tcid n ns)"
  let ?out = "tval (tpub_condense n ns adj)"
  note result = tpub_condense_core_ready[OF H(2,3), where adj=adj]
  have ci: "fst ?out = ?cid" "fst (snd ?out) = G.C" by (rule result, erule H(4), erule H(8))+
  have count: "ttime (tpub_condense n ns adj) \<le> 10*n + 9*length A + 5"
    by (rule G.condense_cost, erule H(4), erule H(8))
  note P = simr_mono[OF wpub_prepare_simr[OF V refl room(1)] entry_parts(3),
    unfolded simr_def H(1) wpub_prepare_rel_def prod.case]
  note Q = simr_mono[OF wpub_condense_ready[OF V H(1) room(1)] entry_parts(4),
    unfolded simr_def ci]
  note D = spec_weaken[OF wdown_free_spec[OF H(7)[symmetric] room(3)] costmult_mono_right[OF entry_parts(5)]]
  note C = spec_weaken[OF G.core_bound costmult_mono_right[OF entry_parts(1)]]
  have R: "wpub_restore TYPE('l) n mk ?cid z \<le> SPECT
      (emb (\<lambda>x. wpub_observe x = grid_public n A s \<and> wpub_layout n x) (lift_acost ((3*n+1) *m Kentry)))"
    if yes: "\<exists>r. grid_core_answer G.C G.rN G.edgeweight = Some r \<and> wpub_finish_rel G.rN z r" for z
  proof -
    obtain r where r: "grid_core_answer G.C G.rN G.edgeweight = Some r" "wpub_finish_rel G.rN z r"
      using yes by blast
    have obs: "wpub_observe z = Some r" "fst z \<in> {1,3}"
      "fst z=3 \<Longrightarrow> length (fst (snd z)) = length ns"
      "fst z=3 \<Longrightarrow> length (snd (snd z)) = length ns"
      using r(2) unfolding wpub_finish_rel_def by auto
    have restore: "rrestore n mk ?cid r = G.D.restore r"
      by (rule rrestore[OF G.D.compact_graph_axioms H(3)], erule H(6),
        unfold tcid(1), rule cid_nth[OF H(3)], erule H(4), assumption)
    have eq: "grid_public n A s = Some (rrestore n mk ?cid r)"
      by (simp only: grid_public_def solve_reachable_def V if_True dfs option.case prod.case Let_def
          rev_rev_ident r(1) option.map restore)
    have run: "simr (\<lambda>x y. wpub_observe x = y \<and> wpub_layout n x) (5 *m Kpub_rest)
        (trestore n mk ?cid r) (wpub_restore TYPE('l) n mk ?cid z)"
      by (rule wpub_restore_call_simr[OF obs(1,2) room(3,4) H(5) H(3)],
        erule H(4), erule H(6), erule obs(3), erule obs(4))
    show ?thesis unfolding eq
      by (rule simr_mono[OF run entry_parts(6), unfolded simr_def trestore_eq tick_simps])
  qed
  show ?thesis unfolding wpub_entry_valid_def vforget_ret_flat mop_free_def nres_bind_left_identity price
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF Q], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF D], hypsubst)
     apply (rule spec_bindK[OF C], rule R, assumption)
    using H(10) count by linarith
qed

text \<open>When the pre-check succeeds, its labels are correct, and a correct answer is unique, so
  they are the answer of the full search.\<close>

theorem entry_checked:
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l::len2)"
    and V: "valid_input n A s"
  shows "wpub_entry_checked TYPE('l) n (length A) s A \<le>
    SPECT (emb (\<lambda>z. wpub_observe z = grid_public n A s \<and> wpub_layout n z)
      (lift_acost ((precheck_time n (length A) +
        ((33*n + 37*length A + 27 + search_cost n A s) + 1)) *m Kentry)))"
proof -
  have pc: "4 * ((length A + 1) * (mag A + 1)) \<le> public_max n (length A) (mag A)"
    unfolding public_max_def add.assoc by (rule le_add1)
  note room = entry_room[OF fit]
  note P = entry_qc.precheck_spec[OF V refl room(3) le_less_trans[OF pc fit]]
  show ?thesis unfolding wpub_entry_checked_def mop_free_def nres_bind_left_identity
    apply (rule spec_bindK[OF P])
    subgoal premises Q for x
    proof -
      obtain hit mk lab where x: "x = (hit,mk,lab)" by (cases x) blast
      have L: "length mk = n" "length lab = n"
        and C: "hit \<Longrightarrow> correct_shortest_paths n A s (Distances (scan_labels mk lab))"
        using Q unfolding x qc_post_def prod.case by blast+
      have hit: "wpub_observe (3,mk,lab) = grid_public n A s \<and> wpub_layout n (3,mk,lab)" if h: hit
      proof
        obtain r where g: "grid_public n A s = Some r" using grid_public_correct(1) V by blast
        have "r = Distances (scan_labels mk lab)"
          by (rule correct_unique[OF grid_public_correct(2)[OF g] C[OF h]])
        then show "wpub_observe (3,mk,lab) = grid_public n A s"
          by (simp add: g wpub_observe_def wpub_project_def scan_labels_def)
        show "wpub_layout n (3,mk,lab)" by (simp add: wpub_layout_def L)
      qed
      show ?thesis unfolding x prod.case
        apply (rule spec_assertK[OF room(4)])
        apply (rule mif_K[OF _ _ entry_if])
        subgoal by (rule spec_retK, rule hit)
        subgoal by (rule entry_valid[OF fit V])
        done
    qed
    done
qed

theorem entry_bound:
  assumes fit: "public_max n (length A) (mag A) < max_snat LENGTH('l::len2)"
  shows "wpub_entry TYPE('l) n (length A) s A \<le>
    SPECT (emb (\<lambda>z. wpub_observe z = grid_public n A s \<and> wpub_layout n z) (lift_acost (public_time n A s *m Kentry)))"
proof -
  note P = simr_mono[OF wpub_input_simr[OF refl entry_room(2)[OF fit]] entry_parts(2),
    unfolded simr_def tinput_eq tick_simps]
  show ?thesis unfolding wpub_entry_def public_time_def
    apply (rule spec_bindK[OF P], hypsubst)
    apply (rule mif_K[OF _ _ entry_if])
    subgoal by (rule entry_checked[OF fit], assumption)
    subgoal by (rule spec_moreK[OF entry_reject], assumption, simp add: precheck_time_def)
    done
qed

ML_val \<open>if null (Thm_Deps.all_oracles @{thms grid_public_correct wfR2_Kentry})
  then () else error "Oracle in input-to-answer time or correctness"\<close>

end
