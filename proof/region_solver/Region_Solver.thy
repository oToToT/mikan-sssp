section \<open>Correctness and time of the recursive solver with shared working memory\<close>
theory Region_Solver
  imports "Mikan_Region_Rec.Region_Rec_W"
begin
hide_const (open) Correctness.cost

lemma charge_region_call:
  assumes b: "m \<le> SPECT (emb P (lift_acost ((t-1) *m Kregion)))" and t: "1\<le>t"
  shows "NREST.consume m (cost ''call'' 1) \<le> SPECT (emb P (lift_acost (t *m Kregion)))"
proof -
  have price: "NREST.consume m (cost ''call'' 1) \<le>
       SPECT (emb P (lift_acost (cost ''call'' 1 + (t-1) *m Kregion)))"
    unfolding lift_acost_propagate lift_acost_cost one_enat_def
    by (subst consume_emb[symmetric])
       (rule consume_mono_ecost[OF order_refl b[unfolded lift_acost_propagate lift_acost_cost one_enat_def]])
  have fee: "cost ''call'' 1 + (t-1) *m Kregion \<le> (1+(t-1)) *m Kregion"
    by (subst costmult_add_left, rule acost_add_mono_nat[OF _ acost_le_refl])
       (simp only: costmult_one region_parts(3))
  show ?thesis using spec_weaken[OF price fee] by (simp only: le_add_diff_inverse[OF t])
qed

abbreviation "recursive_entry TY \<equiv> wregion_arg (wregion TY)"

context word_rows
begin

abbreviation "call_post c t y \<equiv> node_reply N (solver_graph c) (solver_data c t) y"
abbreviation "call_ticket TY c k mode X incoming \<equiv>
  prepaid (recursive_entry TY) Kregion (work_credit c) (solver_state c) X incoming
     (solver_model c k mode X incoming) (region_price c k X incoming)"

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int" and TY :: "'l::len2 itself"
  assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2 \<le> c u v" and fit: "work_max c < max_snat LENGTH('l)"
begin

lemma state_later:
  assumes st: "solver_state c p env"
  shows "solver_state c (p+t) env"
proof -
  have m: "increasing_memory (solver_data c)" by (rule solver_data_mono[OF low fit], assumption)
  show ?thesis by (rule node_memory_mono[where R="solver_data c" and p=p], rule update_mem[OF m], assumption+, rule le_add1, rule st)
qed

context
  fixes k incoming p :: nat and mode :: bool and X :: "nat set"
  assumes X: "X\<subseteq>V" and branch: "mode \<or> \<not>grid_enabled X"
    and incoming: "1\<le>incoming" "call_inv edges c X incoming"
    and fuel: "region_mass X+incoming < Suc k"
    and child: "\<And>Y e on. Y\<subseteq>V \<Longrightarrow> on \<or> \<not>grid_enabled Y \<Longrightarrow> 1\<le>e \<Longrightarrow> call_inv edges c Y e \<Longrightarrow>
                   region_mass Y+e < k \<Longrightarrow> call_ticket TYPE('l) c k on Y e"
    and budget: "p+region_price c (Suc k) X incoming \<le> work_credit c"
begin

abbreviation "price \<equiv> region_price c (Suc k) X incoming"
abbreviation "res \<equiv> solver_model c (Suc k) mode X incoming"
abbreviation "vs \<equiv> scheduled_vertices X"
abbreviation "clips \<equiv> min incoming (4*length vs)"
abbreviation "stops \<equiv> length vs \<le> 16 \<or> clips < 2"
abbreviation "return_to \<equiv> call_post c (p+price) res"
abbreviation "trial \<equiv> scheduled_trial c vs"

lemma step_room:
  assumes ne: "vs \<noteq> []" and mem: "solver_state c p env"
  shows "trial_price X + 32 \<le> price \<and>
      (trial=potential_ops.GMore \<longrightarrow> \<not>stops \<longrightarrow>
        wsplit_action TYPE('l) (recursive_entry TYPE('l)) vs (length vs) clips env \<le>
          SPECT (emb return_to (lift_acost (after_trial X price *m Kregion))))"
proof (cases "trial=potential_ops.GMore \<and> \<not>stops")
  case False
  have leaf: "trial \<noteq> potential_ops.GMore \<or> card X \<le> 16 \<or> min incoming (4*card X) < 2"
    using False unfolding region_list(2)[OF X] by blast
  have one: "0<length vs" by (unfold length_greater_0_conv, rule ne)
  have bill: "price = clock_unit * (17 * region_mass X) + clock_entry" by (rule clock_leaf[OF low leaf], assumption)
  have "trial_price X + 32 \<le> price" unfolding bill
    using one region_list(3)[OF X] unfolding distrib_left by linarith
  then show ?thesis using False by blast
next
  case True
  have go: "trial=potential_ops.GMore" and d: "2\<le>clips" "clips=min incoming (4*card X)"
    and many: "16<card X" using True region_list(2)[OF X] by auto
  have nz: "X\<noteq>{}" using many by auto
  have d4: "clips\<le>4*card X" by (rule order_trans[OF min.cobounded2], simp only: region_list(2)[OF X])
  have cred: "region_mass X+clips\<le>k" using fuel min.cobounded1[of incoming "4*length vs"] by arith
  have inv: "call_inv edges c X clips" using incoming(2) unfolding d(2) call_inv_def min_def by auto
  have children: "all_prepaid (recursive_entry TYPE('l)) Kregion (work_credit c)
     (solver_state c) (next_model c k X) (price_at c k) (region_requests c X clips)"
  proof (unfold all_prepaid_def, intro ballI, clarify)
    fix Y e assume m: "(Y,e)\<in>set (region_requests c X clips)"
    have "call_inv edges c Y e \<and> Y\<subseteq>X \<and> 1\<le>e \<and> region_mass Y+e < region_mass X+clips"
      using bspec[OF clock_requests(1)[OF low X nz inv d(1) d4] m] by simp
    then have ys: "Y\<subseteq>X" "1\<le>e" "call_inv edges c Y e" "region_mass Y+e<k" using cred by auto
    have on: "grid_enabled X \<or> \<not>grid_enabled Y" by (cases "grid_enabled X", rule disjI1, assumption, rule disjI2, rule sub_small[OF X ys(1)], assumption)
    show "prepaid (recursive_entry TYPE('l)) Kregion (work_credit c) (solver_state c)
       Y e (next_model c k X Y e) (price_at c k (Y,e))"
      unfolding fst_conv snd_conv by (rule child[OF subset_trans[OF ys(1) X] on ys(2,3,4)])
  qed
  show ?thesis by (intro conjI impI,
    (rule split_from_clock[OF low fit X nz inv d many go branch cred region_parts(1) wfR2_Kregion children budget mem],
      assumption)+)
qed

lemma use_trial:
  assumes ne: "vs \<noteq> []" and got: "try_post c X p ((bad,ls,env),success)"
  shows "MIf bad (RETURN (False,ls,env))
      (MIf success (RETURN (True,ls,env))
         (MIf stops (RETURN (False,ls,env))
           (wsplit_action TYPE('l) (recursive_entry TYPE('l)) vs (length vs) clips env))) \<le>
     SPECT (emb return_to (lift_acost ((((after_trial X price + 1)+1)+1) *m Kregion)))"
proof -
  have trial: "(if bad then potential_ops.GNeg else if success then potential_ops.GDone ls
       else potential_ops.GMore) = trial" and m: "solver_state c p env"
    using got unfolding prod.case wgs_run_observe_def by blast+
  have later: "solver_state c (p+price) env" by (rule state_later[OF m])
  note run = conjunct2[OF step_room[OF ne m]]
  have neg: "bad \<Longrightarrow> return_to (False,ls,env)"
    by (simp only: node_reply_def prod.case later model_step[OF branch] Let_def if_not_P[OF ne]
         trial[symmetric] if_True potential_ops.gres.case mround_result_def if_False)
  have yes: "\<not>bad \<Longrightarrow> success \<Longrightarrow> return_to (True,ls,env)"
    by (simp only: node_reply_def prod.case later model_step[OF branch] Let_def if_not_P[OF ne]
         trial[symmetric] if_True potential_ops.gres.case mround_result_def if_False)
  have no: "\<not>bad \<Longrightarrow> \<not>success \<Longrightarrow> stops \<Longrightarrow> return_to (False,ls,env)"
    by (simp only: node_reply_def prod.case later model_step[OF branch] Let_def if_not_P[OF ne]
         trial[symmetric] if_True potential_ops.gres.case mround_result_def if_False)
  show ?thesis
    apply (rule mif_K[OF _ _ region_parts(9)])
     apply (rule spec_retK, rule neg, assumption)
    apply (rule mif_K[OF _ _ region_parts(9)])
     apply (rule spec_retK, rule yes, assumption+)
    apply (rule mif_K[OF _ _ region_parts(9)])
     apply (rule spec_retK, rule no, assumption+)
    by (rule run[rule_format], simp only: trial[symmetric] if_False, assumption)
qed

lemma do_nonempty:
  assumes ne: "vs \<noteq> []" and env: "solver_state c p w"
  shows "wregion_nonempty TYPE('l) (recursive_entry TYPE('l)) vs (length vs) incoming w \<le>
     SPECT (emb return_to (lift_acost ((price-3) *m Kregion)))"
proof -
  have sz: "16 < max_snat LENGTH('l)" "4*length vs < max_snat LENGTH('l)"
    by (rule trial_fits[OF low fit X], assumption)+
  note more = conjunct1[OF step_room[OF ne env]]
  have run: "wregion_try TYPE('l) vs (length vs) w \<le>
     SPECT (emb (try_post c X p) (lift_acost (trial_price X *m Kregion)))"
    by (rule wregion_try_bound[OF low fit X env], assumption)
  show ?thesis unfolding wregion_nonempty_def mop_free_def nres_bind_left_identity
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wregion_test_bound[OF sz]], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF run, where b="((after_trial X price+1)+1)+1"])
     subgoal premises m for _ r
     proof -
       obtain bad ls state success where r: "r=((bad,ls,state),success)" by (cases r) auto
       show ?thesis unfolding r prod.case by (rule use_trial[OF ne m[unfolded r]])
     qed
    using more by arith
qed

lemma empty_return:
  assumes emp: "vs=[]" and mem: "solver_state c p w"
  shows "doN { ls \<leftarrow> wmsetup_labels TYPE('l) 0; RETURN (True,ls,w) } \<le>
     SPECT (emb return_to (lift_acost ((price-3) *m Kregion)))"
proof -
  note z = spec_oneK[OF wmsetup_labels_spec[where 'l='l and n=0] region_parts(11)]
  have later: "solver_state c (p+price) w" by (rule state_later[OF mem])
  have result: "res=Return []" unfolding model_step[OF branch] Let_def emp by simp
  show ?thesis
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF z], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: node_reply_def prod.case mround_result_def if_True replicate_0 result later)
    by arith
qed

lemma regional_call:
  assumes mem: "solver_state c p w"
  shows "recursive_entry TYPE('l) vs (length vs) incoming w \<le>
     SPECT (emb (\<lambda>(xs,ok,ls,y). xs=vs \<and> mround_result (ok,ls)=res \<and> solver_state c (p+price) y)
         (lift_acost (price *m Kregion)))"
proof -
  have follow: "MIf (length vs=0)
       (doN { ls \<leftarrow> wmsetup_labels TYPE('l) 0; RETURN (True,ls,w) })
       (wregion_nonempty TYPE('l) (recursive_entry TYPE('l)) vs (length vs) incoming w) \<le>
     SPECT (emb return_to (lift_acost (((price-3)+1) *m Kregion)))"
    unfolding length_0_conv
    apply (rule mif_K[OF _ _ region_parts(9)])
     apply (rule empty_return[OF _ mem], assumption)
    by (rule do_nonempty[OF _ mem], assumption)
  show ?thesis unfolding wregion_arg_def
    apply (subst wregion_unfold)
    apply (rule charge_region_call)
     unfolding wregion_body_def prod.case
     apply (rule spec_moreK)
      apply (rule spec_bindK[OF specc2_K[OF region_parts(10)]], hypsubst)
      apply (rule spec_bindK[OF follow, where b=0])
      subgoal premises m for _ r
      proof -
        obtain ok ls env where r: "r=(ok,ls,env)" by (cases r)
        show ?thesis unfolding r by (rule spec_retK, use m in \<open>simp only: r node_reply_def prod.case\<close>)
      qed
    by arith+
qed

end

lemma pay_recursion:
  assumes X: "X\<subseteq>V" and branch: "mode \<or> \<not>grid_enabled X" and incoming: "1\<le>incoming" "call_inv edges c X incoming"
    and fuel: "region_mass X+incoming < k"
  shows "call_ticket TYPE('l) c k mode X incoming"
  using assms
proof (induction k arbitrary: X mode incoming)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case unfolding prepaid_def Let_def
    apply (intro allI impI)
    apply (rule regional_call[OF Suc.prems])
    by (rule Suc.IH, assumption+)
qed

abbreviation "root_input env \<equiv> ([0..<N],N,4*N,env)"
abbreviation "root_post \<equiv> (\<lambda>(xs,ok,ls,y). xs=[0..<N] \<and> mround_result (ok,ls)=grid_solve c \<and>
                   solver_state c (1 + scale_time volume) y)"

theorem solver_bound:
  assumes init: "solver_state c 1 env"
  shows "wregion TYPE('l) (root_input env) \<le>
     SPECT (emb root_post (lift_acost (scale_time volume *m Kregion)))"
proof -
  let ?k = "Suc (volume+4*N)"
  let ?t = "region_price c ?k V (4*N)"
  have paid: "?t \<le> scale_time volume" by (rule clock_root[OF low], assumption)
  have enough: "1 + ?t \<le> work_credit c" using paid credit_bounds(3)[of c] by linarith
  have d: "1\<le>4*N" using npos by arith
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have ticket: "call_ticket TYPE('l) c ?k True V (4*N)"
    by (rule pay_recursion[OF subset_refl _ d inv], simp_all)
  have order: "scheduled_vertices V = [0..<N]" by (simp add: lessThan_atLeast0)
  have len: "length [0..<N]=N" by simp
  note root = ticket[unfolded prepaid_def Let_def, rule_format, of 1 env, OF enough init]
  note run = root[unfolded wregion_arg_def order len solver_model_def if_True]
  have m: "increasing_memory (solver_data c)" by (rule solver_data_mono[OF low fit], assumption)
  have later: "solver_state c (1+?t) y \<Longrightarrow> solver_state c (1+scale_time volume) y" for y
    by (rule node_memory_mono[where R="solver_data c" and p="1+?t"], rule update_mem[OF m], assumption+, rule add_left_mono[OF paid], assumption)
  show ?thesis
    apply (rule spec_postK[OF spec_moreK[OF run paid]])
    subgoal for r by (cases r, simp only: prod.case, blast intro: later)
    done
qed

lemmas solver_llvm = llvm_costed_refinement[OF wregion_hnr solver_bound]

ML_val \<open>if null (Thm_Deps.all_oracles @{thms solver_llvm}) then () else error "Oracle"\<close>

end
end

end
