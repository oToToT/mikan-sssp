section \<open>Refining a pass on a table of exact sets\<close>
theory Batch_Pass_W
  imports "Mikan_Batch_Division.Batch_Remove_W"
begin

lemma removal_parts:
  "mop_array_nth_cost \<le> Kadvance" "mop_array_upd_cost \<le> Kadvance"
  "for_it_cost \<le> Kadvance" "for_exit_cost \<le> Kadvance"
  by (rule acost_le_trans_nat[OF _ advance_parts(2)], rule pass_costs)+

definition exact_table :: "nat set list \<Rightarrow> wexact_table \<Rightarrow> bool" where
  "exact_table zs table \<longleftrightarrow> length zs \<le> length table \<and>
    (\<forall>i<length zs. \<exists>vs. table!i = Some (vs,length vs) \<and> distinct vs \<and> set vs = zs!i)"

context band_ram
begin

abbreviation "body_at TY X \<equiv> wremove_body TY r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
    (visit_params X) N (batch_w (batch_exponent b)) mass"

abbreviation "removal_at TY X \<equiv> wremove TY r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
    (visit_params X) N (batch_w (batch_exponent b)) mass"

definition step_ok where
  "step_ok table n A old t i result acc \<longleftrightarrow>
    fst acc = table \<and> removal_ok n A old t i result (snd acc)"

lemma step_stop:
  assumes hit: "h \<noteq> None" and prior: "removal_ok n A old t i (U,cs,h) m"
  shows "removal_ok n A old t (Suc i) (advance_target X Z (U,cs,h)) m"
proof -
  have idle: "advance_target X Z (U,cs,h) = (U,cs,h)" by (rule spent_idle[OF disjI1[OF hit]])
  have p: "progress_ok n A old (Suc i) (U,cs,h) (fst m)"
    using prior unfolding removal_ok_def progress_ok_def prod.case by (meson le_SucI)
  have le: "visit_clock A t i (U,cs,h) \<le> visit_clock A t (Suc i) (U,cs,h)" by simp
  have a: "auxiliary_ok (visit_clock A t (Suc i) (U,cs,h)) (snd m)"
    using prior le unfolding removal_ok_def auxiliary_ok_def case_prod_unfold by (meson order_trans)
  show ?thesis unfolding idle removal_ok_def by (rule conjI[OF p a])
qed

end

context band_ram
begin

lemma active_step:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and b: "6 \<le> b" and Z: "Z \<in> set (targets X (2^batch_exponent b) A)"
    and data: "length mass = N" "Tm < length btab"
    and item: "i < length table" "table!i = Some (vs,length vs)" "distinct vs" "set vs = Z"
    and space: "length old + i < n"
    and prior: "removal_ok n A old t i (U,cs,None) ((y,False,ps,qs),aux)"
    and C: "bconst B" and clk: "visit_clock A t i (U,cs,None) \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "body_at TYPE('l) X i (table,(y,False,ps,qs),aux) \<le>
    SPECT (emb (step_ok table n A old t (Suc i) (advance_target X Z (U,cs,None)))
      (lift_acost (visit_allowance Z (visit_delta X A (U,cs,None) Z) *m Kadvance)))"
proof -
  obtain ts where h: "stored_history A cs ts U" "length ts \<le> i" "collected n U (old@ts) y"
    and aux: "auxiliary_ok (visit_clock A t i (U,cs,None)) aux"
    using prior unfolding removal_ok_def progress_ok_def prod.case fst_conv snd_conv by blast
  note call = process_bound[OF X inv A M b Z data item(3,4) h space aux C clk fit]
  let ?table = "table[i:=None]" and ?d = "visit_delta X A (U,cs,None) Z"
  have filled: "table!i \<noteq> None" using item(2) by simp
  have slot: "i < length ?table" "?table!i = None" using item(1) by simp_all
  have restore: "?table[i:=Some (vs,length vs)] = table" by (simp only: item(2)[symmetric] list_update_overwrite list_update_id)
  have eq: "visit_allowance Z ?d = 1+(process_cost Z ?d + (1+1))+1" by arith
  show ?thesis unfolding wremove_body_def prod.case eq
    apply (rule mif_K[OF _ _ advance_if], simp)
    apply (simp only: wforget_ret nres_bind_left_identity)
    apply (rule spec_bindK[OF extract_K[OF item(1) filled removal_parts(1)]], hypsubst)
    apply (simp only: item(2) option.sel prod.case)
    apply (rule spec_bindK[OF call])
    apply (rule spec_bindK[OF upd_K[OF slot removal_parts(2)]], hypsubst)
    by (rule spec_retK, simp only: step_ok_def fst_conv snd_conv restore)
qed

end

context band_ram
begin

lemma removal_iteration:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and b: "6 \<le> b" and Z: "Z \<in> set (targets X (2^batch_exponent b) A)"
    and data: "length mass = N" "Tm < length btab"
    and item: "i < length table" "table!i = Some (vs,length vs)" "distinct vs" "set vs = Z"
    and space: "length old + i < n" and prior: "step_ok table n A old t i result acc"
    and C: "bconst B" and clk: "visit_clock A t i result \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "body_at TYPE('l) X i acc \<le>
    SPECT (emb (step_ok table n A old t (Suc i) (advance_target X Z result))
      (lift_acost (visit_allowance Z (visit_delta X A result Z) *m Kadvance)))"
proof -
  obtain U cs h where res: "result = (U,cs,h)" by (cases result)
  obtain m where acc: "acc = (table,m)" and pr: "removal_ok n A old t i (U,cs,h) m"
    using prior unfolding step_ok_def res by (cases acc) auto
  obtain y stop ps qs aux where m: "m = ((y,stop,ps,qs),aux)" by (cases m) auto
  have cond: "stop_ok U h (stop,ps,qs)" using pr unfolding m removal_ok_def progress_ok_def prod.case fst_conv snd_conv by blast
  show ?thesis
  proof (cases h)
    case None
    have go: "stop = False" using cond unfolding None stop_ok_def by simp
    show ?thesis unfolding res None acc m go
      by (rule active_step[OF X inv A M b Z data item space pr[unfolded None m go] C clk[unfolded res None] fit])
  next
    case (Some S)
    have stop: "stop = True" using cond unfolding Some stop_ok_def by simp
    have hit: "h \<noteq> None" using Some by simp
    note st = step_stop[OF hit pr, where X=X and Z=Z]
    have cost: "visit_allowance Z j = (4 * G.vol Z + 51 + (2*seed_rate+1)*j)+1" for j by arith
    show ?thesis unfolding res acc m stop wremove_body_def prod.case
      apply (subst cost, rule mif_K[OF _ _ advance_if])
      apply (rule spec_retK)
      unfolding step_ok_def fst_conv snd_conv
      by (rule conjI[OF refl st[unfolded m stop]]) simp
  qed
qed

end

context band_ram
begin

abbreviation "exact_targets X A \<equiv> targets X (2^batch_exponent b) A"

lemma target_list_size:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
  shows "sum_list (map G.vol (exact_targets X A)) \<le> G.vol A" "length (exact_targets X A) \<le> G.vol A"
proof -
  let ?zs = "exact_targets X A"
  show mass: "sum_list (map G.vol ?zs) \<le> G.vol A"
    using targets_mass[where R=UNIV and X=X and t="2^batch_exponent b", OF subset_trans[OF A X]] by simp
  have p: "1 \<le> G.vol Z" if "Z \<in> set ?zs" for Z
  proof -
    have "G.vol X < 2^(2^batch_exponent b+1) * G.vol Z" using target_compact[OF X inv A that] by blast
    then show ?thesis by (cases "G.vol Z") auto
  qed
  have count: "length ys = sum_list (map (\<lambda>_. 1::nat) ys)" for ys :: "nat set list" by (induction ys) auto
  have "length ?zs = sum_list (map (\<lambda>_. 1::nat) ?zs)" by (rule count)
  also have "\<dots> \<le> sum_list (map G.vol ?zs)" by (rule sum_list_mono, rule p, assumption)
  also have "\<dots> \<le> G.vol A" by (rule mass)
  finally show "length ?zs \<le> G.vol A" .
qed

abbreviation "pass_inv_at table n X A old t i \<equiv>
  step_ok table n A old t i (run_targets X (take i (exact_targets X A)) A)"

lemma initial_step:
  assumes st: "collected n A old y" and aux: "auxiliary_ok t aux"
  shows "pass_inv_at table n X A old t 0 (table,(y,False,[],[]),aux)"
  unfolding step_ok_def removal_ok_def progress_ok_def fst_conv snd_conv take_0 remove_batch.simps prod.case
  by (intro conjI refl exI[of _ "[]"] stored_history.start) (simp_all add: stop_ok_def spent_mass_def st aux)

lemma pass_clock_cap:
  assumes A: "A \<subseteq> V" and clk: "t + 18*G.vol A \<le> B" and i: "i \<le> G.vol A"
  shows "visit_clock A t i result \<le> B"
  using clk i spent_cap[of A result] by arith

end
context band_ram
begin

theorem remove_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and M: "0 < G.vol X" and b: "6 \<le> b"
    and data: "length mass = N" "Tm < length btab"
    and table: "exact_table (exact_targets X A) table"
    and space: "length old + length (exact_targets X A) \<le> n"
    and st: "collected n A old y" and aux: "auxiliary_ok t aux"
    and C: "bconst B" and clk: "t + 18*G.vol A \<le> B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
      "n < max_snat LENGTH('l)"
  shows "removal_at TYPE('l) X (length (exact_targets X A)) (table,(y,False,[],[]),aux) \<le>
    SPECT (emb (step_ok table n A old t (length (exact_targets X A)) (run_targets X (exact_targets X A) A))
      (lift_acost (((2*seed_rate+58)*G.vol A + 1) *m Kadvance)))"
proof -
  let ?zs = "exact_targets X A"
  let ?I = "pass_inv_at table n X A old t"
  let ?c = "\<lambda>i. visit_allowance (?zs!i) (pass_increment X A ?zs i)"
  note len = target_list_size[OF X inv A]
  note AV = subset_trans[OF A X]
  have f: "length ?zs < max_snat LENGTH('l)" using fit(3) space by arith
  have loop: "removal_at TYPE('l) X (length ?zs) (table,(y,False,[],[]),aux) \<le>
    SPECT (emb (?I (length ?zs)) (lift_acost ((sum_list (map (loop_allowance X A ?zs) [0..<length ?zs]) + 1) *m Kadvance)))"
    unfolding wremove_def
  proof (rule wfor_nrule[OF zero_le f, where I="?I" and C="\<lambda>i. ?c i *m Kadvance"])
    show "?I 0 (table,(y,False,[],[]),aux)" by (rule initial_step[OF st aux])
    show "wfR2 (?c i *m Kadvance)" for i by (rule wfR2_costmult[OF wfR2_Kadvance])
    show "?c i *m Kadvance + for_it_cost \<le> loop_allowance X A ?zs i *m Kadvance" for i
      unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl removal_parts(3)])
    show "for_exit_cost \<le> Kadvance" by (rule removal_parts(4))
  next
    fix i m assume "0 \<le> i" and i: "i < length ?zs" and prior: "?I i m"
    have cap: "length old + i < n" using space i by arith
    have ix: "i < length table" using table i unfolding exact_table_def by (meson less_le_trans)
    obtain vs where v: "table!i = Some (vs,length vs)" "distinct vs" "set vs = ?zs!i"
      using table i unfolding exact_table_def by blast
    note clock = pass_clock_cap[OF AV clk order_trans[OF less_imp_le[OF i] len(2)]]
    show "body_at TYPE('l) X i m \<le> SPECT (emb (?I (Suc i)) (lift_acost (?c i *m Kadvance)))"
      unfolding take_Suc_conv_app_nth[OF i] run_snoc
      by (rule removal_iteration[OF X inv A M b nth_mem[OF i] data ix v cap prior C clock fit])
  qed
  have all: "take (length ?zs) ?zs = ?zs" by simp
  show ?thesis by (rule spec_moreK[OF loop[unfolded all] sum_loop_limits[where X=X, OF AV len]])
qed

lemmas wremove_llvm =
  llvm_costed_refinement[OF wremove_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] remove_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wremove_llvm wfR2_Kadvance})
  then () else error "Unexpected oracle in the batch of removals"
\<close>
end
