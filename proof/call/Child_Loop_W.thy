section \<open>The callback loop with a separate charge for each child\<close>
theory Child_Loop_W
  imports Child_Step_W
begin

hide_const (open) Correctness.cost

fun ret_of :: "mresult \<Rightarrow> int list" where
  "ret_of (Return ys) = ys"
| "ret_of NegCycle = []"


primrec rsolve_kids :: "(nat list \<Rightarrow> nat \<Rightarrow> 'v::mag \<Rightarrow> (mresult \<times> 'v::mag) tick) \<Rightarrow> (nat list \<times> nat) list \<Rightarrow> 'v::mag \<Rightarrow>
    (mresult list \<times> 'v::mag) tick" where
  "rsolve_kids solve [] W = tret ([], W)"
| "rsolve_kids solve (z # zs) W = do {
     a \<leftarrow> solve (fst z) (snd z) W;
     rs \<leftarrow> rsolve_kids solve zs (snd a);
     step 1 (fst a # fst rs, snd rs) }"

lemma rsolve_kids_len: "length (fst (tval (rsolve_kids solve ks W))) = length ks"
  by (induction ks arbitrary: W) simp_all

lemma wbsolve_zip_snoc:
  "length xs = length ys \<Longrightarrow> zip (xs @ [x]) (ys @ [y]) = zip xs ys @ [(x,y)]"
  by (induction xs arbitrary: ys) (case_tac ys; simp_all)+

lemma rsolve_kids_snoc:
  shows "tval (rsolve_kids solve (ks @ [z]) W) =
    (fst (tval (rsolve_kids solve ks W)) @ [fst (tval (solve (fst z) (snd z) (snd (tval (rsolve_kids solve ks W)))))],
     snd (tval (solve (fst z) (snd z) (snd (tval (rsolve_kids solve ks W))))))"
    "ttime (rsolve_kids solve (ks @ [z]) W) = ttime (rsolve_kids solve ks W)
      + ttime (solve (fst z) (snd z) (snd (tval (rsolve_kids solve ks W)))) + 1"
  by (induction ks arbitrary: W) (simp_all add: add_ac)

abbreviation "wbsk_run solve ks W i \<equiv> rsolve_kids solve (take i ks) W"
abbreviation "wbsk_value solve ks W i \<equiv> tval (wbsk_run solve ks W i)"
abbreviation "wbsk_call solve ks W i \<equiv> solve (fst (ks ! i)) (snd (ks ! i)) (snd (wbsk_value solve ks W i))"

definition wbsk_children :: "(nat list \<times> nat) list \<Rightarrow> mresult list \<Rightarrow> (nat list \<times> int list) list" where
  "wbsk_children ks rs = zip (map fst ks) (map ret_of rs)"

lemma wbsk_value_suc:
  "i < length ks \<Longrightarrow>
    wbsk_value solve ks W (Suc i) =
      (fst (wbsk_value solve ks W i) @ [fst (tval (wbsk_call solve ks W i))],
       snd (tval (wbsk_call solve ks W i)))"
  by (simp only: take_Suc_conv_app_nth rsolve_kids_snoc)

lemma wbsk_children_length [simp]:
  "length (wbsk_children (take i ks) (fst (wbsk_value solve ks W i))) = length (take i ks)"
  by (simp add: wbsk_children_def rsolve_kids_len)

lemma wbsk_children_snoc:
  assumes i: "i < length ks"
  shows "wbsk_children (take (Suc i) ks) (fst (wbsk_value solve ks W (Suc i))) =
     wbsk_children (take i ks) (fst (wbsk_value solve ks W i)) @
       [(fst (ks ! i), ret_of (fst (tval (wbsk_call solve ks W i))))]"
  apply (simp only: wbsk_value_suc[OF i] fst_conv)
  unfolding take_Suc_conv_app_nth[OF i] wbsk_children_def
  by (simp only: map_append list.map, rule wbsolve_zip_snoc) (simp add: rsolve_kids_len)

lemma wbsk_value_append:
  "fst (tval (rsolve_kids solve (xs @ ys) W)) =
     fst (tval (rsolve_kids solve xs W)) @ fst (tval (rsolve_kids solve ys (snd (tval (rsolve_kids solve xs W)))))"
  by (induction xs arbitrary: W) simp_all

lemma wbsk_has_failure:
  assumes "NegCycle \<in> set (fst (wbsk_value solve ks W n))"
  shows "NegCycle \<in> set (fst (tval (rsolve_kids solve ks W)))"
proof -
  have "NegCycle \<in> set (fst (tval (rsolve_kids solve (take n ks @ drop n ks) W)))"
    using assms by (simp only: wbsk_value_append set_append Un_iff) blast
  then show ?thesis unfolding append_take_drop_id .
qed

definition wbsk_auth_inv :: "(nat \<Rightarrow> 'v::mag \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    (nat list \<Rightarrow> nat \<Rightarrow> 'v::mag \<Rightarrow> (mresult \<times> 'v::mag) tick) \<Rightarrow>
    (nat list \<times> nat) list \<Rightarrow> 'v::mag \<Rightarrow> nat \<Rightarrow> 'w wbsolve_kid_state \<Rightarrow> bool" where
  "wbsk_auth_inv Q F solve ks W i s \<longleftrightarrow> (case s of (ok, fail_idx, todo, out, wm) \<Rightarrow>
    let q = (if ok then i else fail_idx);
        r0 = wbsk_value solve ks W q
    in todo = replicate i None @ drop i (wbsolve_rows ks) \<and>
       (\<not> ok \<longrightarrow> q < i \<and> fst (tval (wbsk_call solve ks W q)) = NegCycle) \<and>
       NegCycle \<notin> set (fst r0) \<and>
       out = cp_children_of (wbsk_children (take q ks) (fst r0)) @ replicate (length ks - q) None \<and>
       (if ok then Q i (snd r0) wm else F q wm))"

definition wbsk_auth_result :: "(nat \<Rightarrow> 'v::mag \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    (nat list \<Rightarrow> nat \<Rightarrow> 'v::mag \<Rightarrow> (mresult \<times> 'v::mag) tick) \<Rightarrow>
    (nat list \<times> nat) list \<Rightarrow> 'v::mag \<Rightarrow> bool \<times> cp_children \<times> 'w \<Rightarrow> bool" where
  "wbsk_auth_result Q F solve ks W s \<longleftrightarrow> (case s of (ok, out, wm) \<Rightarrow>
    let a = tval (rsolve_kids solve ks W) in
    if ok then NegCycle \<notin> set (fst a) \<and> out = cp_children_of (wbsk_children ks (fst a))
                  \<and> Q (length ks) (snd a) wm
    else NegCycle \<in> set (fst a) \<and> out = [] \<and>
       (\<exists>j<length ks. NegCycle \<notin> set (fst (wbsk_value solve ks W j)) \<and>
             fst (tval (wbsk_call solve ks W j)) = NegCycle \<and> F j wm))"

lemma wbsk_auth_finish_spec:
  assumes n: "length ks < max_snat LENGTH('l::len2)" and K: "Kbsolve \<le> C"
    and I: "wbsk_auth_inv Q F solve ks W (length ks) (ok,f,todo,out,wm)"
  shows "(doN { mop_oarray_free todo;
     MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }) })
      \<le> SPECT (emb (wbsk_auth_result Q F solve ks W) (lift_acost ((2 * length ks + 3) *m C)))"
proof -
  let ?P = "wbsk_auth_result Q F solve ks W"
  let ?n = "length ks"
  let ?M = "MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) })"
  let ?v = "wbsk_value solve ks W"
  have O: "todo = replicate ?n None" using I by (simp add: wbsk_auth_inv_def Let_def)
  have U: "mop_oarray_free todo \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m C)))"
    unfolding O by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  have N: "mop_oarray_new 0 \<le> SPECT (emb (\<lambda>r. r = ([]::cp_children)) (lift_acost (1 *m C)))"
  proof -
    have B: "cost'_narray_new 1 \<le> C" by (rule acost_le_trans_nat[OF Kbsolve_parts(2) K])
    have A: "mop_oarray_new 0 \<le> SPECT
      (emb (\<lambda>r. r = replicate 0 (None::cp_child option)) (lift_acost ((0 + 1) *m C)))"
      by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF B]])
    show ?thesis using A by simp
  qed
  have Q: "?M \<le> SPECT (emb ?P (lift_acost (((2 * ?n + 2) + 1) *m C)))"
  proof (rule mif_K[OF _ _ acost_le_trans_nat[OF Kbsolve_parts(3) K]])
    assume T: ok
    have P: "?P (True,out,wm)" using I T by (simp add: wbsk_auth_inv_def wbsk_auth_result_def Let_def)
    show "RETURN (True,out,wm) \<le> SPECT (emb ?P (lift_acost ((2 * ?n + 2) *m C)))"
      by (rule spec_retK) (rule P)
  next
    assume T: "\<not> ok"
    let ?ks' = "wbsk_children (take f ks) (fst (?v f))"
    have f: "f < ?n" and out: "out = cp_children_of ?ks' @ replicate (?n - f) None"
      and Neg: "fst (tval (wbsk_call solve ks W f)) = NegCycle"
      and First: "NegCycle \<notin> set (fst (?v f))" and R': "F f wm"
      using I T by (simp_all add: wbsk_auth_inv_def Let_def)
    have Prefix: "NegCycle \<in> set (fst (?v (Suc f)))"
      by (simp add: wbsk_value_suc[OF f] Neg)
    have Neg': "NegCycle \<in> set (fst (tval (rsolve_kids solve ks W)))" by (rule wbsk_has_failure[OF Prefix])
    have ff: "f < max_snat LENGTH('l)" by (rule less_trans[OF f n])
    have L: "length ?ks' = f" using f by simp
    have Free: "wb_free_children TYPE('l) f out \<le> SPECT
       (emb (\<lambda>r. r = ()) (lift_acost ((2*f+1) *m C)))"
      unfolding out by (rule spec_weaken[OF wb_free_children_padded[OF ff L]
        costmult_mono_right[OF acost_le_trans_nat[OF Kbsolve_parts(1) K]]])
    have P: "?P (False,[],wm)"
      unfolding wbsk_auth_result_def prod.case Let_def if_False
      by (simp only: prod.case Let_def if_False simp_thms; intro conjI exI[where x=f] Neg' Neg First R' f)
    show "doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }
       \<le> SPECT (emb ?P (lift_acost ((2 * ?n + 2) *m C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF Free])
       apply (rule spec_bindK[OF N], hypsubst)
       apply (rule spec_retK[where n=0], rule P)
      using f by presburger
  qed
  show ?thesis
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF U])
     apply (rule Q)
    by presburger
qed

abbreviation "wbsk_weighted Q F solve H cost_at ks W \<equiv>
    \<forall>i<length ks. \<forall>wm. NegCycle \<notin> set (fst (wbsk_value solve ks W i)) \<longrightarrow>
      Q i (snd (wbsk_value solve ks W i)) wm \<longrightarrow>
       H (fst (ks ! i)) (length (fst (ks ! i))) (snd (ks ! i)) wm \<le> SPECT
         (emb (\<lambda>(vs',ok,ls,w'). vs' = fst (ks ! i) \<and> mround_result (ok,ls) = fst (tval (wbsk_call solve ks W i))
              \<and> (if ok then Q (Suc i) (snd (wbsk_value solve ks W (Suc i))) w' else F i w'))
           (lift_acost (cost_at i)))"

lemma wbsk_weighted_step_spec:
  assumes i: "i < length ks" and C: "Kbsolve \<le> C"
    and R: "wbsk_auth_inv Q F solve ks W i s" and H: "wbsk_weighted Q F solve H cost_at ks W"
  shows "wbsolve_kid_step TYPE('l::len2) H i s \<le> SPECT
    (emb (wbsk_auth_inv Q F solve ks W (Suc i)) (lift_acost (cost_at i + 4 *m C)))"
proof -
  obtain active f todo out wm where S: "s = (active,f,todo,out,wm)" by (cases s) auto
  let ?n = "length ks"
  let ?z = "ks ! i"
  let ?vs = "fst ?z"
  let ?e = "snd ?z"
  let ?entry = "(length ?vs,?vs,?e)"
  let ?P = "wbsk_value solve ks W"
  let ?O = "\<lambda>q. cp_children_of (wbsk_children (take q ks) (fst (?P q))) @ replicate (?n-q) None"
  let ?todo = "\<lambda>j. replicate j None @ drop j (wbsolve_rows ks)"
  let ?call = "wbsk_call solve ks W i"
  let ?a = "fst (tval ?call)"
  let ?C = "cost_at i + 4 *m C"
  have D: "todo = ?todo i" using R unfolding S wbsk_auth_inv_def prod.case Let_def by simp
  have il: "i < length (wbsolve_rows ks)" using i by simp
  note T = rnone_step[OF il]
  have I: "i < length todo" "todo ! i = Some ?entry" unfolding D using i T(1,2) by simp_all
  have todo': "todo[i := None] = ?todo (Suc i)" unfolding D by (rule T(3))
  show ?thesis
  proof (cases active)
    case False
    have X: "wbsolve_kid_step TYPE('l) H i (False,f,todo,out,wm) \<le> SPECT
       (emb (\<lambda>r. r = (False,f,todo[i := None],out,wm)) (lift_acost ?C))"
      by (rule spec_weaken[OF wbsolve_kid_inactive[OF I C, where a=0]]) (simp add: acost_le_add_left)
    have Y: "wbsk_auth_inv Q F solve ks W (Suc i) (False,f,todo[i := None],out,wm)"
      unfolding todo' using R by (simp add: S False wbsk_auth_inv_def Let_def)
    show ?thesis
      apply (simp only: S False)
      by (rule spec_postK[OF X]) (use Y in simp)
  next
    case True
    have O: "out = ?O i" using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have NW: "Q i (snd (?P i)) wm" using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have NR: "NegCycle \<notin> set (fst (?P i))"
      using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have J: "i < length out" "out ! i = None" using i unfolding O by (simp_all add: nth_append)
    let ?live = "Q (Suc i) (snd (?P (Suc i)))"
    let ?post = "\<lambda>w'. if ?a = NegCycle then F i w' else ?live w'"
    have Call0: "H ?vs (length ?vs) ?e wm \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?vs \<and> mround_result (ok,ls) = ?a \<and> (if ok then ?live w' else F i w'))
         (lift_acost (cost_at i)))"
      using H i NW NR by blast
    have Call: "H ?vs (length ?vs) ?e wm \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?vs \<and> mround_result (ok,ls) = ?a \<and> ?post w')
         (lift_acost (cost_at i)))"
      by (rule spec_postK[OF Call0]) (auto simp: mround_result_def split: if_splits)
    have X: "wbsolve_kid_step TYPE('l) H i (True,f,todo,out,wm) \<le> SPECT
      (emb (\<lambda>r. \<exists>w'. ?post w' \<and>
            r = wbsolve_after i f (length ?vs) ?vs todo out ?a w') (lift_acost ?C))"
      by (rule wbsolve_kid_active_weighted[OF I J C]) (rule Call)
    have Y: "wbsk_auth_inv Q F solve ks W (Suc i) (wbsolve_after i f (length ?vs) ?vs todo out ?a w')"
      if R': "?post w'" for w'
    proof -
      show ?thesis
      proof (cases ?a)
        case NegCycle
        show ?thesis unfolding NegCycle wbsolve_after_def mresult.case
          using todo' NR O R' NegCycle by (simp add: wbsk_auth_inv_def Let_def)
      next
        case (Return ls)
        have E: "NegCycle \<notin> set (fst (?P (Suc i)))"
          using NR by (simp add: wbsk_value_suc[OF i] Return)
        let ?prefix = "cp_children_of (wbsk_children (take i ks) (fst (?P i)))"
        let ?row = "Some (length ?vs,?vs,ls)"
        have L: "length ?prefix = i" using i by simp
        have d: "?n-i = Suc (?n - Suc i)" using i by simp
        have A: "out[i := ?row] = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding O d replicate_Suc
          using list_update_length[of ?prefix None "replicate (?n - Suc i) None" ?row] L by simp
        have B: "?O (Suc i) = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding wbsk_children_snoc[OF i] Return ret_of.simps
          by (simp add: comp_def cp_child_of_def)
        have U: "out[i := ?row] = ?O (Suc i)" using A B by simp
        show ?thesis using todo' U E R'
          unfolding Return wbsolve_after_def mresult.case wbsk_auth_inv_def prod.case Let_def by simp
      qed
    qed
    show ?thesis
      apply (simp only: S True)
      by (rule spec_postK[OF X]) (use Y in blast)
  qed
qed

lemma wbsk_weighted_loop_spec:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (cost_at i)" "wfR2 C" and K: "Kbsolve \<le> C"
    and R: "Q 0 W wm" and H: "wbsk_weighted Q F solve H cost_at ks W"
  shows "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H)
      (True,0,wbsolve_rows ks,replicate n None,wm) \<le> SPECT
    (emb (wbsk_auth_inv Q F solve ks W n) (lift_acost
      (sum_list (map cost_at [0..<n]) + (5*n+1) *m C)))"
proof -
  let ?I = "wbsk_auth_inv Q F solve ks W"
  let ?step = "\<lambda>i. cost_at i + 4 *m C"
  have E: "for_it_cost \<le> C" "for_exit_cost \<le> C"
    by (rule acost_le_trans_nat[OF Kbsolve_loop_parts(1) K],
        rule acost_le_trans_nat[OF Kbsolve_loop_parts(2) K])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H)
      (True,0,wbsolve_rows ks,replicate n None,wm) \<le> SPECT
    (emb (?I n) (lift_acost (sum_list (map (\<lambda>i. ?step i + for_it_cost) [0..<n]) + for_exit_cost)))"
  proof (rule wfor_rule[OF zero_le n(2), where I="?I" and C="?step"])
    show "?I 0 (True,0,wbsolve_rows ks,replicate n None,wm)"
      using R n(1) by (simp add: wbsk_auth_inv_def wbsk_children_def)
    show "wfR2 (?step i)" for i using wf(1)[of i] wf(2) by (simp add: wfR2_costmult)
    fix i s assume "0 \<le> i" and i: "i < n" and I: "?I i s"
    have j: "i < length ks" using i unfolding n(1) .
    show "wbsolve_kid_step TYPE('l) H i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (?step i)))"
      by (rule wbsk_weighted_step_spec[where cost_at=cost_at and H=H, OF j K I H])
  qed
  have s: "?step i + for_it_cost \<le> cost_at i + 5 *m C" for i
  proof -
    have "?step i + for_it_cost \<le> ?step i + 1 *m C"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one E(1))
    also have "\<dots> = cost_at i + 5 *m C"
      by (simp only: add.assoc costmult_add_left[symmetric]) simp
    finally show ?thesis .
  qed
  have eq: "sum_list (map (\<lambda>i. cost_at i + 5 *m C) xs) =
      sum_list (map cost_at xs) + length xs *m (5 *m C)" for xs
  proof (induction xs)
    case Nil show ?case by simp
  next
    case (Cons x xs)
    let ?K = "5 *m C"
    have S: "Suc (length xs) *m ?K = length xs *m ?K + ?K"
      using costmult_add_left[of "length xs" 1 ?K] by (simp only: costmult_one Suc_eq_plus1)
    show ?case by (simp add: Cons.IH S add_ac)
  qed
  have e: "(5*n+1) *m C = n *m (5 *m C) + C"
    unfolding costmult_add_left costmult_assoc costmult_one by (simp only: mult.commute[of 5 n])
  have Price: "sum_list (map (\<lambda>i. ?step i + for_it_cost) [0..<n]) + for_exit_cost \<le>
      sum_list (map (\<lambda>i. cost_at i + 5 *m C) [0..<n]) + C"
    by (intro acost_add_mono_nat sum_list_acost_mono E(2) s)
  have Eq: "sum_list (map (\<lambda>i. cost_at i + 5 *m C) [0..<n]) + C =
      sum_list (map cost_at [0..<n]) + (5*n+1) *m C"
    unfolding e eq[of "[0..<n]"] by (simp add: add.assoc)
  show ?thesis by (rule spec_weaken[OF L Price[unfolded Eq]])
qed


theorem wbsolve_kids_weighted:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (cost_at i)" and R: "Q 0 W wm"
    and H: "wbsk_weighted Q F solve H cost_at ks W"
  shows "wbsolve_kids TYPE('l) H n (wbsolve_rows ks) wm \<le> SPECT
    (emb (wbsk_auth_result Q F solve ks W)
      (lift_acost (sum_list (map cost_at [0..<n]) + (8*n+5) *m Kbsolve)))"
proof -
  let ?P = "wbsk_auth_result Q F solve ks W"
  let ?I = "wbsk_auth_inv Q F solve ks W"
  let ?C = Kbsolve
  let ?t = "sum_list (map cost_at [0..<n])"
  have N: "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n (None::cp_child option))
    (lift_acost ((n+1) *m ?C)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kbsolve_parts(2)]])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H)
        (True,0,wbsolve_rows ks,replicate n None,wm) \<le> SPECT
    (emb (?I n) (lift_acost (?t + (5*n+1) *m ?C)))"
    by (rule wbsk_weighted_loop_spec[where cost_at=cost_at and H=H, OF n wf wfR2_Kbsolve acost_le_refl R H])
  have Finish: "(case s of (ok,f,todo,out,w') \<Rightarrow> doN { mop_oarray_free todo;
       MIf ok (RETURN (True,out,w'))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,w') }) })
        \<le> SPECT (emb ?P (lift_acost ((2*n+3) *m ?C)))"
    if IS: "?I n s" for s
  proof -
    obtain ok f todo out w' where S: "s = (ok,f,todo,out,w')" by (cases s) auto
    show ?thesis unfolding S prod.case n(1)
      by (rule wbsk_auth_finish_spec[OF n(2)[unfolded n(1)] acost_le_refl IS[unfolded S n(1)]])
  qed
  have V: "wbsolve_kids TYPE('l) H n (wbsolve_rows ks) wm \<le> SPECT
    (emb ?P (lift_acost ((n+1) *m ?C + ((?t + (5*n+1) *m ?C) + (2*n+3) *m ?C))))"
    unfolding wbsolve_kids_def
    apply (rule spec_bind[OF N], hypsubst)
    by (rule spec_bind[OF L], rule Finish, assumption)
  have e: "8*n+5 = (n+1) + ((5*n+1) + (2*n+3))" by presburger
  show ?thesis using V unfolding e costmult_add_left by (simp only: add_ac)
qed

text \<open>For the logical list of answers we can use a read-only lookup.
  The real callbacks are charged separately. They own the workspace,
  may change it at each step, and may stop at the first failing child.\<close>

definition kid_answers where
  "kid_answers S ks = map (\<lambda>z. S (set (fst z)) (snd z)) ks"

definition kid_result where
  "kid_result Q F S ks y \<longleftrightarrow> (case y of (ok,cs,wm) \<Rightarrow>
    if ok then NegCycle \<notin> set (kid_answers S ks) \<and>
       cs = cp_children_of (wbsk_children ks (kid_answers S ks)) \<and> Q (length ks) wm
    else NegCycle \<in> set (kid_answers S ks) \<and> cs = [] \<and> F wm)"

abbreviation "kid_post Q F S ks i \<equiv> \<lambda>(vs,ok,ls,w'). vs = fst (ks ! i) \<and>
   mround_result (ok,ls) = S (set (fst (ks ! i))) (snd (ks ! i)) \<and>
   (if ok then Q (Suc i) w' else F w')"

abbreviation "answer_at S \<equiv> \<lambda>vs e (W::unit). tret (S (set vs) e,W)"

lemma lookup_answers:
  "tval (rsolve_kids (answer_at S) ks W) = (kid_answers S ks,W)"
  unfolding kid_answers_def by (induction ks) simp_all

lemma kid_table:
  assumes fit: "length ks < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (cost_at i)" and init: "Q 0 wm"
    and calls: "\<And>i m. i < length ks \<Longrightarrow> Q i m \<Longrightarrow>
        H (fst (ks ! i)) (length (fst (ks ! i))) (snd (ks ! i)) m \<le>
          SPECT (emb (kid_post Q F S ks i) (lift_acost (cost_at i)))"
  shows "wbsolve_kids TYPE('l) H (length ks) (wbsolve_rows ks) wm \<le>
    SPECT (emb (kid_result Q F S ks)
     (lift_acost (sum_list (map cost_at [0..<length ks]) + (8*length ks+5) *m Kbsolve)))"
proof -
  let ?Q = "\<lambda>i (_::unit). Q i"
  let ?F = "\<lambda>_::nat. F"
  have rec: "wbsk_weighted ?Q ?F (answer_at S) H cost_at ks undefined"
    by (intro allI impI) (simp only: tick_simps fst_conv; rule calls; assumption)
  show ?thesis
    apply (rule spec_postK[OF wbsolve_kids_weighted[where Q="?Q" and F="?F" and W=undefined and H=H and solve="answer_at S" and cost_at=cost_at and ks=ks, OF refl fit wf init rec]])
    by (auto simp only: split_paired_all wbsk_auth_result_def kid_result_def prod.case Let_def
          lookup_answers fst_conv split: if_splits)
qed

end
