section \<open>Stable compaction of the chosen cuts\<close>
theory Keep_W
  imports "Mikan_Batch_Vcollect.Veb_Collection_Loop"
begin

hide_const (open) Correctness.cost
sepref_register mop_oarray_extract

text \<open>A side ending keeps the records of that direction in their
  original order. A heavy ending releases every record. Either way
  the output occupies a prefix and every later slot is empty.\<close>

definition wkbody :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<times> wcut option list
    \<Rightarrow> (nat \<times> wcut option list, ecost) nrest" where
  "wkbody TY kp sd j x = (case x of (k, cuts) \<Rightarrow> doN {
     (c, cuts) \<leftarrow> mop_oarray_extract cuts j;
     (case c of (out, pts, a0, b0, c1, c2) \<Rightarrow> doN {
       e \<leftarrow> MIf out (RETURN sd) (SPECc1 ''add'' Not sd);
       e \<leftarrow> SPECc2 ''and'' (\<and>) kp e;
       MIf e (doN {
         cuts \<leftarrow> mop_oarray_upd cuts k (out, pts, a0, b0, c1, c2);
         ASSERT (k + 1 < max_snat LENGTH('l));
         k \<leftarrow> SPECc2 ''add'' (+) k 1;
         RETURN (k, cuts) })
       (doN { wforget pts; RETURN (k, cuts) }) }) })"

definition wkeep :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wcut option list
    \<Rightarrow> (nat \<times> wcut option list, ecost) nrest" where
  "wkeep TY kp sd nc cuts = wfor TY 0 nc (\<lambda>j x. wkbody TY kp sd j x) (0, cuts)"

sepref_register "wkbody TYPE('l::len2)" "wkeep TYPE('l::len2)"

sepref_def wkbody_impl is "uncurry3 (PR_CONST (wkbody TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l))"
  unfolding PR_CONST_def wkbody_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wkeep_impl is "uncurry3 (PR_CONST (wkeep TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (wcut_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l))"
  unfolding PR_CONST_def wkeep_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver
definition kkeep :: "bool \<Rightarrow> bool \<Rightarrow> wcut \<Rightarrow> bool" where
  "kkeep kp sd c \<longleftrightarrow> kp \<and> (if fst c then sd else \<not> sd)"

definition kpure :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<times> wcut option list \<Rightarrow> nat \<times> wcut option list" where
  "kpure kp sd j x = (case x of (k, cs) \<Rightarrow>
     if kkeep kp sd (the (cs ! j)) then (k + 1, cs[j := None, k := cs ! j]) else (k, cs[j := None]))"

definition kst :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<times> wcut option list \<Rightarrow> (nat \<times> wcut option list) tick" where
  "kst kp sd j x = step 1 (kpure kp sd j x)"

abbreviation kept :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> wcut list" where
  "kept kp sd j cs0 \<equiv> filter (kkeep kp sd) (map the (take j cs0))"

lemma kfold:
  assumes "j \<le> length cs0" "\<forall>q<j. cs0 ! q \<noteq> None"
  shows "fold (kpure kp sd) [0..<j] (0, cs0) = (length (kept kp sd j cs0),
    map Some (kept kp sd j cs0) @ replicate (j - length (kept kp sd j cs0)) None @ drop j cs0)"
  using assms
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  let ?K = "kept kp sd j cs0"
  let ?k = "length ?K"
  have j: "j < length cs0" using Suc.prems(1) by simp
  obtain c where c: "cs0 ! j = Some c" using Suc.prems(2) by auto
  have IH: "fold (kpure kp sd) [0..<j] (0, cs0) = (?k, map Some ?K @ replicate (j - ?k) None @ drop j cs0)"
    using Suc by simp
  have kj: "?k \<le> j" using length_filter_le[of "kkeep kp sd" "map the (take j cs0)"] j by simp
  have d: "drop j cs0 = Some c # drop (Suc j) cs0" using j c by (simp add: Cons_nth_drop_Suc[symmetric])
  have tk: "take (Suc j) cs0 = take j cs0 @ [Some c]" using j c by (simp add: take_Suc_conv_app_nth)
  have sj: "Suc j - ?k = Suc (j - ?k)" using kj by simp
  let ?L = "map Some ?K @ replicate (j - ?k) None @ drop j cs0"
  have at: "?L ! j = Some c" using kj unfolding d by (simp add: nth_append)
  have up: "?L[j := None] = map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0"
    using kj unfolding d sj by (simp add: list_update_append replicate_app_Cons_same)
  have st: "fold (kpure kp sd) [0..<Suc j] (0, cs0) = kpure kp sd j (?k, ?L)" using IH by simp
  show ?case
  proof (cases "kkeep kp sd c")
    case True
    have u2: "(map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0)[?k := Some c]
        = map Some (?K @ [c]) @ replicate (Suc j - Suc ?k) None @ drop (Suc j) cs0"
      unfolding sj by (simp add: list_update_append)
    have "kpure kp sd j (?k, ?L) = (?k + 1, (map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0)[?k := Some c])"
      using True unfolding kpure_def prod.case at option.sel up by simp
    then show ?thesis unfolding st u2 using True tk by simp
  next
    case False
    have "kpure kp sd j (?k, ?L) = (?k, map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0)"
      using False unfolding kpure_def prod.case at option.sel up by simp
    then show ?thesis unfolding st using False tk by simp
  qed
qed
lemma wkbody_spec:
  assumes j: "j < length cs" "cs ! j \<noteq> None" and k: "k \<le> j" "k < j \<Longrightarrow> cs ! k = None"
    and jm: "j + 1 < max_snat LENGTH('l::len2)"
  shows "wkbody TYPE('l) kp sd j (k, cs) \<le> SPECT (emb (\<lambda>x. x = kpure kp sd j (k, cs)) (lift_acost blk_kb))"
proof -
  obtain ou p a0 b0 c1 c2 where c: "cs ! j = Some (ou, p, a0, b0, c1, c2)" using j(2) by (metis not_None_eq prod.exhaust)
  have kn: "cs[j := None] ! k = None" using k j(1) by (cases "k = j") auto
  have kl: "k < length cs" using k(1) j(1) by linarith
  show ?thesis unfolding wkbody_def prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      SPECc1_def SPECc2_def wforget_def c option.sel
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, (auto simp: kpure_def kkeep_def c; fail),
        (unfold blk_kb_def lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
      | ((((elim Pair_inject)+)?, (hypsubst+)?, simp add: j c kn kl del: nth_list_update nth_list_update_neq); fail)
      | (use jm k j in linarith))+
    done
qed


lemma wkeep_spec:
  assumes nc: "nc \<le> length cs0" and some: "\<forall>q<nc. cs0 ! q \<noteq> None" and lm: "length cs0 < max_snat LENGTH('l::len2)"
  shows "wkeep TYPE('l) kp sd nc cs0 \<le> SPECT (emb (\<lambda>x. x = fold (kpure kp sd) [0..<nc] (0, cs0))
    (lift_acost (nc *m (blk_kb + for_it_cost) + for_exit_cost)))"
proof -
  let ?f = "kst kp sd"
  let ?R = "\<lambda>j t s. t = s"
  have fs: "fstate ?f [0..<nc] (0, cs0) q = fold (kpure kp sd) [0..<q] (0, cs0)" if "q \<le> nc" for q
    using that by (simp add: fstate_def kst_def take_upt min_def)
  have tv: "tval (tfold0 ?f [0..<nc] (0, cs0)) = fold (kpure kp sd) [0..<nc] (0, cs0)"
    by (simp add: tfold0_val kst_def)
  have tt: "ttime (tfold0 ?f [0..<nc] (0, cs0)) = nc" by (simp add: tfold0_time kst_def sum_list_triv)
  have W: "wfor TYPE('l) 0 nc (\<lambda>j x. wkbody TYPE('l) kp sd j x) (0, cs0)
      \<le> SPECT (emb (\<lambda>t. ?R (nc - 0) t (tval (tfold0 ?f [0..<nc] (0, cs0))))
        (lift_acost (ttime (tfold0 ?f [0..<nc] (0, cs0)) *m (blk_kb + for_it_cost) + for_exit_cost)))"
  proof (rule wfor_tfold0[where R = ?R])
    show "0 \<le> nc" by simp
    show "nc < max_snat LENGTH('l)" using nc lm by linarith
    show "?R 0 (0, cs0) (0, cs0)" by simp
    show "wfR2 blk_kb" by (rule wfR2_blk_kb)
    show "blk_kb + for_it_cost \<le> blk_kb + for_it_cost" by (rule acost_le_refl)
  next
    fix q assume "q < nc - 0"
    show "0 < ttime (?f (0 + q) (fstate ?f [0..<nc] (0, cs0) q))" by (simp add: kst_def)
  next
    fix q t assume q: "q < nc - 0" and R: "?R q t (fstate ?f [0..<nc] (0, cs0) q)"
    let ?K = "kept kp sd q cs0"
    let ?k = "length ?K"
    let ?L = "map Some ?K @ replicate (q - ?k) None @ drop q cs0"
    have some': "\<forall>p<q. cs0 ! p \<noteq> None" using some q by simp
    have st: "fstate ?f [0..<nc] (0, cs0) q = (?k, ?L)"
      using fs[of q] kfold[of q cs0 kp sd] q nc some' by simp
    have kq: "?k \<le> q" using length_filter_le[of "kkeep kp sd" "map the (take q cs0)"] q nc by simp
    have ql: "q < length cs0" using q nc by simp
    have L: "q < length ?L" "?L ! q \<noteq> None" "?k < q \<Longrightarrow> ?L ! ?k = None" "q + 1 < max_snat LENGTH('l)"
    proof -
      show "q < length ?L" using kq ql by simp
      show "?L ! q \<noteq> None" using kq ql some q by (simp add: nth_append)
      show "?k < q \<Longrightarrow> ?L ! ?k = None" by (simp add: nth_append)
      show "q + 1 < max_snat LENGTH('l)" using ql lm by linarith
    qed
    note S = wkbody_spec[OF L(1) L(2) kq L(3) L(4), of kp sd]
    have one: "1 *m blk_kb = blk_kb" by (cases blk_kb) (simp add: costmult_def)
    show "simr (?R (Suc q)) blk_kb (?f (0 + q) (fstate ?f [0..<nc] (0, cs0) q)) (wkbody TYPE('l) kp sd (0 + q) t)"
      unfolding simr_def R st add_0 kst_def using S by (simp add: one)
  qed
  show ?thesis unfolding wkeep_def using W unfolding tv tt by simp
qed

lemma con_cutab: "con sd (cutab c) = (fst c = sd)" by (cases c) (simp add: cutab_def con_def)

definition rcab :: "nat \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> nat \<Rightarrow> rcover option" where
  "rcab fk sc cs k = (if fk = 2 then Some (RCenter sc)
     else if fk = 3 then Some (RSide True (map (cutab \<circ> the) (take k cs)))
     else if fk = 4 then Some (RSide False (map (cutab \<circ> the) (take k cs))) else None)"

lemma rcab_fold:
  assumes fk: "fkab fk sc = Some base" "fk \<le> 4" and nc: "nc \<le> length cs1"
  shows "map_option (fold rj (rev (map (cutab \<circ> the) (take nc cs1)))) base
    = rcab fk sc (map Some (kept (3 \<le> fk) (fk = 3) nc cs1) @ rest) (length (kept (3 \<le> fk) (fk = 3) nc cs1))"
proof -
  have f: "fk \<in> {1, 2, 3, 4}" using fk unfolding fkab_def by (auto split: if_splits)
  have side: "filter (con sd) (map (cutab \<circ> the) (take nc cs1)) = map cutab (filter (kkeep True sd) (map the (take nc cs1)))"
    for sd by (simp add: filter_map o_def con_cutab kkeep_def) (metis (full_types))
  show ?thesis using f fk(1) unfolding fkab_def rcab_def
    by (auto simp: fold_rj_center fold_rj_side side kkeep_def)
qed

end
