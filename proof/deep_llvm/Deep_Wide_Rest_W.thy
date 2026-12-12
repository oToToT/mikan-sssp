section \<open>Extracting the remainder from the two groups of wide cuts\<close>
theory Deep_Wide_Rest_W
  imports Deep_Prepare_W
begin

text \<open>Only the core of a cut is removed. Its padded child can
  overlap the remainder. Read the vertices of the core in place,
  then put the array back into the same slot for the merge.\<close>

definition wclear_vertex :: "nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (bool list,ecost) nrest" where
  "wclear_vertex vs i a = doN {
     v \<leftarrow> mop_dnth vs i;
     mop_array_upd a v False }"

type_synonym strip_state = "nat list option list \<times> bool list"
abbreviation "strip_assn TY \<equiv> bk_assn TY \<times>\<^sub>a array_assn bool1_assn"

definition wstrip_body :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> strip_state \<Rightarrow> (strip_state,ecost) nrest" where
  "wstrip_body TY i s = (case s of (xs,a) \<Rightarrow> doN {
     ASSERT (3*i < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''mul'' (*) 3 i;
     (vs,xs) \<leftarrow> mop_oarray_extract xs j;
     n \<leftarrow> mop_dlen vs;
     a \<leftarrow> wfor TY 0 n (wclear_vertex vs) a;
     xs \<leftarrow> mop_oarray_upd xs j vs;
     RETURN (xs,a) })"

definition wstrip :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> bool list \<Rightarrow> (strip_state,ecost) nrest" where
  "wstrip TY n xs a = wfor TY 0 n (wstrip_body TY) (xs,a)"

sepref_register wclear_vertex "wstrip_body TYPE('l::len2)" "wstrip TYPE('l::len2)"

sepref_def wclear_vertex_impl is "uncurry2 wclear_vertex"
  :: "(vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d
      \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding wclear_vertex_def
  by sepref_solver

sepref_def wstrip_body_impl is "uncurry (PR_CONST (wstrip_body TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (strip_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a strip_assn TYPE('l)"
  unfolding PR_CONST_def wstrip_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wstrip_impl is "uncurry2 (PR_CONST (wstrip TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d
      \<rightarrow>\<^sub>a strip_assn TYPE('l)"
  unfolding PR_CONST_def wstrip_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma clear_vertex_eq: "wclear_vertex vs = wmkb vs False"
  unfolding fun_eq_iff wclear_vertex_def wmkb_def mop_dnth_def mop_array_nth_def
  by (simp add: consume_RETURNT emb'_def fun_upd_def eq_commute)

abbreviation "sorted_core z \<equiv> sorted_list_of_set (fst (rcut z))"

lemma cut_lists_length [simp]: "length (cut_lists zs) = 3*length zs"
  by (induction zs) (simp_all add: sorted_cut_def)

lemma cut_lists_nth:
  assumes i: "i < length zs"
  shows "cut_lists zs ! (3*i) = sorted_core (zs!i)"
    "cut_lists zs ! (3*i+1) = sorted_list_of_set (fst (snd (rcut (zs!i))))"
    "cut_lists zs ! (3*i+2) = sorted_list_of_set (snd (snd (rcut (zs!i))))"
proof -
  have eq: "trip (cut_lists zs) =
    map (\<lambda>z. (sorted_core z,sorted_list_of_set (fst (snd (rcut z))),sorted_list_of_set (snd (snd (rcut z))))) zs"
    unfolding sorted_cut_def by (rule trip_map3)
  have n: "i < length (cut_lists zs) div 3" using i by simp
  show "cut_lists zs ! (3*i) = sorted_core (zs!i)"
    "cut_lists zs ! (3*i+1) = sorted_list_of_set (fst (snd (rcut (zs!i))))"
    "cut_lists zs ! (3*i+2) = sorted_list_of_set (snd (snd (rcut (zs!i))))"
    using trip_nth[OF n, unfolded eq nth_map[OF i] prod.inject] by simp_all
qed

lemma sorted_core_bounds:
  assumes fin: "finite P" and good: "rgood P z"
  shows "fst (rcut z) \<subseteq> P" "set (sorted_core z) = fst (rcut z)" "length (sorted_core z) \<le> card P"
proof -
  have sub: "fst (rcut z) \<subseteq> P" using cut3_good(1)[OF good] unfolding cut3_good(2)[OF good] cut3_def by simp
  show "fst (rcut z) \<subseteq> P" by (rule sub)
  show "set (sorted_core z) = fst (rcut z)" by (rule set_sorted_list_of_set[OF finite_subset[OF sub fin]])
  show "length (sorted_core z) \<le> card P" using card_mono[OF fin sub] by simp
qed

lemma replay_shape_cost: "Kshape0 \<le> Kwide_replay" "for_it_cost \<le> Kwide_replay"
  unfolding Kwide_replay_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans pass_costs(8))+


lemma wstrip_body_spec:
  assumes i: "i < length zs" and len: "length a = N"
    and sub: "set (sorted_core (zs!i)) \<subseteq> {..<N}"
    and fit: "3*length zs + 3 < max_snat LENGTH('l::len2)" "np < max_snat LENGTH('l)"
    and size: "length (sorted_core (zs!i)) \<le> np"
  shows "wstrip_body TYPE('l) i (map Some (cut_lists zs),a) \<le> SPECT
     (emb (\<lambda>y. y = (map Some (cut_lists zs),fold (\<lambda>v m. m[v := False]) (sorted_core (zs!i)) a))
        (lift_acost ((3*np + 4) *m Kwide_replay)))"
proof -
  let ?xs = "map Some (cut_lists zs)" and ?j = "3*i" and ?vs = "sorted_core (zs!i)"
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF replay_shape_cost(1)]
  have p: "?j < length (cut_lists zs)" using i by simp
  have slot: "?j < length ?xs" "?xs ! ?j = Some ?vs" by (simp_all only: length_map p nth_map[OF p] cut_lists_nth[OF i])
  have full: "?xs ! ?j \<noteq> None" using slot(2) by simp
  have hole: "?j < length (?xs[?j := None])" "?xs[?j := None] ! ?j = None" using slot(1) by simp_all
  note get = extract_K[OF slot(1) full K(5), unfolded slot(2) option.sel]
  note put = upd_K[OF hole K(7), of ?vs, unfolded list_update_overwrite]
  have restore: "?xs[?j := Some ?vs] = ?xs" by (simp only: slot(2)[symmetric] list_update_id)
  have ok: "3*i < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l)" using fit i by linarith
  have verts: "\<forall>v\<in>set ?vs. v < length a" using len sub by auto
  have mk: "blk_mk + for_it_cost \<le> 3 *m Kwide_replay" by (rule le_nK[OF K(18)]) simp
  have ex: "for_exit_cost \<le> 1 *m Kwide_replay" using K(2) by (simp add: costmult_one)
  note mark = wmark_simr[OF refl le_less_trans[OF size fit(2)] verts mk ex, of False, unfolded simr_def tick_simps wmark_def]
  show ?thesis unfolding wstrip_body_def prod.case clear_vertex_eq
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF ok])
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF get], hypsubst)
     apply (simp only: prod.case mop_dlen_bind)
     apply (rule spec_bindK[OF mark], hypsubst)
     apply (rule spec_bindK[OF put], hypsubst)
     apply (rule spec_retK[where n=0], simp only: restore)
    using size by linarith
qed

context candidate_attempt
begin

definition strip_answer where
  "strip_answer zs A y \<longleftrightarrow> fst y = map Some (cut_lists zs) \<and>
     length (snd y) = N \<and> marked (snd y) = A - wide_taken zs"

theorem wstrip_bound:
  assumes len: "length a = N" and good: "\<forall>z\<in>set zs. rgood P z"
    and fit: "3*length zs + 3 < max_snat LENGTH('l::len2)" "card P < max_snat LENGTH('l)"
  shows "wstrip TYPE('l) (length zs) (map Some (cut_lists zs)) a \<le> SPECT
    (emb (strip_answer zs (marked a)) (lift_acost ((length zs * (3*card P + 5) + 1) *m Kwide_replay)))"
proof -
  let ?xs = "map Some (cut_lists zs)" and ?n = "length zs"
  let ?I = "\<lambda>i y. fst y = ?xs \<and> length (snd y) = N \<and> marked (snd y) = marked a - wide_taken (take i zs)"
  let ?cost = "(3*card P+4) *m Kwide_replay"
  have n: "?n < max_snat LENGTH('l)" using fit by arith
  have loop: "wfor TYPE('l) 0 ?n (wstrip_body TYPE('l)) (?xs,a) \<le> SPECT
      (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>_. (3*card P+4)+1) [0..<?n])+1) *m Kwide_replay)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. ?cost"])
    show "?I 0 (?xs,a)" using len by simp
    show "wfR2 ?cost" by (rule wfR2_costmult[OF wfR2_Kwide_replay])
    show "for_exit_cost \<le> Kwide_replay" by (rule acost_le_trans_nat[OF Kshape0_parts(2) replay_shape_cost(1)])
    show "?cost + for_it_cost \<le> ((3*card P+4)+1) *m Kwide_replay"
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl])
        (simp only: costmult_one replay_shape_cost(2))
  next
    fix i y assume "0 \<le> i" and i: "i < ?n" and inv: "?I i y"
    have state: "y = (?xs,snd y)" "length (snd y) = N" "marked (snd y) = marked a - wide_taken (take i zs)"
      using inv by (cases y; simp)+
    note bounds = sorted_core_bounds[OF G.finite_sub[OF P(1)] bspec[OF good nth_mem[OF i]]]
    have sub: "set (sorted_core (zs!i)) \<subseteq> {..<N}" unfolding bounds(2)
      by (rule subset_trans[OF bounds(1) subset_trans[OF P(1) region]])
    note step = wstrip_body_spec[OF i state(2) sub fit bounds(3)]
    let ?b = "fold (\<lambda>v m. m[v := False]) (sorted_core (zs!i)) (snd y)"
    note fold = fold_mark[OF state(2) sub, of False]
    have marks: "marked ?b = marked (snd y) - fst (rcut (zs!i))"
      using conjunct2[OF fold] unfolding marked_def bounds(2) by (auto split: if_splits)
    have result: "?I (Suc i) (?xs,?b)"
      unfolding fst_conv snd_conv marks state(3) take_Suc_conv_app_nth[OF i]
      using conjunct1[OF fold] by auto
    show "wstrip_body TYPE('l) i y \<le> SPECT (emb (?I (Suc i)) (lift_acost ?cost))"
      by (subst state(1), rule spec_postK[OF step], hypsubst, rule result)
  qed
  show ?thesis using loop by (simp add: wstrip_def strip_answer_def[abs_def] sum_list_triv add_ac)
qed

end


text \<open>Two copies go into the child and outer arrays. The third
  belongs to the residual division. All three lists are in vertex
  order and the caller regains the original parent marks.\<close>

type_synonym wide_rest = "nat list \<times> nat list \<times> nat list \<times> nat list option list \<times> nat list option list \<times> bool list"

abbreviation "wide_rest_assn TY \<equiv> vs_assn TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a
  bk_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a array_assn bool1_assn"

definition wwide_rest :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow>
    nat list option list \<Rightarrow> bool list \<Rightarrow> (wide_rest,ecost) nrest" where
  "wwide_rest TY Ps np nl nr lefts rights a = doN {
     (lefts,a) \<leftarrow> wstrip TY nl lefts a;
     (rights,a) \<leftarrow> wstrip TY nr rights a;
     r1 \<leftarrow> wbfilt TY Ps np a;
     r2 \<leftarrow> wbfilt TY Ps np a;
     r3 \<leftarrow> wbfilt TY Ps np a;
     a \<leftarrow> wmark TY Ps np True a;
     RETURN (r1,r2,r3,lefts,rights,a) }"

sepref_register "wwide_rest TYPE('l::len2)"

sepref_def wwide_rest_impl is "uncurry6 (PR_CONST (wwide_rest TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (bk_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d
      \<rightarrow>\<^sub>a wide_rest_assn TYPE('l)"
  unfolding PR_CONST_def wwide_rest_def
  by sepref_solver

context candidate_attempt
begin

abbreviation "packed_cuts zs \<equiv> map Some (cut_lists zs)"
abbreviation "rest_ticks np n \<equiv> n * (3*np+5) + 6*np + 9"

lemma strip_two:
  assumes l: "strip_answer ls P x" and r: "strip_answer rs (marked (snd x)) y"
    and order: "wide_order wide_peel P (wide_tree cs) d (attempt_region cs) ls rs"
  shows "wide_state_ok (attempt_region cs) (snd y,G.vol (attempt_region cs))"
proof -
  have rem: "attempt_region cs = P - (wide_taken ls \<union> wide_taken rs)" using order unfolding wide_order_def by blast
  have eq: "length (snd y) = N" "marked (snd y) = (P - wide_taken ls) - wide_taken rs"
    using l r unfolding strip_answer_def by auto
  show ?thesis unfolding wide_state_ok_def fst_conv snd_conv eq rem by auto
qed

theorem wwide_rest_bound:
  assumes ps: "sorted_wrt (<) Ps" "set Ps = P" and init: "length a = N" "marked a = P"
    and good: "\<forall>z\<in>set (ls@rs). rgood P z"
    and order: "wide_order wide_peel P (wide_tree cs) d (attempt_region cs) ls rs"
    and n: "length ls + length rs \<le> num"
    and fit: "6*num+5 < max_snat LENGTH('l::len2)" "card P + card P + 1 < max_snat LENGTH('l)"
  defines "R \<equiv> sorted_list_of_set (attempt_region cs)"
  shows "wwide_rest TYPE('l) Ps (length Ps) (length ls) (length rs) (packed_cuts ls) (packed_cuts rs) a
      \<le> SPECT (emb (\<lambda>z. z = (R,R,R,packed_cuts ls,packed_cuts rs,a))
        (lift_acost (rest_ticks (card P) num *m Kwide_replay)))"
proof -
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF replay_shape_cost(1)]
  have mk: "blk_mk + for_it_cost \<le> 3 *m Kwide_replay" by (rule le_nK[OF K(18)]) simp
  have ex: "for_exit_cost \<le> 1 *m Kwide_replay" using K(2) by (simp add: costmult_one)
  have len: "length Ps = card P" using ps distinct_card[of Ps] by (simp add: strict_sorted_iff)
  have space: "3*length ls + 3 < max_snat LENGTH('l)" "3*length rs + 3 < max_snat LENGTH('l)"
      "card P < max_snat LENGTH('l)" using fit n by linarith+
  note cuts = good[unfolded set_append ball_Un]
  note left = wstrip_bound[OF init(1) conjunct1[OF cuts] space(1,3), unfolded init(2)]
  have split: "length ls * (3*card P+5) + length rs * (3*card P+5) \<le> num * (3*card P+5)"
    by (subst add_mult_distrib[symmetric], rule mult_le_mono1[OF n])
  show ?thesis unfolding wwide_rest_def
    apply (rule spec_moreK[where a="length ls * (3*card P+5) + 1 +
           (length rs * (3*card P+5) + 1 + (length Ps+2 + (length Ps+2 + (length Ps+2 + (3*length Ps+1 + 0)))))"])
     apply (rule spec_bindK[OF left])
     subgoal premises l for x
     proof -
       have ldata: "fst x = packed_cuts ls" "length (snd x) = N" using l by (simp_all add: strip_answer_def)
       note right = wstrip_bound[OF ldata(2) conjunct2[OF cuts] space(2,3)]
       show ?thesis unfolding case_prod_beta
         apply (rule spec_bindK[OF right])
         subgoal premises r for y
         proof -
           have rdata: "fst y = packed_cuts rs" "length (snd y) = N" using r by (simp_all add: strip_answer_def)
           have v: "\<forall>u\<in>set Ps. u < length (snd y)" using ps(2) P(1) region rdata(2) by auto
           note filter = wbfilt_spec[OF refl space(3)[folded len] v fit(2)[folded len] K(15,2,8)]
           note restore = wmark_simr[OF refl space(3)[folded len] v mk ex, of True, unfolded simr_def tick_simps]
           note eq = replay_extract[OF ps init strip_two[OF l r order], unfolded fst_conv]
           show ?thesis
             apply (rule spec_bindK[OF filter], hypsubst)
             apply (rule spec_bindK[OF filter], hypsubst)
             apply (rule spec_bindK[OF filter], hypsubst)
             apply (rule spec_bindK[OF restore], hypsubst)
             by (rule spec_retK, simp only: ldata(1) rdata(1) eq R_def)
         qed
         done
     qed
    unfolding len using split by linarith
qed

lemmas wwide_rest_llvm =
  llvm_costed_refinement[OF wwide_rest_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wwide_rest_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms candidate_attempt.wwide_rest_llvm})
  then () else error "Unexpected oracle in extraction of the wide remainder"
\<close>

end
