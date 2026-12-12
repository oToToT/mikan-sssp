section \<open>Separating the two directions of a wide pass in LLVM\<close>
theory Deep_Group_W
  imports Deep_Loop_Fit "Mikan_Deep_RAM.Deep_Arrange"
begin

text \<open>Each direction gets at most one entry per center. Move the
  array of live records into the next slot on the chosen side. The
  other entries have no cut, so their record arrays can be released.\<close>

type_synonym wcut_buffer = "nat \<times> wcut option list"
type_synonym wgroup_acc = "wwide_output \<times> wcut_buffer \<times> wcut_buffer"
abbreviation "wcut_buffer_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a eoarray_assn (wcut_assn TY)"
abbreviation "wgroup_acc_assn TY \<equiv> wwide_output_assn TY \<times>\<^sub>a wcut_buffer_assn TY \<times>\<^sub>a wcut_buffer_assn TY"

definition wstore_cut :: "'l::len2 itself \<Rightarrow> wcut \<Rightarrow> wcut_buffer \<Rightarrow> (wcut_buffer,ecost) nrest" where
  "wstore_cut TY z buf = (case buf of (k,a) \<Rightarrow> doN {
     ASSERT (k + 1 < max_snat LENGTH('l));
     n \<leftarrow> SPECc2 ''add'' (+) k 1;
     a \<leftarrow> mop_oarray_upd a k z;
     RETURN (n,a) })"

definition wgroup_body :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wgroup_acc \<Rightarrow> (wgroup_acc,ecost) nrest" where
  "wgroup_body TY i s = (case s of (rows,ls,rs) \<Rightarrow> doN {
     ((out,pts,lit,hv,a,b,lo,hi),rows) \<leftarrow> mop_oarray_extract rows i;
     MIf lit
       (MIf out (doN {
          ls \<leftarrow> wstore_cut TY (out,pts,a,b,lo,hi) ls;
          RETURN (rows,ls,rs) })
         (doN {
          rs \<leftarrow> wstore_cut TY (out,pts,a,b,lo,hi) rs;
          RETURN (rows,ls,rs) }))
       (doN { wforget pts; RETURN (rows,ls,rs) }) })"

definition wgroup :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wwide_output \<Rightarrow>
    (wcut_buffer \<times> wcut_buffer,ecost) nrest" where
  "wgroup TY n rows = doN {
     ls \<leftarrow> mop_oarray_new n;
     rs \<leftarrow> mop_oarray_new n;
     (rows,y) \<leftarrow> wfor TY 0 n (wgroup_body TY) (rows,(0,ls),(0,rs));
     mop_oarray_free rows;
     RETURN y }"

sepref_register "wstore_cut TYPE('l::len2)" "wgroup_body TYPE('l::len2)" "wgroup TYPE('l::len2)"

sepref_def wstore_cut_impl is "uncurry (PR_CONST (wstore_cut TYPE('l::len2)))"
  :: "(wcut_assn TYPE('l))\<^sup>d *\<^sub>a (wcut_buffer_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcut_buffer_assn TYPE('l)"
  unfolding PR_CONST_def wstore_cut_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wgroup_body_impl is "uncurry (PR_CONST (wgroup_body TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgroup_acc_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgroup_acc_assn TYPE('l)"
  unfolding PR_CONST_def wgroup_body_def
  by sepref

sepref_def wgroup_impl is "uncurry (PR_CONST (wgroup TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wwide_output_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wcut_buffer_assn TYPE('l) \<times>\<^sub>a wcut_buffer_assn TYPE('l)"
  unfolding PR_CONST_def wgroup_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition group_row :: "bool \<Rightarrow> bool \<times> wwide_record \<Rightarrow> wcut list" where
  "group_row sd row = (case row of (out,pts,lit,hv,a,b,lo,hi) \<Rightarrow>
     if lit \<and> out = sd then [(out,pts,a,b,lo,hi)] else [])"

abbreviation "group_rows sd rows \<equiv> concat (map (group_row sd) rows)"
abbreviation "group_abs row \<equiv> (fst row,wdirected_abs row)"
abbreviation "cut_buffer n zs \<equiv> (length zs, map Some zs @ replicate (n-length zs) None)"
abbreviation "group_pair n rows \<equiv>
  (cut_buffer n (group_rows True rows),cut_buffer n (group_rows False rows))"

lemma group_rows_correct:
  "map cutab (group_rows sd rows) = wide_group sd (map group_abs rows)"
proof (induction rows)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain out pts lit hv a b lo hi where "x = (out,pts,lit,hv,a,b,lo,hi)" by (cases x) auto
  then show ?case using Cons.IH
    by (cases lit; cases hv; simp add: group_row_def wrecord_abs_def zab_def cutab_def)
qed

lemma group_rows_length: "length (group_rows sd rows) \<le> length rows"
  using wide_group_length[of "map group_abs rows", folded group_rows_correct]
  by (cases sd; simp; arith)

lemma wstore_cut_spec:
  assumes free: "length zs < n" and fit: "n < max_snat LENGTH('l::len2)"
  shows "wstore_cut TYPE('l) z (cut_buffer n zs) \<le> SPECT
    (emb (\<lambda>buf. buf = cut_buffer n (zs@[z])) (lift_acost ((1+(1+0)) *m Kwide_pass)))"
proof -
  let ?buf = "map Some zs @ replicate (n-length zs) None"
  have dst: "length zs < length ?buf" "?buf ! length zs = None" using free by (simp_all add: nth_append)
  have space: "length zs+1 < max_snat LENGTH('l)" using fit free by arith
  have eq: "?buf[length zs := Some z] = map Some (zs@[z]) @ replicate (n-length (zs@[z])) None"
  proof -
    have d: "n - length zs = Suc (n - Suc (length zs))" using free by simp
    show ?thesis unfolding d replicate_Suc
      using list_update_length[of "map Some zs" None "replicate (n-Suc (length zs)) None" "Some z"]
      by simp
  qed
  show ?thesis unfolding wstore_cut_def prod.case
    apply (rule spec_assertK[OF space])
    apply (rule spec_bindK[OF specc2_K[OF pass_costs(4)]], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF dst pass_costs(6)]], hypsubst)
    by (rule spec_retK) (simp only: eq; simp)
qed

abbreviation "group_state rows i \<equiv>
  (replicate i None @ drop i (map Some rows),group_pair (length rows) (take i rows))"

lemma wgroup_body_spec:
  assumes i: "i < length rows" and fit: "length rows < max_snat LENGTH('l::len2)"
  shows "wgroup_body TYPE('l) i (group_state rows i) \<le> SPECT
    (emb (\<lambda>s. s = group_state rows (Suc i)) (lift_acost (5 *m Kwide_pass)))"
proof -
  let ?n = "length rows" and ?src = "replicate i None @ drop i (map Some rows)"
  have j: "i < length (map Some rows)" using i by simp
  note E = rnone_step[OF j]
  obtain out pts lit hv a b lo hi where x: "rows ! i = (out,pts,lit,hv,a,b,lo,hi)" by (cases "rows ! i") auto
  have src: "i < length ?src" "?src!i \<noteq> None" using E j i by simp_all
  note get = extract_K[OF src pass_costs(5), unfolded E(1) nth_map[OF i] option.sel E(3) x]
  have free: "length (group_rows sd (take i rows)) < ?n" for sd
    by (rule le_less_trans[OF group_rows_length]) (use i in simp)
  note put = wstore_cut_spec[OF free fit]
  have snoc: "take (Suc i) rows = take i rows @ [(out,pts,lit,hv,a,b,lo,hi)]"
    by (simp only: take_Suc_conv_app_nth[OF i] x)
  show ?thesis unfolding wgroup_body_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF get], hypsubst)
     apply (simp only: prod.case)
     apply (rule mif_K[OF _ _ pass_costs(3)])
      apply (rule mif_K[OF _ _ pass_costs(3)])
       apply (rule spec_bindK[OF put], hypsubst)
       apply (rule spec_retK[where n=0])
       apply (simp add: snoc group_row_def)
      apply (rule spec_bindK[OF put], hypsubst)
      apply (rule spec_retK)
      apply (simp add: snoc group_row_def)
     apply (simp only: wforget_ret nres_bind_left_identity)
     apply (rule spec_retK)
     apply (simp add: snoc group_row_def)
    by simp
qed

theorem wgroup_bound:
  assumes fit: "length rows < max_snat LENGTH('l::len2)"
  shows "wgroup TYPE('l) (length rows) (map Some rows) \<le>
    SPECT (emb (\<lambda>y. y = group_pair (length rows) rows) (lift_acost ((8*length rows+3) *m Kwide_pass)))"
proof -
  let ?n = "length rows"
  let ?I = "\<lambda>i s. s = group_state rows i"
  have loop: "wfor TYPE('l) 0 ?n (wgroup_body TYPE('l))
       (map Some rows,(0,replicate ?n None),(0,replicate ?n None)) \<le>
    SPECT (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>_. 5+1) [0..<?n])+1) *m Kwide_pass)))"
  proof (rule wfor_nrule[OF zero_le fit, where I="?I" and C="\<lambda>_. 5 *m Kwide_pass"])
    show "?I 0 (map Some rows,(0,replicate ?n None),(0,replicate ?n None))" by simp
    show "wfR2 (5 *m Kwide_pass)" by (rule wfR2_costmult[OF wfR2_Kwide_pass])
    show "for_exit_cost \<le> Kwide_pass" by (rule pass_costs(9))
    show "5 *m Kwide_pass + for_it_cost \<le> (5+1) *m Kwide_pass"
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl])
         (simp only: costmult_one pass_costs(8))
  next
    fix i s assume "0 \<le> i" and i: "i < ?n" and inv: "?I i s"
    show "wgroup_body TYPE('l) i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (5 *m Kwide_pass)))"
      unfolding inv by (rule wgroup_body_spec[OF i fit])
  qed
  have alloc: "mop_oarray_new ?n \<le> SPECT
     (emb (\<lambda>rs. rs = replicate ?n None) (lift_acost ((?n+1) *m Kwide_pass)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF pass_costs(7)]])
  have free: "set (replicate ?n (None :: (bool \<times> wwide_record) option)) \<subseteq> {None}"
    by (simp add: set_replicate_conv_if)
  show ?thesis unfolding wgroup_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF loop], hypsubst)
     apply (simp only: prod.case take_all drop_map drop_all list.map append_Nil2)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0], rule refl)
    by (simp add: sum_list_triv; arith)
qed

lemmas wgroup_llvm =
  llvm_costed_refinement[OF wgroup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wgroup_bound]

text \<open>The postcondition for a successful division uses the same
  cut representation as the band layout. Together the two occupied
  prefixes fit in the original number of entries.\<close>

context candidate_attempt
begin

definition group_result where
  "group_result sol num y \<longleftrightarrow>
    (\<exists>cs fs us vs. let ls = map cutab us; rs = map cutab vs; R = attempt_region cs in
      y = (cut_buffer num us,cut_buffer num vs) \<and> length us + length vs \<le> num \<and>
      num < 2^(2^e) \<and> attempt_centers_ok cs \<and>
      (\<forall>z \<in> set (ls @ rs). rgood P z) \<and>
      wide_order wide_peel P (wide_tree cs) d R ls rs \<and>
      R \<notin> set (group_pads ls @ group_pads rs) \<and>
      computed_division P (2^e) R = Inr fs \<and>
      sol = Some (Inr (arranged_node ls rs R,R,fs)))"

lemma group_complete:
  assumes good: "attempt_centers_ok cs" and saved: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and a: "length a = N" "marked a = P"
    and bits: "map fst rows = map fst xs"
    and data: "map wdirected_abs rows = snd (tval (saved_pass (map wsaved_abs xs) (a,G.vol P)))"
    and hit: "deep_attempt cs = Inr (Inr (wide_nd,A,fs))"
  shows "group_result (Some (Inr (wide_nd,A,fs))) (length rows) (group_pair (length rows) rows)"
proof -
  let ?ys = "map group_abs rows"
  let ?ls = "wide_group True ?ys" and ?rs = "wide_group False ?ys"
  have dir: "map fst ?ys = map fst (map wsaved_abs xs)" using bits
    by (simp only: map_map wsaved_abs_def comp_def fst_conv)
  have pass: "map snd ?ys = snd (tval (saved_pass (map wsaved_abs xs) (a,G.vol P)))"
    by (simp only: map_map comp_def snd_conv data)
  note order = pass_order(1)[OF good saved a dir pass]
  have ok: "\<forall>z\<in>set (?ls @ ?rs). rgood P z"
    using pass_order(2)[OF good saved a dir pass, of True]
          pass_order(2)[OF good saved a dir pass, of False] by (simp only: set_append ball_Un)
  have len: "length rows = length cs"
    using list_all2_lengthD[OF saved] arg_cong[OF bits, of length] by simp
  have num: "length rows < 2^(2^e)" by (simp only: len saved_strict[OF good])
  have space: "length (group_rows True rows) + length (group_rows False rows) \<le> length rows"
    using wide_group_length[of ?ys, folded group_rows_correct] by simp
  note other = unique_wide_rest[OF good order]
  note plan = frontier_attempt_plan[OF hit]
  show ?thesis unfolding group_result_def
    apply (rule exI[of _ cs], rule exI[of _ fs], rule exI[of _ "group_rows True rows"], rule exI[of _ "group_rows False rows"])
    by (simp only: Let_def group_rows_correct space num good ok order other
        plan wide_node_arranged[OF order] simp_thms; rule ok)
qed

theorem wgroup_frontier_bound:
  assumes result: "drive_answer sol Ps a B epoch_max (False,nd,num,rows,ps,marks,m)"
    and a: "length a = N" "marked a = P" and C: "bconst B"
    and large: "6 \<le> b" "e = deep_exponent b"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wgroup TYPE('l) num rows \<le> SPECT (emb (group_result sol num)
     (lift_acost ((8*num+3) *m Kwide_pass)))"
proof -
  obtain cs xs ys wide_nd fs where good: "attempt_centers_ok cs"
    and saved: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and len: "length ys = num" and rows: "rows = map Some ys"
    and bits: "map fst ys = map fst xs"
    and data: "map wdirected_abs ys = snd (tval (saved_pass (map wsaved_abs xs) (a,G.vol P)))"
    and sol: "sol = Some (Inr (wide_nd,attempt_region cs,fs))"
    and hit: "deep_attempt cs = Inr (Inr (wide_nd,attempt_region cs,fs))"
    using result unfolding drive_answer_def prod.case if_False
    apply (elim exE conjE)
    apply (rule that, assumption, assumption, assumption, assumption, assumption, assumption)
     apply (erule trans, erule arg_cong)
    by (erule trans, erule arg_cong)
  have eq: "length ys = length cs"
    using list_all2_lengthD[OF saved] arg_cong[OF bits, of length] by simp
  have bound: "length ys < max_snat LENGTH('l)"
    unfolding eq by (rule less_trans[OF saved_strict[OF good] retry_table_fits[OF large C fit]])
  show ?thesis unfolding len[symmetric] rows sol
    by (rule spec_postK[OF wgroup_bound[OF bound]], hypsubst, rule group_complete[OF good saved a bits data hit])
qed

lemmas wgroup_frontier_llvm =
  llvm_costed_refinement[OF wgroup_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wgroup_frontier_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wgroup_llvm candidate_attempt.wgroup_frontier_llvm})
  then () else error "Unexpected oracle when grouping the two directions"
\<close>

end
