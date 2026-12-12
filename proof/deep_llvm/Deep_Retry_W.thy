section \<open>Releasing a pass and storing a new center\<close>
theory Deep_Retry_W
  imports Deep_Locate_W Deep_Rebase_W
begin

text \<open>Each occupied slot owns one array of records. After an
  unsuccessful attempt all filtered lists must be released. At the
  end of the loop the same operation releases the occupied suffix
  of the table of saved centers. Use absolute indices in both loops.\<close>

definition wrelease_body where
  "wrelease_body dispose i xs = doN {
     (p,xs) \<leftarrow> mop_oarray_extract xs i;
     _ \<leftarrow> dispose p;
     RETURN xs }"

definition wrelease :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> (unit,ecost) nrest) \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> 'a option list \<Rightarrow> (unit,ecost) nrest" where
  "wrelease TY dispose lo hi xs = doN {
     ys \<leftarrow> wfor TY lo hi (wrelease_body dispose) xs;
     mop_oarray_free ys }"

definition wclear_pass :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wwide_output \<Rightarrow> (unit,ecost) nrest" where
  "wclear_pass TY n xs = wrelease TY (\<lambda>(_,pts,cuts). wforget pts) 0 n xs"

definition wclear_saved :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wwide_table \<Rightarrow> (unit,ecost) nrest" where
  "wclear_saved TY lo hi xs = wrelease TY (\<lambda>(out,pts). wforget pts) lo hi xs"

sepref_register "wclear_pass TYPE('l::len2)" "wclear_saved TYPE('l::len2)"

sepref_def wclear_pass_impl is "uncurry (PR_CONST (wclear_pass TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wwide_output_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wclear_pass_def wrelease_def wrelease_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wclear_saved_impl is "uncurry2 (PR_CONST (wclear_saved TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wwide_table_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wclear_saved_def wrelease_def wrelease_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wrelease_body_spec:
  assumes free: "\<And>x. dispose x = RETURNT ()"
    and i: "i < length xs" "xs ! i \<noteq> None"
  shows "wrelease_body dispose i xs \<le> SPECT
    (emb (\<lambda>ys. ys = xs[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wrelease_body_def
  by (rule spec_bind[OF extract_spec[OF i], where C=0, simplified])
    (simp add: split_beta free ret_spec)

lemma wrelease_spec:
  assumes free: "\<And>x. dispose x = RETURNT ()" and top: "hi = lo + length xs" "hi < max_snat LENGTH('l::len2)"
  shows "wrelease TYPE('l) dispose lo hi (replicate lo None @ map Some xs) \<le>
     SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length xs+1) *m Kouter_drop)))"
proof -
  let ?rows = "replicate lo None @ map Some xs"
  let ?I = "\<lambda>j ys. ys = replicate j None @ drop j ?rows"
  have len: "length ?rows = hi" and le: "lo \<le> hi" using top by simp_all
  have L: "wfor TYPE('l) lo hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((sum_list (map (\<lambda>_. 1) [lo..<hi]) + 1) *m Kouter_drop)))"
  proof (rule wfor_nrule[OF le top(2), where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I lo ?rows" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m Kouter_drop"
      unfolding Kouter_drop_def costmult_one by (rule acost_le_add_right_trans[OF acost_le_refl])
    show "for_exit_cost \<le> Kouter_drop" unfolding Kouter_drop_def by (rule acost_le_add_left)
  next
    fix j ys assume j: "lo \<le> j" "j < hi" and ys: "?I j ys"
    have i: "j < length ?rows" using len j by simp
    have live: "?rows ! j \<noteq> None" using j top(1) by (simp add: nth_append)
    note E = rnone_step[OF i]
    have P: "j < length ys" "ys ! j \<noteq> None" using ys E i live by simp_all
    show "wrelease_body dispose j ys \<le> SPECT (emb (?I (Suc j)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wrelease_body_spec[OF free P]]) (simp only: ys E)
  qed
  have F: "set (replicate hi None @ drop hi ?rows) \<subseteq> {None}"
    by (simp add: top(1) set_replicate_conv_if)
  have B: "wfor TYPE('l) lo hi (wrelease_body dispose) ?rows \<le>
    SPECT (emb (?I hi) (lift_acost ((length xs+1) *m Kouter_drop)))"
    using L by (simp add: sum_list_triv top(1))
  show ?thesis unfolding wrelease_def
    apply (rule spec_bindK[where b=0, OF B, unfolded add_0_right], hypsubst)
    by (rule oarray_free_K[OF F])
qed

lemma wclear_pass_spec:
  assumes "n = length rs" "n < max_snat LENGTH('l::len2)"
  shows "wclear_pass TYPE('l) n (map Some rs) \<le>
    SPECT (emb (\<lambda>r. r = ()) (lift_acost ((n+1) *m Kouter_drop)))"
  unfolding wclear_pass_def assms(1)
  by (rule wrelease_spec[where lo=0, unfolded replicate_0 append_Nil])
    (simp_all add: split_beta wforget_ret assms(1)[symmetric] assms(2))

lemma wclear_saved_spec:
  assumes "hi = lo + length xs" "hi < max_snat LENGTH('l::len2)"
  shows "wclear_saved TYPE('l) lo hi (replicate lo None @ map Some xs) \<le>
    SPECT (emb (\<lambda>r. r = ()) (lift_acost ((length xs+1) *m Kouter_drop)))"
  unfolding wclear_saved_def by (rule wrelease_spec[OF _ assms]) (simp add: split_beta wforget_ret)

lemmas wclear_pass_llvm =
  llvm_costed_refinement[OF wclear_pass_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wclear_pass_spec]
lemmas wclear_saved_llvm =
  llvm_costed_refinement[OF wclear_saved_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wclear_saved_spec]


subsection \<open>Prepending the light center\<close>

text \<open>Slots before the occupied suffix are empty. To prepend the new
  center, move the start of the suffix back one slot. The program never
  shifts the arrays of the old centers. The count of old centers is
  also the number of output slots of the last pass.\<close>

definition wretry :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow>
    (nat \<times> nat) list \<Rightarrow> wwide_table \<Rightarrow> wwide_output \<Rightarrow> (nat \<times> nat \<times> wwide_table,ecost) nrest" where
  "wretry TY D base num out pts cs rs = doN {
     wclear_pass TY num rs;
     ASSERT (6 < max_snat LENGTH('l) \<and> 6*D < max_snat LENGTH('l));
     a \<leftarrow> SPECc2 ''mul'' (*) 6 D;
     shifted \<leftarrow> wrebase TY a pts;
     ASSERT (1 \<le> base \<and> num+1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''sub'' (-) base 1;
     n \<leftarrow> SPECc2 ''add'' (+) num 1;
     table \<leftarrow> mop_oarray_upd cs j (out,shifted);
     RETURN (j,n,table) }"

sepref_register "wretry TYPE('l::len2)"

sepref_def wretry_impl is "uncurry6 (PR_CONST (wretry TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
     *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (wwide_table_assn TYPE('l))\<^sup>d *\<^sub>a (wwide_output_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wwide_table_assn TYPE('l)"
  unfolding PR_CONST_def wretry_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kretry :: "(char list,nat) acost" where
  "Kretry = Kouter_drop + Krebase + cost ''mul'' 1 + cost ''sub'' 1 + cost ''add'' 1 + mop_array_upd_cost"

lemma wfR2_Kretry: "wfR2 Kretry"
  by (simp add: Kretry_def wfR2_Kouter_drop wfR2_Krebase)

lemma retry_costs:
  "Kouter_drop \<le> Kretry" "Krebase \<le> Kretry" "cost ''mul'' 1 \<le> Kretry"
  "cost ''sub'' 1 \<le> Kretry" "cost ''add'' 1 \<le> Kretry" "mop_array_upd_cost \<le> Kretry"
  unfolding Kretry_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "pushed D out pts xs \<equiv> (out,map (shift_record (6*D)) pts)#xs"

lemma wretry_spec:
  assumes free: "1 \<le> base" and n: "num = length rs"
    and cap: "base + num < max_snat LENGTH('l::len2)"
    and fit: "6 < max_snat LENGTH('l)" "6*D < max_snat LENGTH('l)" "length pts < max_snat LENGTH('l)"
  shows "wretry TYPE('l) D base num out pts (replicate base None @ map Some xs) (map Some rs) \<le>
     SPECT (emb (\<lambda>r. r = (base-1,num+1,replicate (base-1) None @ map Some (pushed D out pts xs)))
        (lift_acost ((num + 7*length pts + 6) *m Kretry)))"
proof -
  let ?j = "base-1"
  let ?t = "replicate base None @ map Some xs"
  have sz: "num < max_snat LENGTH('l)" "num+1 < max_snat LENGTH('l)" using cap free by arith+
  have slot: "?j < length ?t" "?t ! ?j = None" using free by (simp_all add: nth_append)
  have put: "?t[?j := Some x] = replicate ?j None @ map Some (x#xs)" for x
  proof -
    have r: "replicate base None = replicate ?j None @ [None]"
      using free by (cases base) (simp_all add: replicate_append_same)
    show ?thesis unfolding r using list_update_length[of "replicate ?j None" None "map Some xs" "Some x"]
      by simp
  qed
  note clear = spec_weaken[OF wclear_pass_spec[OF n sz(1)] costmult_mono_right[OF retry_costs(1)]]
  note shift = spec_weaken[OF wrebase_spec[where a="6*D", OF fit(3)] costmult_mono_right[OF retry_costs(2)]]
  show ?thesis
    unfolding wretry_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF clear])
     apply (rule spec_assertK[OF conjI[OF fit(1,2)]])
     apply (rule spec_bindK[OF specc2_K[OF retry_costs(3)]], hypsubst)
     apply (rule spec_bindK[OF shift], hypsubst)
     apply (rule spec_assertK[OF conjI[OF free sz(2)]])
     apply (rule spec_bindK[OF specc2_K[OF retry_costs(4)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF retry_costs(5)]], hypsubst)
     apply (rule spec_bindK[OF upd_K[OF slot retry_costs(6)]], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: put)
    by arith
qed

context candidate_attempt
begin

lemma saved_strict:
  assumes ok: "attempt_centers_ok cs"
  shows "length cs < 2^(2^e)"
proof -
  interpret R: wide_restarts P "(!) mass" "2^e" D "walk_radius E c P"
    by (rule wide_restarts.intro[OF G.finite_sub[OF P(1)] _ walk_radius_directed])
      (use G.vol_pos[OF P(1,2)] in \<open>simp add: G.vol_def\<close>)
  show ?thesis by (rule R.stored_count) (use ok in \<open>simp add: attempt_centers_ok_def\<close>)
qed

lemma retry_limit:
  assumes large: "6 \<le> b" "e = deep_exponent b"
  shows "(2::nat)^(2^e) \<le> (2^b)^2"
proof -
  let ?a = "(2::nat)^(2^e)"
  have rest: "?a * (2^e)^2 * b \<le> (2^b)^2"
    by (rule deep_exponent_choice(2)[OF large(1), folded large(2)])
  have "1 \<le> ((2::nat)^e)^2 * b" using large(1) by simp
  then have "?a * 1 \<le> ?a * ((2^e)^2 * b)" by (rule mult_le_mono2)
  also have "\<dots> \<le> (2^b)^2" using rest by (simp only: mult.assoc)
  finally show ?thesis by simp
qed

lemma retry_table_fits:
  assumes large: "6 \<le> b" "e = deep_exponent b" and C: "bconst B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "2^(2^e) < max_snat LENGTH('l)"
proof -
  have "(2::nat)^(2^e) \<le> (2^b)^2" by (rule retry_limit[OF large])
  also have "\<dots> \<le> B.bG" unfolding B.bG_def by simp
  also have "\<dots> \<le> B" by (rule band_mags(1)[OF C])
  also have "\<dots> < max_snat LENGTH('l)" using cube_fit(1)[OF fit] by linarith
  finally show ?thesis .
qed

definition retry_answer where
  "retry_answer cs z xs out pts y \<longleftrightarrow>
     (let ys = pushed D out pts xs in
       y = (2^(2^e) - length ys,length ys,replicate (2^(2^e) - length ys) None @ map Some ys) \<and>
       0 < 2^(2^e) - length ys \<and> attempt_centers_ok (z#cs) \<and>
       list_all2 saved_ok (z#cs) (map wsaved_abs ys))"

theorem wretry_bound:
  assumes cs: "attempt_centers_ok cs"
    and good: "list_all2 saved_ok cs (map wsaved_abs xs)"
    and hit: "deep_attempt cs = Inl (Z,s,out)"
    and pts: "records_ok out P s (map hrec pts)"
    and n: "length rs = length xs" and base: "base + length xs = 2^(2^e)"
    and C: "bconst B" and large: "6 \<le> b" "e = deep_exponent b"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wretry TYPE('l) D base (length xs) out pts (replicate base None @ map Some xs) (map Some rs) \<le>
     SPECT (emb (retry_answer cs (Z,s,out) xs out pts)
        (lift_acost ((length cs + 7*G.vol P + 6) *m Kretry)))"
proof -
  let ?ys = "pushed D out pts xs"
  have count: "length cs = length xs" using list_all2_lengthD[OF good] by simp
  have fresh: "attempt_centers_ok ((Z,s,out)#cs)" by (rule attempt_step[OF cs hit])
  have more: "length ?ys < 2^(2^e)" using saved_strict[OF fresh] count by simp
  have space: "1 \<le> base" "base - 1 = 2^(2^e) - length ?ys" using base more unfolding list.size by arith+
  have cap: "base + length xs < max_snat LENGTH('l)" using base retry_table_fits[OF large C fit] by simp
  have saved: "list_all2 saved_ok ((Z,s,out)#cs) (map wsaved_abs ?ys)"
    using save_light[OF cs hit pts good]
    by (simp only: list.map wsaved_abs_def fst_conv snd_conv trebase_eq tick_simps shifted_records)
  have len: "length pts \<le> G.vol P" using pts by (simp add: records_ok_def)
  have T: "G.vol P \<le> Tm" using G.vol_mono[OF P(1) subset_refl] Tm by arith
  have f: "6 < max_snat LENGTH('l)" "6*D < max_snat LENGTH('l)" "length pts < max_snat LENGTH('l)"
    using D_upper bconst_facts(4)[OF C] bconst_T1[OF C T] cube_fit(1)[OF fit(1)] len by linarith+
  show ?thesis
    apply (rule spec_moreK)
     apply (rule spec_postK[OF wretry_spec[where xs=xs and out=out,
       OF space(1) n[symmetric] cap f]])
     apply (simp only: retry_answer_def Let_def space(2) fresh saved)
     using more apply simp
    using count len by arith
qed

text \<open>Allow for the branch, one test and one insertion at every attempt, even
  though the terminating attempt makes no insertion. This bounds the
  sum of the operation allowances, without counting loop control.\<close>

abbreviation "retry_units cs \<equiv> length cs + 7*G.vol P + 6"
abbreviation "decision_units cs \<equiv> candidate_cost*(G.vol P+1) + (1 + retry_units cs)"

theorem decision_rate:
  assumes large: "6 \<le> b" "e = deep_exponent b" and active: "((2::nat)^b)^4 \<le> G.vol P"
  shows "attempt_charge (2^(2^e)) deep_attempt (\<lambda>cs. real (decision_units cs)) []
    \<le> real (2*candidate_cost+9) * real (G.vol P) * real (((2::nat)^b)^2)
        / (real b * real ((2::nat)^e)^2)"
proof -
  let ?t = "(2::nat)^e"
  let ?a = "(2::nat)^?t"
  let ?x = "(2::nat)^b"
  let ?M = "G.vol P"
  let ?C = "2*candidate_cost+9"
  have rest: "?a * ?t^2 * b \<le> ?x^2" by (rule deep_exponent_choice(2)[OF large(1), folded large(2)])
  have a: "?a \<le> ?M"
  proof -
    have "?a \<le> ?x^2" by (rule retry_limit[OF large])
    also have "\<dots> \<le> ?x^4" by (rule power_increasing) simp_all
    also have "\<dots> \<le> ?M" by (rule active)
    finally show ?thesis by simp
  qed
  have M: "7 \<le> ?M"
  proof -
    have "(2::nat)^6 \<le> ?x" by (rule power_increasing[OF large(1)]) simp
    then have "((2::nat)^6)^4 \<le> ?x^4" by (rule power_mono) simp
    then show ?thesis using active by simp
  qed
  have one: "real (decision_units cs) \<le> real (?C*?M)" if ok: "attempt_centers_ok cs" for cs
  proof -
    have old: "length cs < ?a" by (rule saved_strict[OF ok])
    have u: "1 + retry_units cs \<le> 9*?M" using old a M by arith
    have cand: "candidate_cost*(?M+1) \<le> candidate_cost*(2*?M)"
      by (rule mult_le_mono2) (use M in arith)
    show ?thesis by (rule of_nat_mono, rule order_trans[OF add_mono[OF cand u]]) (simp add: algebra_simps)
  qed
  have count: "attempt_charge ?a deep_attempt (\<lambda>cs. real (decision_units cs)) [] \<le> real ?a * real (?C*?M)"
    by (rule attempt_charge_bound[where ok=attempt_centers_ok, OF attempt_empty one attempt_step]) simp_all
  have "?a * (?C*?M) * (b*?t^2) = ?C * ?M * (?a * ?t^2 * b)" by (simp only: mult_ac)
  also have "\<dots> \<le> ?C * ?M * ?x^2" by (rule mult_le_mono2[OF rest])
  finally have total: "real (?a * (?C*?M) * (b*?t^2)) \<le> real (?C*?M*?x^2)" by (rule of_nat_mono)
  have pos: "0 < real b * real ?t^2" using large by simp
  show ?thesis unfolding pos_le_divide_eq[OF pos]
    by (rule order_trans[OF mult_right_mono[OF count less_imp_le[OF pos]]]) (use total in simp)
qed

lemmas wretry_llvm =
  llvm_costed_refinement[OF wretry_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wretry_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wclear_pass_llvm wclear_saved_llvm candidate_attempt.wretry_llvm
      candidate_attempt.decision_rate wfR2_Kretry})
  then () else error "Unexpected oracle in the retry operations"
\<close>

end
