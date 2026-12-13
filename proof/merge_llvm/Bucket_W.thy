section \<open>Vertex lists, buckets and their costs in LLVM\<close>
theory Bucket_W
  imports Dyn_Stack "Mikan_Word_Ops.Trial_W" "Mikan_Merge_RAM.Merge_Mag"
begin

text \<open>Building a split and merging its children both use arrays of
  buckets. Each occupied slot owns a growable array of vertices.
  Extracting a bucket empties its slot until the updated bucket is
  returned. The same rules for allocation, access and release apply to
  both programs.\<close>
sepref_register mop_oarray_new mop_oarray_upd

lemma stack_nth_spec: "j < length xs \<Longrightarrow> mop_dnth xs j \<le> SPECT (emb (\<lambda>v. v = xs ! j) (lift_acost mop_array_nth_cost))"
  unfolding mop_dnth_def by simp

lemma ret_spec: "RETURNT a \<le> SPECT (emb (\<lambda>r. r = a) (lift_acost 0))"
  unfolding RETURNT_alt by (auto simp: le_fun_def emb'_def lift_acost_zero)

abbreviation bk_assn :: "'l::len2 itself \<Rightarrow> nat list option list \<Rightarrow> _ \<Rightarrow> assn" where
  "bk_assn TY \<equiv> eoarray_assn (vs_assn TY)"

definition vforget :: "nat list \<Rightarrow> (unit, ecost) nrest" where
  "vforget x = SPECT (emb (\<lambda>r. r = ()) 0)"

lemma vforget_hfref: "(dfree_impl, vforget) \<in> (vs_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
proof -
  have F: "llvm_htriple (vs_assn TYPE('l) xs si) (dfree_impl si) (\<lambda>_. \<box>)" for xs si
    by (rule MK_FREED[OF dyn_free[OF is_init_snat]])
  have T: "llvm_htriple ($0 ** hn_ctxt (vs_assn TYPE('l)) xs si) (dfree_impl si)
      (\<lambda>r. (EXS x. \<up>(x = ()) ** unit_assn x r) ** hn_invalid (vs_assn TYPE('l)) xs si)" for xs si
  proof (rule htriple_pure_preI)
    assume "pure_part ($0 ** hn_ctxt (vs_assn TYPE('l)) xs si)"
    then have pb: "pure_part (vs_assn TYPE('l) xs si)" unfolding hn_ctxt_def using pure_part_split_conj by blast
    show ?thesis
      apply (rule htriple_ent_pre[OF _ htriple_ent_post[OF _ F[of xs si]]])
      subgoal unfolding hn_ctxt_def dollar_zero by (simp add: sep_algebra_simps)
      subgoal for r using pb unfolding invalid_assn_def hn_ctxt_def
        by (auto simp: entails_def sep_algebra_simps pure_def)
      done
  qed
  show ?thesis
    apply (rule hfrefI)
    apply (simp only: keep_drop_sels vforget_def)
    by (rule hnr_of_htriple[OF T, unfolded hn_ctxt_def])
qed

lemmas [sepref_fr_rules] = vforget_hfref
sepref_register vforget

definition wbpush :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list \<times> nat, ecost) nrest" where
  "wbpush TY v j bk = doN {
     (l, bk) \<leftarrow> mop_oarray_extract bk v;
     ASSERT (length l + length l + 1 < max_snat LENGTH('l));
     l \<leftarrow> mop_dpush l j;
     bk \<leftarrow> mop_oarray_upd bk v l;
     RETURN (bk, v) }"

definition wonb :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wonb TY i a = doN { e \<leftarrow> mop_dempty (snat_assn' TY) TY; mop_oarray_upd a i e }"

definition wonew :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list option list, ecost) nrest" where
  "wonew TY n = doN { a \<leftarrow> mop_oarray_new n; wfor TY 0 n (wonb TY) a }"

lemma dlen_K: "mop_dlen xs \<le> SPECT (emb (\<lambda>r. r = length xs) (lift_acost (0 *m K)))"
  unfolding mop_dlen_def by simp

lemma vforget_K: "vforget x \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding vforget_def by (simp add: lift_acost_zero)

definition blk_bp :: "(char list, nat) acost" where
  "blk_bp = mop_array_nth_cost + dpush_acost + mop_array_upd_cost"

lemma wbpush_spec:
  assumes v: "v < length bk" and f: "length (bk ! v) + length (bk ! v) + 1 < max_snat LENGTH('l::len2)"
  shows "wbpush TYPE('l) v j (map Some bk) \<le> SPECT (emb (\<lambda>r. r = (map Some (bk[v := bk ! v @ [j]]), v)) (lift_acost blk_bp))"
  unfolding wbpush_def mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def mop_dpush_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using v f
  apply (simp_all add: nth_list_update)
  apply (rule emb_leI)
   apply (simp add: map_update)
  unfolding blk_bp_def
  by (simp add: lift_acost_propagate lift_acost_cost add_ac cost_same_curr_add cost_same_curr_left_add)

lemma extract_spec:
  assumes "c < length cs" "cs ! c \<noteq> None"
  shows "mop_oarray_extract cs c \<le> SPECT (emb (\<lambda>r. r = (the (cs ! c), cs[c := None])) (lift_acost mop_array_nth_cost))"
  unfolding mop_oarray_extract_def mop_eo_extract_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use assms in simp; fail))+
  done

lemma rnone_step:
  assumes "c < length cs"
  shows "(replicate c None @ drop c cs) ! c = cs ! c" "length (replicate c None @ drop c cs) = length cs"
    "(replicate c None @ drop c cs)[c := None] = replicate (Suc c) None @ drop (Suc c) cs"
proof -
  have d: "drop c cs = cs ! c # drop (Suc c) cs" using assms by (simp add: Cons_nth_drop_Suc)
  show "(replicate c None @ drop c cs) ! c = cs ! c" unfolding d by (simp add: nth_append)
  show "length (replicate c None @ drop c cs) = length cs" using assms by simp
  show "(replicate c None @ drop c cs)[c := None] = replicate (Suc c) None @ drop (Suc c) cs"
    unfolding d by (simp add: list_update_append replicate_append_same[symmetric])
qed

lemma oarray_free_K: "set xs \<subseteq> {None} \<Longrightarrow> mop_oarray_free xs \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding mop_oarray_free_def
  by (rule spec_assertK) (assumption, simp add: consume_RETURNT lift_acost_zero ret_spec emb'_def le_fun_def)

lemma oarray_new_spec:
  "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n None) (lift_acost (cost'_narray_new n)))"
  unfolding mop_oarray_new_def mop_olist_new_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?))+

definition blk_on :: "(char list, nat) acost" where "blk_on = cost'_narray_new 0 + mop_array_upd_cost"

lemma wfR2_blk_on: "wfR2 blk_on" unfolding blk_on_def by simp

lemma wonb_spec:
  assumes "i < length a" "a ! i = None"
  shows "wonb TYPE('l::len2) i a \<le> SPECT (emb (\<lambda>r. r = a[i := Some []]) (lift_acost blk_on))"
  unfolding wonb_def mop_dempty_def mop_oarray_upd_def mop_eo_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_on_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use assms in simp; fail))+
  done

lemma wonew_spec:
  assumes n: "n < max_snat LENGTH('l::len2)" and K: "blk_on + for_it_cost \<le> K" "for_exit_cost \<le> K"
    "cost'_narray_new 1 \<le> K"
  shows "wonew TYPE('l) n \<le> SPECT (emb (\<lambda>r. r = map Some (replicate n [])) (lift_acost ((2 * n + 2) *m K)))"
proof -
  let ?I = "\<lambda>i a. a = map Some (replicate i ([] :: nat list)) @ replicate (n - i) None"
  have W: "wfor TYPE('l) 0 n (wonb TYPE('l)) (replicate n None)
      \<le> SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le n, where I = "?I" and C = "\<lambda>_. blk_on"])
    show "?I 0 (replicate n None)" by simp
    show "wfR2 blk_on" by (rule wfR2_blk_on)
    show "blk_on + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by simp_all
  next
    fix i a assume i: "0 \<le> i" "i < n" and a: "?I i a"
    have e: "n - i = Suc (n - Suc i)" using i by simp
    have upd: "(replicate i (Some ([]::nat list)) @ None # ys)[i := Some []] =
        replicate i (Some []) @ Some [] # ys" for ys
      using list_update_length[of "replicate i (Some ([]::nat list))" None ys "Some []"] by simp
    have r: "(map Some (replicate i ([]::nat list)) @ replicate (n - i) None)[i := Some []] = map Some (replicate (Suc i) []) @ replicate (n - Suc i) None"
    proof -
      have "((map Some (replicate i ([]::nat list))) @ replicate (n - i) None)[i := Some []] =
          replicate i (Some []) @ Some [] # replicate (n - Suc i) None"
        unfolding e replicate_Suc map_replicate by (rule upd)
      also have "\<dots> = map Some (replicate (Suc i) ([]::nat list)) @ replicate (n - Suc i) None"
        by (simp add: replicate_append_same[symmetric, where x="Some []"])
      finally show ?thesis .
    qed
    show "wonb TYPE('l) i a \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_on))"
      unfolding a
      apply (rule spec_postK[OF wonb_spec])
        using i apply simp
       apply (simp add: nth_append e)
      by (simp only: r)
  qed
  have N: "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n None) (lift_acost ((n + 1) *m K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(3)]])
  show ?thesis
    unfolding wonew_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_postK[OF W])
     apply simp
    by (simp add: sum_list_triv)
qed

lemma extract_K: "c < length cs \<Longrightarrow> cs ! c \<noteq> None \<Longrightarrow> mop_array_nth_cost \<le> K \<Longrightarrow>
    mop_oarray_extract cs c \<le> SPECT (emb (\<lambda>r. r = (the (cs ! c), cs[c := None])) (lift_acost (1 *m K)))"
  by (rule spec_oneK[OF extract_spec])

lemma dempty_K: "cost'_narray_new 0 \<le> K \<Longrightarrow>
    mop_dempty (snat_assn' TYPE('l::len2)) TYPE('l) \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m K)))"
  unfolding mop_dempty_def by (rule spec_oneK) simp_all

lemma some_back: "v < length bk \<Longrightarrow> (map Some bk)[v := None, v := Some (bk ! v)] = map Some bk"
  by (simp add: map_update[symmetric])

subsection \<open>Clearing a bucket\<close>

definition wclb :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list option list \<times> nat
    \<Rightarrow> (nat list option list \<times> nat, ecost) nrest" where
  "wclb TY Ps i x = (case x of (bk, _) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth Ps i;
     (l, bk) \<leftarrow> mop_oarray_extract bk v;
     vforget l;
     e \<leftarrow> mop_dempty (snat_assn' TY) TY;
     bk \<leftarrow> mop_oarray_upd bk v e;
     RETURN (bk, v) })"

definition blk_rb :: "(char list, nat) acost" where "blk_rb = mop_array_nth_cost + blk_bp"

lemma wfR2_blk_rb: "wfR2 blk_rb"
  unfolding blk_rb_def blk_bp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wclb_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length bk"
    and K: "mop_array_nth_cost \<le> K" "mop_array_upd_cost \<le> K" "cost'_narray_new 0 \<le> K"
  shows "wclb TYPE('l::len2) Ps i (map Some bk, u) \<le> SPECT (emb (\<lambda>r. fst r = map Some (bk[Ps ! i := []])) (lift_acost (4 *m K)))"
proof -
  have vl: "Ps ! i < length (map Some bk)" "map Some bk ! (Ps ! i) \<noteq> None" using v by simp_all
  show ?thesis
    unfolding wclb_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i K(1)]], hypsubst)
     apply (rule spec_bindK[OF extract_K[OF vl K(1)]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF vforget_K])
     apply (rule spec_bindK[OF dempty_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF upd_K], use v in simp, use v in simp, rule K(2), hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (simp add: map_update)
    by simp
qed

lemma clear_len [simp]: "length (fold (\<lambda>v a. a[v := []]) xs bk) = length bk"
  by (induction xs arbitrary: bk) simp_all

lemma tupt_as_tmap: "tval (tupt c g i n) = tval (tmap c g [i..<n])" "ttime (tupt c g i n) = ttime (tmap c g [i..<n])"
  by (simp_all add: tupt_eq tmap_eq)

lemma fold_ex: "fold (\<lambda>u b. b \<or> P u) [i..<n] b = (b \<or> (\<exists>u. i \<le> u \<and> u < n \<and> P u))"
proof (induction "n - i" arbitrary: i b)
  case 0 then show ?case by auto
next
  case (Suc k)
  then have i: "i < n" by simp
  have "[i..<n] = i # [Suc i..<n]" using i by (simp add: upt_conv_Cons)
  moreover have "(\<exists>u. i \<le> u \<and> u < n \<and> P u) = (P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u))"
  proof
    assume "\<exists>u. i \<le> u \<and> u < n \<and> P u"
    then obtain u where u: "i \<le> u" "u < n" "P u" by blast
    show "P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
    proof (cases "u = i")
      case True then show ?thesis using u by simp
    next
      case False then show ?thesis using u by (auto simp: Suc_le_eq)
    qed
  next
    assume "P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
    then show "\<exists>u. i \<le> u \<and> u < n \<and> P u" using i Suc_leD by blast
  qed
  ultimately show ?case using Suc(1)[of "Suc i" "b \<or> P i"] Suc(2) by auto
qed

lemma texr_as_fold: "tval (texr c P i n) = tval (tfoldl c (\<lambda>u b. b \<or> P u) [i..<n] False)"
    "ttime (texr c P i n) = ttime (tfoldl c (\<lambda>u b. b \<or> P u) [i..<n] False)"
  by (simp_all add: texr_eq tfoldl_parts fold_ex)

end
