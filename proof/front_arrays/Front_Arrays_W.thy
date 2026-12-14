section \<open>Growable stacks and adjacency arrays for the public input\<close>
theory Front_Arrays_W
  imports "Mikan_Front_RAM.Front_RAM" "Mikan_Transfer_LLVM.Transfer_Cost"
    "Mikan_Batch_Gridwords.Grid_Gate_W"
begin
hide_const (open) Correctness.cost

context
  fixes A :: "'a \<Rightarrow> 'c::llvm_rep \<Rightarrow> assn" and z :: 'a
  assumes INIT: "GEN_ALGO z (is_init A)"
begin
lemmas A_pure = Dyn.A_pure[OF INIT]
lemmas A_free = Dyn.A_free[OF INIT]
lemmas A_array_free = Dyn.A_array_free[OF INIT]
lemmas dyn_modify = Dyn.dyn_modify[OF INIT]
lemmas dyn_read = Dyn.dyn_read[OF INIT]

definition dlast :: "'a list \<times> nat \<times> nat \<Rightarrow> ('a, ecost) nrest" where
  "dlast s = (case s of (c, n, cap) \<Rightarrow> doN { ASSERT (0 < n); m \<leftarrow> SPECc2 ''sub'' (-) n 1; mop_array_nth c m })"

definition dpop :: "'a list \<times> nat \<times> nat \<Rightarrow> ('a list \<times> nat \<times> nat, ecost) nrest" where
  "dpop s = (case s of (c, n, cap) \<Rightarrow> doN { ASSERT (0 < n); m \<leftarrow> SPECc2 ''sub'' (-) n 1; RETURN (c, m, cap) })"

definition dset :: "'a list \<times> nat \<times> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('a list \<times> nat \<times> nat, ecost) nrest" where
  "dset s i x = (case s of (c, n, cap) \<Rightarrow> doN { c \<leftarrow> mop_array_upd c i x; RETURN (c, n, cap) })"

lemma dlast_spec:
  assumes "0 < n" "n \<le> length c"
  shows "dlast (c, n, cap) \<le> SPECT (emb (\<lambda>v. v = c ! (n - 1)) (lift_acost (cost ''sub'' 1 + mop_array_nth_cost)))"
  unfolding dlast_def SPECc2_def prod.case mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma dpop_spec:
  assumes "0 < n"
  shows "dpop (c, n, cap) \<le> SPECT (emb (\<lambda>y. y = (c, n - 1, cap)) (lift_acost (cost ''sub'' 1)))"
  unfolding dpop_def SPECc2_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_cost one_enat_def)

lemma dset_spec:
  assumes "i < length c"
  shows "dset (c, n, cap) i x \<le> SPECT (emb (\<lambda>y. y = (c[i := x], n, cap)) (lift_acost mop_array_upd_cost))"
  unfolding dset_def prod.case mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_propagate lift_acost_cost one_enat_def add_ac)

sepref_register dlast dpop dset

sepref_def dlast_impl is "dlast"
  :: "((raw_dyn_assn A) :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dlast_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def dpop_impl is "dpop"
  :: "((raw_dyn_assn A) :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d \<rightarrow>\<^sub>a ((raw_dyn_assn A) :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dpop_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def dset_impl is "uncurry2 dset"
  :: "((raw_dyn_assn A) :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d *\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)\<^sup>k *\<^sub>a A\<^sup>k
      \<rightarrow>\<^sub>a ((raw_dyn_assn A) :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dset_def by sepref

lemmas dlast_conc = llvm_costed_refinement[OF dlast_impl.refine[to_hnr, unfolded APP_def], OF dlast_spec]

lemmas dpop_conc = llvm_costed_refinement[OF dpop_impl.refine[to_hnr, unfolded APP_def], OF dpop_spec]
lemmas dset_conc = llvm_costed_refinement[OF dset_impl.refine[to_hnr, unfolded APP_def], OF dset_spec]

lemma dlast_triple0:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes ne: "xs \<noteq> []"
  shows "llvm_htriple ($lift_acost (cost ''sub'' 1 + mop_array_nth_cost) ** hn_ctxt (dyn_assn A) xs si ** \<box>) (dlast_impl si)
     (\<lambda>r. (EXS v. \<up>(v = last xs) ** A v r) ** hn_ctxt (dyn_assn A) xs si ** \<box>)"
proof (rule dyn_read)
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have n: "0 < n" "n \<le> length c" using c ne by auto
  have ne': "take n c \<noteq> []" using n by (cases c) auto
  have "last (take n c) = take n c ! (n - 1)" using last_conv_nth[OF ne'] n by (simp add: min_def)
  then have e: "c ! (n - 1) = last xs" using c n by simp
  show "llvm_htriple ($lift_acost (cost ''sub'' 1 + mop_array_nth_cost) ** hn_ctxt (raw_dyn_assn A) (c, n, cap) si ** \<box>)
      (dlast_impl si) (\<lambda>r. (EXS v. \<up>(v = last xs) ** A v r) ** hn_ctxt (raw_dyn_assn A) (c, n, cap) si ** \<box>)"
    unfolding sep_conj_empty using dlast_conc[OF n, of cap si] unfolding e .
qed

lemmas dlast_triple = dlast_triple0[unfolded sep_conj_empty]

lemma dpop_triple0:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes ne: "xs \<noteq> []"
  shows "llvm_htriple ($lift_acost (cost ''sub'' 1) ** hn_ctxt (dyn_assn A) xs si ** \<box>) (dpop_impl si)
     (\<lambda>r. (EXS ys. \<up>(ys = butlast xs) ** (dyn_assn A) ys r) ** hn_invalid (dyn_assn A) xs si ** \<box>)"
proof (rule dyn_modify[where C = "\<lambda>n cap. cost ''sub'' 1" and N = "\<lambda>n cap. n - 1" and CP = "\<lambda>n cap. cap"
    and Q = "\<lambda>c n cap y. y = (c, n - 1, cap)"])
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have n: "0 < n" using c ne by auto
  show "llvm_htriple ($lift_acost (cost ''sub'' 1) ** hn_ctxt (raw_dyn_assn A) (c, n, cap) si ** \<box>) (dpop_impl si)
      (\<lambda>r. (EXS y. \<up>(y = (c, n - 1, cap)) ** (raw_dyn_assn A) y r) ** hn_invalid (raw_dyn_assn A) (c, n, cap) si ** \<box>)"
    unfolding sep_conj_empty by (rule dpop_conc[OF n])
  have "dphi (n - 1) cap \<le> dphi n cap" unfolding dphi_def by (rule costmult_mono_nat) simp
  then show "cost ''sub'' 1 + dphi (n - 1) cap \<le> cost ''sub'' 1 + dphi n cap"
    by (rule acost_add_mono_nat[OF acost_le_refl])
next
  fix c n cap c2 n2 cap2 assume c: "length c = cap" "n \<le> cap" "xs = take n c" and q: "(c2, n2, cap2) = (c, n - 1, cap)"
  then show "n2 = n - 1 \<and> cap2 = cap \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = butlast xs"
    by (auto simp: butlast_take)
qed

lemmas dpop_triple = dpop_triple0[unfolded sep_conj_empty]

lemma dset_triple:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word" and ii :: "'l word"
  assumes i: "i < length xs"
  shows "llvm_htriple ($lift_acost mop_array_upd_cost ** hn_ctxt (dyn_assn A) xs si ** hn_val snat_rel i ii ** hn_ctxt A x xi)
     (dset_impl si ii xi)
     (\<lambda>r. (EXS ys. \<up>(ys = xs[i := x]) ** (dyn_assn A) ys r) ** hn_invalid (dyn_assn A) xs si ** hn_val snat_rel i ii ** hn_ctxt A x xi)"
proof (rule dyn_modify[where C = "\<lambda>n cap. mop_array_upd_cost" and N = "\<lambda>n cap. n" and CP = "\<lambda>n cap. cap"
    and Q = "\<lambda>c n cap y. y = (c[i := x], n, cap)"])
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have l: "i < length c" using c i by auto
  show "llvm_htriple ($lift_acost mop_array_upd_cost ** hn_ctxt (raw_dyn_assn A) (c, n, cap) si ** hn_val snat_rel i ii ** hn_ctxt A x xi)
      (dset_impl si ii xi)
      (\<lambda>r. (EXS y. \<up>(y = (c[i := x], n, cap)) ** (raw_dyn_assn A) y r) ** hn_invalid (raw_dyn_assn A) (c, n, cap) si
        ** hn_val snat_rel i ii ** hn_ctxt A x xi)"
    by (rule dset_conc[OF l])
  show "mop_array_upd_cost + dphi n cap \<le> mop_array_upd_cost + dphi n cap" by (rule acost_le_refl)
next
  fix c n cap c2 n2 cap2 assume c: "length c = cap" "n \<le> cap" "xs = take n c" and q: "(c2, n2, cap2) = (c[i := x], n, cap)"
  then show "n2 = n \<and> cap2 = cap \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = xs[i := x]"
    by (auto simp: take_update_swap)
qed

end

definition mop_dlast :: "'a list \<Rightarrow> ('a, ecost) nrest" where
  "mop_dlast xs = doN { ASSERT (xs \<noteq> []); SPECT (emb (\<lambda>v. v = last xs) (lift_acost (cost ''sub'' 1 + mop_array_nth_cost))) }"

definition mop_dpop :: "'a list \<Rightarrow> ('a list, ecost) nrest" where
  "mop_dpop xs = doN { ASSERT (xs \<noteq> []); SPECT (emb (\<lambda>ys. ys = butlast xs) (lift_acost (cost ''sub'' 1))) }"
definition mop_dset :: "'a list \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('a list, ecost) nrest" where
  "mop_dset xs i x = doN { ASSERT (i < length xs); SPECT (emb (\<lambda>ys. ys = xs[i := x]) (lift_acost mop_array_upd_cost)) }"

context
  fixes A :: "'a \<Rightarrow> 'c::llvm_rep \<Rightarrow> assn" and z :: 'a
  assumes INIT: "GEN_ALGO z (is_init A)"
begin

lemma dlast_hfref: "(dlast_impl, mop_dlast) \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dlast_def)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dlast_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

lemma dpop_hfref: "(dpop_impl, mop_dpop) \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d \<rightarrow>\<^sub>a dyn_assn A"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dpop_def)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dpop_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

lemma dset_hfref: "(uncurry2 dset_impl, uncurry2 mop_dset)
    \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d *\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)\<^sup>k *\<^sub>a A\<^sup>k \<rightarrow>\<^sub>a dyn_assn A"
  apply (rule hfrefI)
  apply (clarsimp simp only: prod.case uncurry_apply split: prod.splits)
  apply (simp only: hfprod_fst_snd keep_drop_sels prod_assn_def prod.case mop_dset_def sep_conj_assoc)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dset_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

end

sepref_register mop_dlast mop_dpop mop_dset
lemmas [sepref_fr_rules] = dlast_hfref dpop_hfref dset_hfref

named_theorems public_word_checks

section \<open>The public word-machine input check\<close>

abbreviation "wpub_arc_assn TY \<equiv>
  snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY"
abbreviation "wpub_arcs_assn TY \<equiv> array_assn (wpub_arc_assn TY)"

definition wpub_input_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow>
    nat \<Rightarrow> bool \<Rightarrow> (bool,ecost) nrest" where
  "wpub_input_at TY n A i ok = doN {
     (u,v,z) \<leftarrow> mop_array_nth A i;
     p \<leftarrow> SPECc2 ''icmp_slt'' (<) u n;
     q \<leftarrow> SPECc2 ''icmp_slt'' (<) v n;
     r \<leftarrow> SPECc2 ''and'' (\<and>) p q;
     SPECc2 ''and'' (\<and>) ok r }"

definition wpub_input :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (bool,ecost) nrest" where
  "wpub_input TY n m s A = doN {
     ok \<leftarrow> wfor TY 0 m (wpub_input_at TY n A) True;
     sn \<leftarrow> SPECc2 ''icmp_slt'' (<) s n;
     SPECc2 ''and'' (\<and>) sn ok }"

sepref_register "wpub_input TYPE('l::len2)"

sepref_def wpub_input_impl is "uncurry3 (PR_CONST (wpub_input TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wpub_input_def wpub_input_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_input0 :: "(char list,nat) acost" where
  "Kpub_input0 = mop_array_nth_cost + (cost ''icmp_slt'' 1 + (cost ''and'' 1 + (for_it_cost + for_exit_cost)))"

lemma Kpub_input0_parts:
  "mop_array_nth_cost \<le> Kpub_input0" "cost ''icmp_slt'' 1 \<le> Kpub_input0" "cost ''and'' 1 \<le> Kpub_input0"
  "for_it_cost \<le> Kpub_input0" "for_exit_cost \<le> Kpub_input0"
  unfolding Kpub_input0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_input0: "wfR2 Kpub_input0" unfolding Kpub_input0_def for_it_cost_def for_exit_cost_def by simp

definition Kpub_input :: "(char list,nat) acost" where "Kpub_input = 3 *m Kpub_input0"

lemma wfR2_Kpub_input: "wfR2 Kpub_input"
  unfolding Kpub_input_def by (rule wfR2_costmult[OF wfR2_Kpub_input0])

lemma wpub_input_at_spec:
  assumes i: "i < length A"
  shows "wpub_input_at TYPE('l::len2) n A i ok \<le> SPECT
    (emb (\<lambda>r. r = (ok \<and> (case A!i of (u,v,z) \<Rightarrow> u<n \<and> v<n)))
      (lift_acost (5 *m Kpub_input0)))"
proof -
  obtain u v z where a: "A ! i = (u,v,z)" by (cases "A ! i") (auto split: prod.splits)
  note P = Kpub_input0_parts
  show ?thesis unfolding wpub_input_at_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i P(1)]], hypsubst)
     apply (simp only: a prod.case)
     apply (rule spec_bindK[OF specc2_K[OF P(2)]], hypsubst)+
     apply (rule spec_bindK[OF specc2_K[OF P(3)]], hypsubst)
     apply (rule specc2_K[OF P(3)])
    by simp
qed

lemma wpub_input_simr:
  assumes m: "m = length A" "m < max_snat LENGTH('l::len2)"
  shows "simr (=) Kpub_input (tinput n A s) (wpub_input TYPE('l) n m s A)"
proof -
  let ?C = Kpub_input0
  let ?H = "\<lambda>(u,v,z). u<n \<and> v<n"
  let ?I = "\<lambda>i b. b = list_all ?H (take i A)"
  have S: "wfor TYPE('l) 0 m (wpub_input_at TYPE('l) n A) True \<le> SPECT
     (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 6) [0..<m]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 5 *m ?C"])
    show "?I 0 True" by simp
    show "wfR2 (5 *m ?C)" by (rule wfR2_costmult[OF wfR2_Kpub_input0])
    have C: "(5+1::nat) = 6" by simp
    have E: "(5 *m ?C) + (1 *m ?C) = 6 *m ?C" using costmult_add_left[of 5 1 ?C] unfolding C by (rule sym)
    show "(5 *m ?C) + for_it_cost \<le> 6 *m ?C" unfolding E[symmetric] costmult_one
      by (rule acost_add_mono_nat[OF acost_le_refl Kpub_input0_parts(4)])
    show "for_exit_cost \<le> ?C" by (rule Kpub_input0_parts(5))
  next
    fix i b assume i: "0 \<le> i" "i < m" and B: "?I i b"
    have j: "i < length A" using i m(1) by simp
    show "wpub_input_at TYPE('l) n A i b \<le> SPECT (emb (?I (Suc i)) (lift_acost (5 *m ?C)))"
      by (rule spec_postK[OF wpub_input_at_spec[OF j]])
        (simp add: B take_Suc_conv_app_nth[OF j])
  qed
  have Q: "wfor TYPE('l) 0 m (wpub_input_at TYPE('l) n A) True \<le> SPECT
     (emb (\<lambda>r. r = list_all ?H A) (lift_acost ((6 * m+1) *m ?C)))"
    using S m(1) by (simp add: sum_list_triv mult.commute)
  have H: "wpub_input TYPE('l) n m s A \<le> SPECT (emb (\<lambda>r. r = valid_unbounded_input n A s)
      (lift_acost (((6 * m+1) + (1+1)) *m ?C)))"
    unfolding wpub_input_def valid_unbounded_input_def
    apply (rule spec_bindK[OF Q], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_input0_parts(2)]], hypsubst)
    by (rule specc2_K[OF Kpub_input0_parts(3)])
  have c: "(6 * m+1) + (1+1) \<le> (3 * length A+2) * 3" using m(1) by presburger
  show ?thesis unfolding simr_def tinput_eq tick_simps Kpub_input_def costmult_assoc
    by (rule spec_weaken[OF H costmult_mono_left[OF c]])
qed

lemmas wpub_input_llvm =
  llvm_costed_refinement[OF wpub_input_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_input_simr[unfolded simr_def]]

section \<open>Public adjacency and weighted adjacency on the word machine\<close>

definition wpub_append :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a list option list
      \<Rightarrow> ('a list option list \<times> nat,ecost) nrest" where
  "wpub_append TY u x b = doN {
     (row,b) \<leftarrow> mop_oarray_extract b u;
     ASSERT (length row + length row + 1 < max_snat LENGTH('l));
     row \<leftarrow> mop_dpush row x;
     b \<leftarrow> mop_oarray_upd b u row;
     RETURN (b,u) }"

definition wpub_bucket_at :: "'l::len2 itself \<Rightarrow> (arc \<Rightarrow> 'a) \<Rightarrow> arc list
      \<Rightarrow> nat \<Rightarrow> 'a list option list \<times> nat \<Rightarrow> ('a list option list \<times> nat,ecost) nrest" where
  "wpub_bucket_at TY f A i state = (case state of (b,k) \<Rightarrow> doN {
      (u,v,z) \<leftarrow> mop_array_nth A i;
      wpub_append TY u (f (u,v,z)) b })"

definition wpub_bucket_loop :: "'l::len2 itself \<Rightarrow> (arc \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> 'a list option list \<Rightarrow> ('a list option list,ecost) nrest" where
  "wpub_bucket_loop TY f m A b = doN {
      (b,_) \<leftarrow> wfor TY 0 m (wpub_bucket_at TY f A) (b,0);
      RETURN b }"

definition wpub_bucket :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> (nat list option list,ecost) nrest" where
  "wpub_bucket TY n m A = doN {
      b \<leftarrow> wonew TY n;
      wpub_bucket_loop TY (\<lambda>(_,v,_). v) m A b }"

definition wpub_bucket_w :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> ((nat \<times> int) list option list,ecost) nrest" where
  "wpub_bucket_w TY n m A = doN {
      b \<leftarrow> wsrt_alloc TY n;
      wpub_bucket_loop TY (\<lambda>(_,v,z). (v,z)) m A b }"

sepref_register "wpub_bucket TYPE('l::len2)" "wpub_bucket_w TYPE('l::len2)"

sepref_def wpub_bucket_impl is "uncurry2 (PR_CONST (wpub_bucket TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wpub_bucket_def wpub_bucket_loop_def wpub_bucket_at_def wpub_append_def
    wonew_def wonb_def wfor_def
  apply (simp only: prod.case)
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_bucket_w_impl is "uncurry2 (PR_CONST (wpub_bucket_w TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a eoarray_assn (darc_assn TYPE('l))"
  unfolding PR_CONST_def wpub_bucket_w_def wpub_bucket_loop_def wpub_bucket_at_def wpub_append_def
    wsrt_alloc_def wsrt_alloc_at_def wfor_def
  apply (simp only: prod.case)
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma pub_bucket_snoc:
  assumes V: "\<And>x. x \<in> set xs \<Longrightarrow> fst x < n" and a: "fst a < n"
  shows "bucket fst f n (xs @ [a]) =
    (bucket fst f n xs)[fst a := bucket fst f n xs ! fst a @ [f a]]"
proof (rule nth_equalityI)
  show "length (bucket fst f n (xs @ [a])) =
    length ((bucket fst f n xs)[fst a := bucket fst f n xs ! fst a @ [f a]])"
    by (simp add: bucket_length)
next
  fix u assume "u < length (bucket fst f n (xs @ [a]))"
  then have u: "u < n" by (simp add: bucket_length)
  have A: "fst x < n" if "x \<in> set (xs @ [a])" for x
    using V[of x] a that by auto
  have U: "fst a < length (bucket fst f n xs)" using a by (simp add: bucket_length)
  have X: "bucket fst f n (xs @ [a]) ! u = map f (filter (\<lambda>x. fst x = u) (xs @ [a]))"
    by (rule bucket_nth[OF A u])
  show "bucket fst f n (xs @ [a]) ! u =
    (bucket fst f n xs)[fst a := bucket fst f n xs ! fst a @ [f a]] ! u"
    unfolding nth_list_update[OF U] X
    by (cases "fst a = u") (simp_all add: bucket_nth[OF V u] bucket_nth[OF V a])
qed

lemma pub_bucket_row_le:
  assumes V: "\<And>x. x \<in> set xs \<Longrightarrow> fst x < n" and u: "u < n"
  shows "length (bucket fst f n xs ! u) \<le> length xs"
proof -
  have X: "bucket fst f n xs ! u = map f (filter (\<lambda>x. fst x = u) xs)"
    by (rule bucket_nth[OF V u])
  show ?thesis unfolding X length_map by (rule length_filter_le)
qed

lemma pub_tbucket_time:
  fixes kf :: "'a::mag \<Rightarrow> nat" and f :: "'a \<Rightarrow> 'b::mag"
  shows "ttime (tbucket kf f n xs) = n + 7 * length xs + 3"
proof -
  have A: "ttime (tfold (\<lambda>x a. step (c::nat) (g x a)) ys a) = c * length ys + 1"
    for c ys and g :: "'a \<Rightarrow> 'b list list \<Rightarrow> 'b list list" and a
    by (induction ys arbitrary: a) (simp_all add: add_ac)
  show ?thesis unfolding tbucket_def
    by (simp only: tick_simps A length_rev)
qed

definition Kpub_bucket :: "(char list,nat) acost" where
  "Kpub_bucket = (blk_on + for_it_cost) + (cost'_narray_new 1 + (for_exit_cost +
     ((mop_array_nth_cost + blk_bp) + for_it_cost)))"

lemma Kpub_bucket_parts:
  "blk_on + for_it_cost \<le> Kpub_bucket" "cost'_narray_new 1 \<le> Kpub_bucket" "for_exit_cost \<le> Kpub_bucket"
  "(mop_array_nth_cost + blk_bp) + for_it_cost \<le> Kpub_bucket"
  unfolding Kpub_bucket_def for_it_cost_def for_exit_cost_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_blk_bp_pub: "wfR2 blk_bp" unfolding blk_bp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wfR2_Kpub_bucket: "wfR2 Kpub_bucket"
  unfolding Kpub_bucket_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_on wfR2_blk_bp_pub)

lemma wpub_append_spec:
  assumes u: "u < length b" and sz: "length (b ! u) + length (b ! u) + 1 < max_snat LENGTH('l::len2)"
  shows "wpub_append TYPE('l) u x (map Some b) \<le> SPECT
     (emb (\<lambda>r. r = (map Some (b[u := b ! u @ [x]]),u)) (lift_acost blk_bp))"
  unfolding wpub_append_def mop_oarray_extract_def mop_eo_extract_def mop_dpush_def mop_oarray_upd_def mop_eo_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (use u in \<open>auto simp: map_update\<close>; fail),
    (unfold blk_bp_def lift_acost_propagate lift_acost_cost)?, sc_solve,
    (simp add: sym_cost_simps lift_acost_zero)?) | (use u sz in \<open>simp add: nth_list_update\<close>; fail))+
  done

lemma wpub_bucket_at_spec:
  assumes i: "i < length A" and u: "fst (A ! i) < length b"
    and sz: "length (b ! fst (A ! i)) + length (b ! fst (A ! i)) + 1 < max_snat LENGTH('l::len2)"
  shows "wpub_bucket_at TYPE('l) f A i (map Some b,k) \<le> SPECT
     (emb (\<lambda>r. r = (map Some (b[fst (A ! i) := b ! fst (A ! i) @ [f (A ! i)]]),fst (A ! i)))
       (lift_acost (mop_array_nth_cost + blk_bp)))"
proof -
  obtain x y z where A: "A ! i = (x,y,z)" by (cases "A ! i") (auto split: prod.splits)
  have N: "mop_array_nth A i \<le> SPECT (emb (\<lambda>r. r = A ! i) (lift_acost mop_array_nth_cost))"
    using nth_K[OF i acost_le_refl] by (simp only: costmult_one)
  show ?thesis
    unfolding wpub_bucket_at_def prod.case
    apply (rule spec_bind[OF N], hypsubst)
    unfolding A prod.case fst_conv using u sz unfolding A fst_conv
    by (rule wpub_append_spec)
qed

lemma wpub_bucket_loop_spec:
  assumes m: "m = length A" "m < max_snat LENGTH('l::len2)" "2 * m + 1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "wpub_bucket_loop TYPE('l) f m A (map Some (replicate n [])) \<le> SPECT
    (emb (\<lambda>r. r = map Some (bucket fst f n A)) (lift_acost ((m+1) *m Kpub_bucket)))"
proof -
  let ?B = "\<lambda>i. bucket fst f n (take i A)"
  let ?I = "\<lambda>i b. fst (b :: _ \<times> nat) = map Some (?B i)"
  let ?c = "mop_array_nth_cost + blk_bp"
  have L: "wfor TYPE('l) 0 m (wpub_bucket_at TYPE('l) f A) (map Some (replicate n []),0) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<m]) + 1) *m Kpub_bucket)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. ?c"])
    show "?I 0 (map Some (replicate n []),0)" by (simp add: bucket_def)
    show "wfR2 ?c" using wfR2_blk_bp_pub by simp
    show "?c + for_it_cost \<le> 1 *m Kpub_bucket" using Kpub_bucket_parts(4) by simp
    show "for_exit_cost \<le> Kpub_bucket" by (rule Kpub_bucket_parts(3))
  next
    fix i bs assume i: "0 \<le> i" "i < m" and B: "?I i bs"
    obtain b r where G: "bs = (b,r)" by (cases bs)
    have R: "bs = (map Some (?B i),r)" using B unfolding G fst_conv by simp
    have j: "i < length A" using m(1) i by simp
    have t: "fst a < n" if "a \<in> set (take i A)" for a
      using that set_take_subset[of i A] by (auto intro: V)
    have u: "fst (A ! i) < n" by (rule V[OF nth_mem[OF j]])
    have l: "length (?B i ! fst (A ! i)) \<le> length (take i A)" by (rule pub_bucket_row_le[OF t u])
    have tlen: "length (take i A) \<le> length A" by simp
    have s: "length (?B i ! fst (A ! i)) + length (?B i ! fst (A ! i)) + 1 < max_snat LENGTH('l)"
      using l tlen m(1,3) by presburger
    have e: "?B (Suc i) = (?B i)[fst (A ! i) := ?B i ! fst (A ! i) @ [f (A ! i)]]"
      unfolding take_Suc_conv_app_nth[OF j] by (rule pub_bucket_snoc[OF t u])
    have x: "fst (A ! i) < length (?B i)" using u by (simp add: bucket_length)
    show "wpub_bucket_at TYPE('l) f A i bs \<le> SPECT (emb (?I (Suc i)) (lift_acost ?c))"
      unfolding R by (rule spec_postK[OF wpub_bucket_at_spec[OF j x s]]) (simp add: e)
  qed
  have R: "wfor TYPE('l) 0 m (wpub_bucket_at TYPE('l) f A) (map Some (replicate n []),0) \<le> SPECT
    (emb (\<lambda>b. fst b = map Some (bucket fst f n A)) (lift_acost ((m+1) *m Kpub_bucket)))"
    using L m(1) by (simp add: sum_list_triv)
  show ?thesis unfolding wpub_bucket_loop_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF R])
     apply (simp only: split_beta)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wpub_bucket_open:
  fixes base :: "('a::mag list option list,ecost) nrest"
  assumes N: "base \<le> SPECT (emb (\<lambda>r. r = map Some (replicate n [])) (lift_acost ((2 * n+2) *m Kpub_bucket)))"
    and m: "m = length A" "m < max_snat LENGTH('l::len2)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "simr (\<lambda>r p. r = map Some p) (2 *m Kpub_bucket) (tbucket fst f n A)
    (doN { b \<leftarrow> base; wpub_bucket_loop TYPE('l) f m A b })"
proof -
  have S: "(doN { b \<leftarrow> base; wpub_bucket_loop TYPE('l) f m A b }) \<le> SPECT
    (emb (\<lambda>r. r = map Some (bucket fst f n A))
      (lift_acost (((2 * n+2)+(m+1)) *m Kpub_bucket)))"
    by (rule spec_bindK[OF N], hypsubst, rule wpub_bucket_loop_spec[OF m V])
  have C: "(2 * n+2)+(m+1) \<le> (n+7 * length A+3) * 2" using m(1) by presburger
  show ?thesis unfolding simr_def tbucket(1) pub_tbucket_time costmult_assoc
    by (rule spec_weaken[OF S costmult_mono_left[OF C]])
qed

lemma wpub_bucket_simr:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length A" "m < max_snat LENGTH('l)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "simr (\<lambda>r p. r = map Some p) (2 *m Kpub_bucket) (tbucket fst (\<lambda>(_,v,_). v) n A)
    (wpub_bucket TYPE('l) n m A)"
  unfolding wpub_bucket_def
  by (rule wpub_bucket_open[OF wonew_spec[OF n Kpub_bucket_parts(1,3,2)] m V])

lemma wpub_bucket_w_simr:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length A" "m < max_snat LENGTH('l)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "simr (\<lambda>r p. r = map Some p) (2 *m Kpub_bucket) (tbucket fst (\<lambda>(_,v,z). (v,z)) n A)
    (wpub_bucket_w TYPE('l) n m A)"
  unfolding wpub_bucket_w_def
  by (rule wpub_bucket_open[OF wsrt_alloc_spec[OF n Kpub_bucket_parts(1,3,2)] m V])

lemmas wpub_bucket_llvm =
  llvm_costed_refinement[OF wpub_bucket_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_bucket_simr[unfolded simr_def]]

lemmas wpub_bucket_w_llvm =
  llvm_costed_refinement[OF wpub_bucket_w_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_bucket_w_simr[unfolded simr_def]]

section \<open>Reachability compaction: dense vertex ids\<close>

definition wpub_cid_at :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "wpub_cid_at ns i c = doN { v \<leftarrow> mop_dnth ns i; mop_array_upd c v i }"

definition wpub_cid :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wpub_cid TY n ns = doN {
     k \<leftarrow> mop_dlen ns;
     c \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     c \<leftarrow> wfor TY 0 k (wpub_cid_at ns) c;
     RETURN (k,c) }"

sepref_register "wpub_cid TYPE('l::len2)"

sepref_def wpub_cid_impl is "uncurry (PR_CONST (wpub_cid TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a cpnat_assn TYPE('l)"
  unfolding PR_CONST_def wpub_cid_def wpub_cid_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_cid :: "(char list,nat) acost" where
  "Kpub_cid = Kix + cost'_narray_new 1"

lemma wfR2_Kpub_cid: "wfR2 Kpub_cid"
  by (simp add: Kpub_cid_def wfR2_Kix)

lemma wpub_cid_at_spec:
  assumes "i < length ns" "ns ! i < length c"
  shows "wpub_cid_at ns i c \<le> SPECT (emb (\<lambda>r. r = c[ns ! i := i]) (lift_acost blk_ix))"
  unfolding wpub_cid_at_def blk_ix_def
  by (rule spec_bind[OF stack_nth_spec[OF assms(1)]]) (use assms(2) in \<open>simp add: array_upd_spec\<close>)

lemma wpub_tfold_const:
  "ttime (tfold (\<lambda>x st. step (t::nat) (f x st)) xs s) = t * length xs + 1"
  by (induction xs arbitrary: s) (simp_all add: add_ac)

lemma wpub_tcid_time:
  "ttime (tcid n ns) = (n + 1) + (3 * length ns + 1)"
  unfolding tcid_def by (simp only: tick_simps wpub_tfold_const length_upt diff_zero)

lemma wpub_cid_simr:
  assumes V: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and k: "length ns < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r p. r = (length ns,p)) Kpub_cid (tcid n ns) (wpub_cid TYPE('l) n ns)"
proof -
  let ?k = "length ns"
  let ?base = "replicate n (0::nat)"
  let ?F = "\<lambda>i (a::nat list). a[ns ! i := i]"
  let ?I = "\<lambda>i c. c = fold ?F [0..<i] ?base"
  let ?K = Kpub_cid
  have E: "for_exit_cost \<le> ?K" and S: "blk_ix + for_it_cost \<le> ?K"
    unfolding Kpub_cid_def Kix_def
    by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have L: "wfor TYPE('l) 0 ?k (wpub_cid_at ns) ?base \<le> SPECT (emb (?I ?k)
    (lift_acost ((sum_list (map (\<lambda>_. 1::nat) [0..<?k]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le k, where I="?I" and C="\<lambda>_. blk_ix"])
    show "?I 0 ?base" by simp
    show "wfR2 blk_ix" by (simp add: blk_ix_def)
    show "for_exit_cost \<le> ?K" by (rule E)
    show "blk_ix + for_it_cost \<le> 1 *m ?K" using S by (simp only: costmult_one)
  next
    fix i c assume i: "i < ?k" and I: "?I i c"
    have l: "length (fold ?F js a) = length (a::nat list)" for js a
      by (induction js arbitrary: a) simp_all
    have v: "ns ! i < length c" using V[OF nth_mem[OF i]] I by (simp add: l)
    show "wpub_cid_at ns i c \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_ix))"
      using wpub_cid_at_spec[OF i v] I by simp
  qed
  have Ln: "wfor TYPE('l) 0 ?k (wpub_cid_at ns) ?base \<le> SPECT
    (emb (\<lambda>r. r = tval (tcid n ns)) (lift_acost ((?k+1) *m ?K)))"
    using L by (simp add: tcid(1) sum_list_triv)
  have N: "mop_array_new (snat_assn' TYPE('l)) (0::nat) n \<le> SPECT
    (emb (\<lambda>x. x = ?base) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K]) (simp add: Kpub_cid_def acost_le_add_left)
  have X: "wpub_cid TYPE('l) n ns \<le> SPECT (emb (\<lambda>x. x = (?k,tval (tcid n ns)))
    (lift_acost ((0 + ((n+1) + ((?k+1) + 0))) *m ?K)))"
    unfolding wpub_cid_def
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    apply (rule spec_bindK[OF Ln], hypsubst)
    by (rule spec_retK) simp
  show ?thesis unfolding simr_def
    by (rule spec_moreK[OF X]) (simp add: wpub_tcid_time)
qed

lemmas wpub_cid_llvm =
  llvm_costed_refinement[OF wpub_cid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_cid_simr[unfolded simr_def]]

end
