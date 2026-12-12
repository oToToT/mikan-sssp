section \<open>In-place numbering of the outer array in LLVM\<close>
theory Deep_Number_W
  imports "Mikan_LLVM.Mikan_W" "Mikan_Deep_RAM.Deep_Number"
begin

type_synonym wouter_array = "(nat \<times> nat list) option list"
abbreviation "wouter_array_assn TY \<equiv> eoarray_assn (snat_assn' TY \<times>\<^sub>a vs_assn TY)"

definition wnumber_body :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<times> wouter_array \<Rightarrow>
    (nat \<times> wouter_array,ecost) nrest" where
  "wnumber_body TY i x = (case x of (last_tag,a) \<Rightarrow> doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*i < max_snat LENGTH('l) \<and> i+1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''mul'' (*) 2 i;
     k \<leftarrow> SPECc2 ''add'' (+) i 1;
     ((old,vs),a) \<leftarrow> mop_oarray_extract a j;
     a \<leftarrow> mop_oarray_upd a j (k,vs);
     RETURN (k,a) })"

definition wnumber :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wouter_array \<Rightarrow> (nat \<times> wouter_array,ecost) nrest" where
  "wnumber TY n a = wfor TY 0 n (wnumber_body TY) (0,a)"

sepref_register "wnumber_body TYPE('l::len2)" "wnumber TYPE('l::len2)"

sepref_def wnumber_body_impl is "uncurry (PR_CONST (wnumber_body TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a wouter_array_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a wouter_array_assn TYPE('l)"
  unfolding PR_CONST_def wnumber_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wnumber_impl is "uncurry (PR_CONST (wnumber TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wouter_array_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a wouter_array_assn TYPE('l)"
  unfolding PR_CONST_def wnumber_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition number_body_cost :: "(char list,nat) acost" where
  "number_body_cost = cost ''mul'' 1 + (cost ''add'' 1 + (mop_array_nth_cost + (mop_array_upd_cost + 0)))"

definition Knumber :: "(char list,nat) acost" where
  "Knumber = number_body_cost + for_it_cost + for_exit_cost"

lemma wfR2_Knumber: "wfR2 Knumber"
  by (simp add: Knumber_def number_body_cost_def for_it_cost_def for_exit_cost_def)

lemma wnumber_body_spec:
  assumes i: "2*i < length xs" and fit: "2 < max_snat LENGTH('l::len2)" "length xs < max_snat LENGTH('l)"
  shows "wnumber_body TYPE('l) i (i,map Some (core_prefix 0 i xs))
    \<le> SPECT (emb (\<lambda>a. a = (Suc i,map Some (core_prefix 0 (Suc i) xs))) (lift_acost number_body_cost))"
proof -
  let ?v = "core_prefix 0 i xs"
  let ?a = "map Some ?v"
  let ?j = "2*i"
  have j: "?j < length ?v" "?j < length ?a" using i by simp_all
  obtain old vs where v: "?v ! ?j = (old,vs)" by (cases "?v ! ?j")
  have vs: "vs = xs ! ?j" using nth_map[OF j(1), of snd] by (simp add: core_values v)
  have a: "?a ! ?j = Some (old,vs)" using nth_map[OF j(1), of Some] by (simp only: v)
  have full: "?a ! ?j \<noteq> None" using a by simp
  have empty: "?j < length (?a[?j := None])" "?a[?j := None] ! ?j = None" using j by simp_all
  note get = extract_spec[OF j(2) full, unfolded a option.sel]
  note put = upd_K[OF empty acost_le_refl, of "(i+1,vs)", unfolded costmult_one list_update_overwrite]
  have ok: "2 < max_snat LENGTH('l) \<and> 2*i < max_snat LENGTH('l) \<and> i+1 < max_snat LENGTH('l)"
    using i fit by arith
  show ?thesis unfolding wnumber_body_def prod.case number_body_cost_def
    apply (rule spec_assertK[OF ok])
    apply (rule spec_bind[OF Bucket_W.specc2_spec], hypsubst)
    apply (rule spec_bind[OF Bucket_W.specc2_spec], hypsubst)
    apply (rule spec_bind[OF get], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bind[OF put], hypsubst)
    apply (rule spec_postK[OF ret_spec])
    by (simp add: core_next[OF i] map_update vs)
qed

lemma wnumber_prefix:
  assumes len: "2*n \<le> Suc (length xs)" and fit: "2 < max_snat LENGTH('l::len2)" "length xs < max_snat LENGTH('l)"
  shows "wnumber TYPE('l) n (map Some (map (Pair 0) xs))
    \<le> SPECT (emb (\<lambda>a. a = (n,map Some (core_prefix 0 n xs))) (lift_acost ((n+1) *m Knumber)))"
proof -
  let ?I = "\<lambda>i a. a = (i,map Some (core_prefix 0 i xs))"
  have n: "n < max_snat LENGTH('l)" using fit len by arith
  have loop: "wnumber TYPE('l) n (map Some (map (Pair 0) xs))
    \<le> SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m Knumber)))"
    unfolding wnumber_def
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. number_body_cost"])
    show "?I 0 (0,map Some (map (Pair 0) xs))" by simp
    show "wfR2 number_body_cost" by (simp add: number_body_cost_def)
    show "number_body_cost + for_it_cost \<le> 1 *m Knumber" unfolding Knumber_def costmult_one
      by (rule acost_le_add_nat)
    show "for_exit_cost \<le> Knumber" unfolding Knumber_def by (rule acost_le_add_left)
  next
    fix i a assume "0 \<le> i" and i: "i < n" and a: "?I i a"
    have ix: "2*i < length xs" using i len by arith
    show "wnumber_body TYPE('l) i a \<le> SPECT (emb (?I (Suc i)) (lift_acost number_body_cost))"
      unfolding a by (rule wnumber_body_spec[OF ix fit])
  qed
  have sum: "sum_list (map (\<lambda>_. 1::nat) ys) = length ys" for ys :: "nat list" by (induction ys) simp_all
  show ?thesis using loop by (simp only: sum length_upt diff_zero)
qed

definition outer_decode where
  "outer_decode z = (tagab (fst (the z)),set (snd (the z)))"

lemma wnumber_result:
  fixes xs :: "nat list list"
  assumes len: "length xs \<le> 2*n"
  shows "map outer_decode (map Some (core_prefix 0 n xs)) = number_cores 0 (map set xs)"
proof -
  have eq: "map (map_prod id set) (number_cores j ys) = number_cores j (map set ys)"
    for j and ys :: "nat list list" by (induction j ys rule: number_cores.induct) simp_all
  have out: "outer_decode \<circ> Some = (map_prod id set \<circ> decode_core :: nat \<times> nat list \<Rightarrow> _)"
    by (auto simp: fun_eq_iff outer_decode_def decode_core_def tagab_def)
  show ?thesis by (simp only: map_map out, simp only: map_map[symmetric] core_decode[OF len] eq)
qed

theorem wnumber_bound:
  assumes len: "Suc (length xs) = 2*n" and fit: "2 < max_snat LENGTH('l::len2)" "length xs < max_snat LENGTH('l)"
  shows "wnumber TYPE('l) n (map Some (map (Pair 0) xs)) \<le>
    SPECT (emb (\<lambda>r. r = (n,map Some (tval (rnumber n (map (Pair 0) xs)))) \<and>
      map outer_decode (snd r) = number_cores 0 (map set xs)) (lift_acost ((n+1) *m Knumber)))"
proof -
  have size: "2*n \<le> Suc (length xs)" "length xs \<le> 2*n" using len by arith+
  show ?thesis by (rule spec_postK[OF wnumber_prefix[OF size(1) fit]])
    (simp only: snd_conv wnumber_result[OF size(2)] rnumber_value[OF size(1)] simp_thms)
qed

lemmas wnumber_llvm =
  llvm_costed_refinement[OF wnumber_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wnumber_bound]

context band_csr
begin

text \<open>The padded children and the unnumbered outer lists are inputs.
  Use exactly the node representation expected by the band executor.\<close>

abbreviation "numbered_node ks os \<equiv>
  (map Some ks,B.lt,128*B.bS,os,B.lw,512*B.bN)"

theorem wnumber_residual_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and run: "computed_division X depth_bits A = Inr fs" and b: "6 \<le> b"
    and ps: "set Ps = A" "sorted_wrt (<) Ps"
    and kids: "map (\<lambda>(vs,e). (set vs,e)) ks = map (frontier_child d) fs"
      "\<forall>z\<in>set ks. sorted_wrt (<) (fst z)"
    and sets: "map set xs = residual_outer_sets depth_bits (G.vol X) (8*depth_bits) A A"
      "\<forall>vs\<in>set xs. sorted_wrt (<) vs"
    and fit: "2 < max_snat LENGTH('l::len2)" "length xs < max_snat LENGTH('l)"
  shows "wnumber TYPE('l) (length ks) (map Some (map (Pair 0) xs)) \<le>
    SPECT (emb (\<lambda>r. fst r = length ks \<and>
      nabs (wnab Ps (numbered_node ks (snd r))) = residual_band_node X depth_bits A \<and>
      nsorted (wnab Ps (numbered_node ks (snd r)))) (lift_acost ((length ks+1) *m Knumber)))"
proof -
  let ?n = "length ks"
  let ?os = "map Some (core_prefix 0 ?n xs)"
  have len: "Suc (length xs) = 2*?n" using residual_outer_length[OF X inv A run b sets(1)]
    arg_cong[OF kids(1), of length] by simp
  have size: "2*?n \<le> Suc (length xs)" "length xs \<le> 2*?n" using len by arith+
  have out: "map outer_decode ?os = number_cores 0 (residual_outer_sets depth_bits (G.vol X) (8*depth_bits) A A)"
    unfolding wnumber_result[OF size(2)] sets(1) by (rule refl)
  have sorted: "\<forall>z\<in>set (core_prefix 0 ?n xs). sorted_wrt (<) (snd z)"
    using sets(2) arg_cong[OF core_values[of 0 ?n xs], of set] by force
  have nd: "nabs (wnab Ps (numbered_node ks ?os)) = residual_band_node X depth_bits A"
    unfolding wnab_def prod.case nabs_def rnode.case residual_node_assembly[OF X inv A run b]
    using out kids(1) by (simp add: outer_decode_def comp_def ps(1))
  have ns: "nsorted (wnab Ps (numbered_node ks ?os))"
    using sorted kids(2) ps(2) by (simp add: wnab_def nsorted_def)
  show ?thesis by (rule spec_postK[OF wnumber_prefix[OF size(1) fit]]) (simp only: fst_conv snd_conv nd ns simp_thms)
qed

lemmas wnumber_residual_llvm =
  llvm_costed_refinement[OF wnumber_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wnumber_residual_bound]

end

context band_ram
begin

theorem wnumber_volume_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X"
    and run: "computed_division X depth_bits A = Inr fs" and b: "6 \<le> b"
    and ps: "set Ps = A" "sorted_wrt (<) Ps"
    and kids: "map (\<lambda>(vs,e). (set vs,e)) ks = map (frontier_child d) fs"
      "\<forall>z\<in>set ks. sorted_wrt (<) (fst z)"
    and sets: "map set xs = residual_outer_sets depth_bits (G.vol X) (8*depth_bits) A A"
      "\<forall>vs\<in>set xs. sorted_wrt (<) vs"
    and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)"
  shows "wnumber TYPE('l) (length ks) (map Some (map (Pair 0) xs)) \<le>
    SPECT (emb (\<lambda>r. fst r = length ks \<and>
      nabs (wnab Ps (numbered_node ks (snd r))) = residual_band_node X depth_bits A \<and>
      nsorted (wnab Ps (numbered_node ks (snd r)))) (lift_acost ((4*G.vol A+2) *m Knumber)))"
proof -
  note width = number_fits[OF X inv A run b sets(1) C]
  have fits: "2 < max_snat LENGTH('l)" "length xs < max_snat LENGTH('l)" using fit width by arith+
  have steps: "length ks+1 \<le> 4*G.vol A+2"
    using residual_slots[OF X inv A run] arg_cong[OF kids(1), of length] by simp
  show ?thesis by (rule spec_moreK[OF wnumber_residual_bound[OF X inv A run b ps kids sets fits] steps])
qed

lemmas wnumber_volume_llvm =
  llvm_costed_refinement[OF wnumber_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wnumber_volume_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wnumber_llvm band_csr.wnumber_residual_llvm
      band_ram.wnumber_volume_llvm wfR2_Knumber})
  then () else error "Unexpected oracle while numbering the outer array"
\<close>

end
