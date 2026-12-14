section \<open>Distributing all stored cuts in two scans\<close>
theory Batch_Arrays_W
  imports Batch_Packed Copy_Records_W
begin

definition wmake_arrays :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> wone_buffer \<Rightarrow>
    wone_buffer \<Rightarrow> nat list option list \<Rightarrow> (wide_slots \<times> nat list option list,ecost) nrest" where
  "wmake_arrays TY d Ps np ua lefts rights bk = (case lefts of (nl,ls) \<Rightarrow> case rights of (nr,rs) \<Rightarrow> doN {
     (lefts,bk) \<leftarrow> wwide_lists TY Ps np (nl,ls) bk;
     (rights,bk) \<leftarrow> wwide_lists TY Ps np (nr,rs) bk;
     r1 \<leftarrow> wbfilt TY Ps np ua;
     r2 \<leftarrow> wbfilt TY Ps np ua;
     slots \<leftarrow> wpack TY d nl nr r1 r2 lefts rights;
     RETURN (slots,bk) })"

sepref_register "wmake_arrays TYPE('l::len2)"

sepref_def wmake_arrays_impl is "uncurry6 (PR_CONST (wmake_arrays TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wone_buffer_assn TYPE('l))\<^sup>d *\<^sub>a (wone_buffer_assn TYPE('l))\<^sup>d
    *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wide_slots_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wmake_arrays_def by sepref_solver


context nested_word_ram
begin

abbreviation "wide_list_limit X n \<equiv> 118 * G.vol X + 22*n + 30"

lemma list_allowance:
  fixes mid :: bool
  assumes X: "X \<subseteq> V" and hist: "stored_history X cs ts U"
    and len: "np \<le> G.vol X" and space: "length ts \<le> n"
  defines "ls \<equiv> directed_cuts mid True ts" and "rs \<equiv> directed_cuts mid False ts"
  shows "cut_allowance np ls + (cut_allowance np rs + (np+2+(np+2+(4*(length ls + length rs)+14+0))))
      \<le> wide_list_limit X n"
proof -
  have rate: "2*a+18*i+10*p+6+(2*b'+18*j+10*p+6+(p+2+(p+2+(4*(i+j)+14+0)))) \<le>
     118*M+22*n+30" if "a+b' \<le> 48*M" "i+j = k0" "p \<le> M" "k0 \<le> n"
    for a b' i j p M k0 :: nat using that by presburger
  show ?thesis unfolding ls_def rs_def
    by (rule rate[OF directed_entries[OF hist X] cut_split_length len space])
qed

lemma directed_good:
  assumes hist: "stored_history X cs ts U"
  shows "\<forall>z\<in>set (directed_cuts mid sd ts). rgood X z"
  using history_good[where mid=mid, OF hist] by auto

theorem make_arrays_bound:
  assumes X: "X \<subseteq> V" and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and hist: "stored_history X cs ts U" and space: "length ts \<le> n"
    and mask: "wide_mask U ua" and init: "emptied N bk"
    and fit: "6*n+5 < max_snat LENGTH('l::len2)" "2*G.vol X+1 < max_snat LENGTH('l)"
  shows "wmake_arrays TYPE('l) d Ps (length Ps) ua (cut_buffer n (map (peel_of mid) (cuts_in True ts)))
     (cut_buffer n (map (peel_of mid) (cuts_in False ts))) (map Some bk) \<le>
    SPECT (emb (\<lambda>r. r = (packed_batch mid ts U,map Some bk)) (lift_acost (wide_list_limit X n *m Kshape0)))"
proof -
  have np: "length Ps \<le> G.vol X" by (rule target_capacity(2)[OF _ ps(2) X]) (use ps(1) in \<open>simp add: strict_sorted_iff\<close>)
  have len: "length Ps < max_snat LENGTH('l)" "length Ps + length Ps + 1 < max_snat LENGTH('l)"
    using fit(2) np by arith+
  have sub: "set Ps \<subseteq> {..<N}" using X region ps(2) by auto
  have v: "\<forall>u\<in>set Ps. u < length ua" using sub mask unfolding wide_mask_def by auto
  have eq: "sorted_list_of_set U = filter ((!) ua) Ps"
    by (subst sorted_filter_set[OF ps(1)]) (use ps(2) history_size(2)[OF hist] v mask in \<open>auto simp: wide_mask_def intro!: filter_cong\<close>)
  note filter = wbfilt_spec[OF refl len(1) v len(2) Kshape0_parts(15,2,8), folded eq]
  have cap: "length (map (peel_of mid) (cuts_in sd ts)) \<le> n" for sd unfolding length_map by (rule order_trans[OF length_filter_le space])
  have small: "6*length (map (peel_of mid) (cuts_in sd ts))+5 < max_snat LENGTH('l)" for sd using cap[of sd] fit(1) by arith
  note left = wwide_lists_bound[OF ps(1) sub init cap[of True] directed_good[where mid=mid, OF hist, folded ps(2)]
      small len(2)]
  note right = wwide_lists_bound[OF ps(1) sub init cap[of False] directed_good[where mid=mid, OF hist, folded ps(2)]
      small len(2)]
  have f: "3*(length (directed_cuts mid True ts) + length (directed_cuts mid False ts))+3 < max_snat LENGTH('l)"
    unfolding cut_split_length using space fit(1) by arith
  note pack = wpack_bound[OF f, where R=U and d=d, unfolded length_map]
  show ?thesis unfolding wmake_arrays_def prod.case
    apply (rule spec_moreK[OF _ list_allowance[where mid=mid, OF X hist np space]])
    apply (rule spec_bindK[OF left], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF right], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF filter], hypsubst)+
    apply (simp only: length_map)
    apply (rule spec_bindK[OF pack])
    by (rule spec_retK) simp
qed

lemmas wmake_arrays_llvm =
  llvm_costed_refinement[OF wmake_arrays_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] make_arrays_bound]

end

end
