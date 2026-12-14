section \<open>Intersecting a second layer while preserving source indices\<close>
theory Clip_Layer_W
  imports Base_W
begin

text \<open>The layer above a merge defines its active domain. The same
  mask filters every row of the next layer. A row with no remaining
  vertices still retains its original source index.\<close>

definition wfilter_slot :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wbout_table
    \<Rightarrow> (wbout_table \<times> nat,ecost) nrest" where
  "wfilter_slot TY mb i os = doN {
    ((tag,n,vs),os) \<leftarrow> mop_oarray_extract os i;
    (k,ys) \<leftarrow> wtgi_filter TY vs mb n;
    mop_free vs;
    os \<leftarrow> mop_oarray_upd os i (tag,k,ys); RETURN (os,tag) }"

definition wfilter_tagged where
  "wfilter_tagged TY mb i os = doN { (xs,_) \<leftarrow> wfilter_slot TY mb i os; RETURN xs }"

definition wfilter_layer :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wbout_table
    \<Rightarrow> (wbout_table,ecost) nrest" where
  "wfilter_layer TY mb k os = wfor TY 0 k (wfilter_tagged TY mb) os"

sepref_register "wfilter_slot TYPE('l::len2)" "wfilter_tagged TYPE('l::len2)" "wfilter_layer TYPE('l::len2)"

sepref_def wfilter_slot_impl is "uncurry2 (PR_CONST (wfilter_slot TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wbout_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbout_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wfilter_slot_def
  by sepref

sepref_def wfilter_tagged_impl is "uncurry2 (PR_CONST (wfilter_tagged TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wbout_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbout_assn TYPE('l)"
  unfolding PR_CONST_def wfilter_tagged_def
  by sepref

sepref_def wfilter_layer_impl is "uncurry2 (PR_CONST (wfilter_layer TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wbout_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbout_assn TYPE('l)"
  unfolding PR_CONST_def wfilter_layer_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

abbreviation "reduced_row mb z \<equiv> (fst z,filter ((!) mb) (snd z))"
abbreviation "reduced_prefix mb i os \<equiv> wbout_rows (map (reduced_row mb) (take i os) @ drop i os)"

lemma filter_tagged_bound:
  assumes i: "i < length os"
    and fit: "length (snd (os!i)) < max_snat LENGTH('l::len2)"
    and v: "\<forall>v\<in>set (snd (os!i)). v < length mb"
  shows "wfilter_tagged TYPE('l) mb i (reduced_prefix mb i os) \<le> SPECT
    (emb (\<lambda>r. r = reduced_prefix mb (Suc i) os) (lift_acost ((12*length (snd (os!i))+5) *m Ktgi0)))"
proof -
  let ?a = "reduced_prefix mb i os"
  let ?pre = "wbout_rows (map (reduced_row mb) (take i os))"
  have d: "drop i os = os!i # drop (Suc i) os" by (rule Cons_nth_drop_Suc[OF i, symmetric])
  have pre: "length ?pre = i" using i by simp
  have eq: "?a = ?pre @ Some (wbout_of (os!i)) # wbout_rows (drop (Suc i) os)" unfolding d by simp
  have ix: "i < length ?a" "?a ! i = Some (wbout_of (os!i))"
    unfolding eq by (simp_all only: length_append pre length_Cons nth_append, simp_all)
  have update: "?a[i := Some (wbout_of (reduced_row mb (os!i)))] = reduced_prefix mb (Suc i) os"
    apply (subst eq)
    unfolding take_Suc_conv_app_nth[OF i]
    by (simp only: list_update_append pre, simp)
  have vacant: "i < length (?a[i := None])" "?a[i := None] ! i = None" using ix by simp_all
  have entry: "wbout_of z = (wbout_tag (fst z), length (snd z), snd z)" for z by (rule wbout_of_def)
  note get = spec_oneK[OF cp_extract_spec[OF ix] Ktgi0_parts(1)]
  note scan = wtgi_filter_spec[OF refl fit v]
  show ?thesis unfolding wfilter_tagged_def wfilter_slot_def
    apply (simp only: nres_acost_bind_assoc nres_bind_left_identity prod.case f_nres_bind_right_identity nres_bind_right_identity)
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF get], hypsubst, simp only: entry prod.case nres_acost_bind_assoc)
     apply (rule spec_bindK[OF scan], hypsubst)
     apply (simp only: prod.case nres_acost_bind_assoc mop_free_def nres_bind_left_identity f_nres_bind_right_identity nres_bind_right_identity)
     apply (rule spec_postK[OF upd_K[OF vacant Ktgi0_parts(2)]])
     apply (simp only: list_update_overwrite)
     apply (rule update[unfolded entry[of "reduced_row mb (os!i)"] fst_conv snd_conv])
    by simp
qed

abbreviation "layer_clip_charge os \<equiv> 12*target_items os + 6*length os + 1"

lemma filter_layer_bound:
  assumes n: "length os < max_snat LENGTH('l::len2)"
    and fit: "\<And>z. z \<in> set os \<Longrightarrow> length (snd z) < max_snat LENGTH('l)"
    and bound: "\<And>z. z \<in> set os \<Longrightarrow> \<forall>v\<in>set (snd z). v < length mb"
  shows "wfilter_layer TYPE('l) mb (length os) (wbout_rows os) \<le>
    SPECT (emb (\<lambda>r. r = wbout_rows (map (reduced_row mb) os)) (lift_acost (layer_clip_charge os *m Ktgi0)))"
proof -
  let ?n = "length os"
  let ?I = "\<lambda>i r. r = reduced_prefix mb i os"
  let ?rate = "\<lambda>i. 12*length (snd (os!i)) + 5"
  have loop: "wfor TYPE('l) 0 ?n (wfilter_tagged TYPE('l) mb) (wbout_rows os) \<le>
    SPECT (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>i. ?rate i+1) [0..<?n]) + 1) *m Ktgi0)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. ?rate i *m Ktgi0"])
    show "?I 0 (wbout_rows os)" by simp
    show "wfR2 (?rate i *m Ktgi0)" for i by (rule wfR2_costmult[OF wfR2_Ktgi0])
    show "?rate i *m Ktgi0 + for_it_cost \<le> (?rate i+1) *m Ktgi0" for i by (rule wtgi_loop_cost)
    show "for_exit_cost \<le> Ktgi0" by (rule Ktgi0_parts(6))
  next
    fix i a assume "0 \<le> i" and i: "i < ?n" and a: "?I i a"
    note mem = nth_mem[OF i]
    show "wfilter_tagged TYPE('l) mb i a \<le> SPECT (emb (?I (Suc i)) (lift_acost (?rate i *m Ktgi0)))"
      unfolding a by (rule filter_tagged_bound[OF i fit[OF mem] bound[OF mem]])
  qed
  have eq: "map (\<lambda>i. ?rate i+1) [0..<?n] = map (\<lambda>z. 12*length (snd z)+5+1) os"
    by (subst map_map[symmetric, where g="(!) os" and f="\<lambda>z. 12*length (snd z)+5+1", unfolded comp_def]) (simp only: map_nth)
  have sum: "sum_list (map (\<lambda>z. 12*length (snd z)+5+1) os) = 12*target_items os+6*length os"
    by (induction os) (simp_all add: add_ac distrib_left)
  show ?thesis using loop unfolding wfilter_layer_def eq sum by simp
qed

end
