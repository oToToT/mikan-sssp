section \<open>Padded copies of the compact rows\<close>
theory Pad_Rows_W
  imports "Mikan_Level_Table.Level_Table_W"
begin
hide_const (open) Correctness.cost

definition padded_row :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> assn) \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a
  \<Rightarrow> ('a list,ecost) nrest" where
  "padded_row TY A initial xs n s pad = nmap TY A initial s (\<lambda>i. doN {
      old \<leftarrow> SPECc2 ''icmp_slt'' (<) i n;
      MIf old (mop_array_nth xs i) (RETURN pad) })"

definition wpad_nat where
  "wpad_nat TY xs n s pad = padded_row TY (snat_assn' TY) 0 xs n s pad"
definition wpad_cost where
  "wpad_cost TY xs n s = padded_row TY (sint_assn' TY) 0 xs n s 0"

definition wtwo_more :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wtwo_more TY xs n s a b = doN {
     ys \<leftarrow> wpad_nat TY xs n s b;
     mop_array_upd ys n a }"

sepref_register "wpad_nat TYPE('l::len2)" "wpad_cost TYPE('l::len2)" "wtwo_more TYPE('l::len2)"

sepref_def wpad_nat_impl is "uncurry3 (PR_CONST (wpad_nat TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wpad_nat_def padded_row_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)") by sepref_solver

sepref_def wpad_cost_impl is "uncurry2 (PR_CONST (wpad_cost TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wpad_cost_def padded_row_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)") by sepref_solver

sepref_def wtwo_more_impl is "uncurry4 (PR_CONST (wtwo_more TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wtwo_more_def by sepref_solver

definition Kpad :: "(char list,nat) acost" where
  "Kpad = (3 *m Kveb + mop_array_upd_cost + for_it_cost) + Kflat_copy"
lemma pad_parts: "3 *m Kveb + mop_array_upd_cost + for_it_cost \<le> Kpad" "Kflat_copy \<le> Kpad"
    "mop_array_upd_cost \<le> Kpad"
  unfolding Kpad_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kpad: "wfR2 Kpad"
  by (simp add: Kpad_def wfR2_Kflat_copy for_it_cost_def wfR2_costmult[OF wfR2_Kveb])

abbreviation "pad_cost x t \<equiv> SPECT (emb (\<lambda>r. r=x) (lift_acost (t *m Kpad)))"

lemma pad_bound:
  fixes xs :: "'a::mag list"
  assumes n: "length xs=n" "n+h=s" "s < max_snat LENGTH('l::len2)"
  shows "padded_row TYPE('l) A initial xs n s pad \<le> pad_cost (xs @ replicate h pad) (2*s+1)"
proof -
  let ?ys = "xs @ replicate h pad"
  have l: "s=length ?ys" using n by simp
  have run: "simr (=) Kpad (tmap 1 id ?ys) (padded_row TYPE('l) A initial xs n s pad)"
  proof (unfold padded_row_def, rule tmap_sim[OF l n(3), where B="3 *m Kveb"])
    fix i assume i: "i < s"
    show "doN { old \<leftarrow> SPECc2 ''icmp_slt'' (<) i n;
       MIf old (mop_array_nth xs i) (RETURN pad) } \<le> vcost (id (?ys!i)) 3"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF va_lt], hypsubst)
       apply (rule vif[where n=1])
        apply (rule spec_postK[OF vnth], simp add: n(1), simp add: nth_append n(1))
       apply (rule spec_retK, use n i in \<open>simp add: nth_append\<close>)
      by simp
  next
    show "wfR2 (3 *m Kveb)" by (rule wfR2_costmult[OF wfR2_Kveb])
    show "3 *m Kveb + mop_array_upd_cost + for_it_cost \<le> 1 *m Kpad" by (simp only: costmult_one pad_parts)
    show "cost'_narray_new s + for_exit_cost \<le> (s+1) *m Kpad"
      by (rule acost_le_trans_nat[OF Kflat_copy_alloc costmult_mono_right[OF pad_parts(2)]])
  qed
  show ?thesis using run unfolding simr_def tmap_eq tick_simps by (simp add: l mult_2 add_ac)
qed

lemma pad_nat_bound:
  assumes "length xs=n" "n+h=s" "s < max_snat LENGTH('l::len2)"
  shows "wpad_nat TYPE('l) xs n s pad \<le> pad_cost (xs @ replicate h pad) (2*s+1)"
  unfolding wpad_nat_def by (rule pad_bound[OF assms])

lemma pad_cost_bound:
  assumes "length xs=n" "n+1=s" "s < max_snat LENGTH('l::len2)"
  shows "wpad_cost TYPE('l) xs n s \<le> pad_cost (xs @ [0]) (2*s+1)"
  unfolding wpad_cost_def using pad_bound[OF assms, where initial=0 and pad=0 and A="sint_assn' TYPE('l)"]
    by simp

lemma two_more_bound:
  assumes n: "length xs=n" "n+2=s" "s < max_snat LENGTH('l::len2)"
  shows "wtwo_more TYPE('l) xs n s a b \<le> pad_cost (xs @ [a,b]) (2*s+1+1)"
proof -
  have i: "n<length (xs @ replicate 2 b)" using n by simp
  note store = spec_oneK[OF array_upd_spec[OF i] pad_parts(3)]
  show ?thesis unfolding wtwo_more_def
    apply (rule spec_bindK[OF pad_nat_bound[OF n]], hypsubst)
    apply (rule spec_postK[OF store], hypsubst)
    by (simp add: list_update_append n(1) numeral_2_eq_2)
qed

lemma pad_copy_nat:
  assumes "length xs=n" "n < max_snat LENGTH('l::len2)"
  shows "wclone_nat TYPE('l) xs n \<le> pad_cost xs (2*n+1)"
  using spec_weaken[OF clone_nat_bound[OF assms(2)[unfolded assms(1)[symmetric]]]
                    costmult_mono_right[OF pad_parts(2)]] unfolding assms(1) .

lemma pad_copy_int:
  assumes "length xs=n" "n < max_snat LENGTH('l::len2)"
  shows "wmcopy_labels TYPE('l) xs n \<le> pad_cost xs (2*n+1)"
proof -
  note run = spec_weaken[OF wmcopy_labels_simr[OF assms(1)[symmetric] assms(2)
       Kflat_copy_loop Kflat_copy_alloc, unfolded simr_def tmap_eq tick_simps]
       costmult_mono_right[OF pad_parts(2)]]
  show ?thesis using run by (simp add: mult_2 assms(1))
qed

end
