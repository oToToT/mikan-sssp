section \<open>Building forward and reverse rows and permuting the arc costs\<close>
theory Front_Rows_W
  imports "Mikan_Front_Restore.Front_Restore_W"
begin
hide_const (open) Correctness.cost

section \<open>Stable CSR construction for the public core\<close>

type_synonym wcr_out = "nat list \<times> nat list \<times> nat list"
type_synonym wcr_flat = "nat \<times> wcr_out"
type_synonym wcr_fill_state = "nat list option list \<times> wcr_flat"

abbreviation "wcr_out_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpnat_assn TY"
abbreviation "wcr_flat_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wcr_out_assn TY"
abbreviation "wcr_fill_assn TY \<equiv> bk_assn TY \<times>\<^sub>a wcr_flat_assn TY"

definition wcr_group_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list option list \<times> nat
    \<Rightarrow> (nat list option list \<times> nat,ecost) nrest" where
  "wcr_group_at TY keys i state = (case state of (bk,_) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth keys i;
     wpub_append TY v i bk })"

definition wcr_group :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list
    \<Rightarrow> (nat list option list,ecost) nrest" where
  "wcr_group TY n m keys = doN {
     bk \<leftarrow> wonew TY n;
     (bk,_) \<leftarrow> wfor TY 0 m (wcr_group_at TY keys) (bk,0);
     RETURN bk }"

definition wcr_write_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcr_flat
    \<Rightarrow> (wcr_flat,ecost) nrest" where
  "wcr_write_at TY other row j state = (case state of (p,st,dest,ids) \<Rightarrow> doN {
     eid \<leftarrow> mop_dnth row j;
     v \<leftarrow> mop_array_nth other eid;
     dest \<leftarrow> mop_array_upd dest p v;
     ids \<leftarrow> mop_array_upd ids p eid;
     ASSERT (p+1 < max_snat LENGTH('l));
     p \<leftarrow> SPECc2 ''add'' (+) p 1;
     RETURN (p,st,dest,ids) })"

definition wcr_fill_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcr_fill_state
    \<Rightarrow> (wcr_fill_state,ecost) nrest" where
  "wcr_fill_at TY other i state = (case state of (bk,p,st,dest,ids) \<Rightarrow> doN {
     (row,bk) \<leftarrow> mop_oarray_extract bk i;
     st \<leftarrow> mop_array_upd st i p;
     sz \<leftarrow> mop_dlen row;
     out \<leftarrow> wfor TY 0 sz (wcr_write_at TY other row) (p,st,dest,ids);
     vforget row;
     RETURN (bk,out) })"

definition wpub_rows :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> (wcr_out,ecost) nrest" where
  "wpub_rows TY n m keys other = doN {
     bk \<leftarrow> wcr_group TY n m keys;
     ASSERT (n+1 < max_snat LENGTH('l));
     nn \<leftarrow> SPECc2 ''add'' (+) n 1;
     st \<leftarrow> mop_array_new (snat_assn' TY) 0 nn;
     dest \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     ids \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     (bk,p,st,dest,ids) \<leftarrow> wfor TY 0 n (wcr_fill_at TY other) (bk,0,st,dest,ids);
     mop_oarray_free bk;
     st \<leftarrow> mop_array_upd st n p;
     RETURN (st,dest,ids) }"

sepref_register "wcr_group_at TYPE('l::len2)" "wcr_group TYPE('l::len2)" "wcr_write_at TYPE('l::len2)"
  "wcr_fill_at TYPE('l::len2)" "wpub_rows TYPE('l::len2)"

sepref_def wcr_group_impl is "uncurry2 (PR_CONST (wcr_group TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wcr_group_def wcr_group_at_def wpub_append_def wonew_def wonb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcr_write_at_impl is "uncurry3 (PR_CONST (wcr_write_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wcr_flat_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wcr_flat_assn TYPE('l)"
  unfolding PR_CONST_def wcr_write_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcr_fill_at_impl is "uncurry2 (PR_CONST (wcr_fill_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wcr_fill_assn TYPE('l))\<^sup>d
        \<rightarrow>\<^sub>a wcr_fill_assn TYPE('l)"
  unfolding PR_CONST_def wcr_fill_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_rows_impl is "uncurry3 (PR_CONST (wpub_rows TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a wcr_out_assn TYPE('l)"
  unfolding PR_CONST_def wpub_rows_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

abbreviation "wcr_buckets n keys i \<equiv> bucket ((!) keys) id n [0..<i]"

lemma wcr_group_step:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
    and i: "i < length keys"
  shows "wcr_buckets n keys (Suc i) =
    (wcr_buckets n keys i)[keys ! i := wcr_buckets n keys i ! (keys ! i) @ [i]]"
proof (rule nth_equalityI)
  show "length (wcr_buckets n keys (Suc i)) =
    length ((wcr_buckets n keys i)[keys ! i := wcr_buckets n keys i ! (keys ! i) @ [i]])"
    by (simp add: bucket_length)
next
  fix u assume u: "u < length (wcr_buckets n keys (Suc i))"
  have u': "u<n" using u by (simp add: bucket_length)
  have kn: "keys ! i < n" by (rule K[OF i])
  have a: "keys ! j < n" if "j \<in> set [0..<Suc i]" for j using that i by (intro K) (auto intro: less_trans)
  have b: "keys ! j < n" if "j \<in> set [0..<i]" for j using that i by (intro K) (auto intro: less_trans)
  have x: "wcr_buckets n keys (Suc i) ! u = filter (\<lambda>j. keys ! j = u) [0..<Suc i]"
    using bucket_nth[where xs="[0..<Suc i]" and kf="(!) keys" and f=id, OF _ u'] a by simp
  have y: "wcr_buckets n keys i ! u = filter (\<lambda>j. keys ! j = u) [0..<i]"
    using bucket_nth[where xs="[0..<i]" and kf="(!) keys" and f=id, OF _ u'] b by simp
  have z: "wcr_buckets n keys i ! (keys ! i) = filter (\<lambda>j. keys ! j = keys ! i) [0..<i]"
    using bucket_nth[where xs="[0..<i]" and kf="(!) keys" and f=id, OF _ kn] b by simp
  show "wcr_buckets n keys (Suc i) ! u =
    (wcr_buckets n keys i)[keys ! i := wcr_buckets n keys i ! (keys ! i) @ [i]] ! u"
    unfolding x by (cases "keys ! i = u") (simp_all add: y z bucket_length nth_list_update kn u')
qed

lemma wcr_group_row_le:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n" and i: "i \<le> length keys" and u: "u<n"
  shows "length (wcr_buckets n keys i ! u) \<le> i"
proof -
  have b: "keys ! j < n" if "j \<in> set [0..<i]" for j using that i by (intro K) (auto intro: less_le_trans)
  have y: "wcr_buckets n keys i ! u = filter (\<lambda>j. keys ! j = u) [0..<i]"
    using bucket_nth[where xs="[0..<i]" and kf="(!) keys" and f=id, OF _ u] b by simp
  show ?thesis unfolding y using length_filter_le[of "\<lambda>j. keys ! j = u" "[0..<i]"] by simp
qed

lemma wcr_group_at_spec:
  assumes i: "i < length keys" and k: "keys ! i < length bk"
    and fit: "length (bk ! (keys ! i)) + length (bk ! (keys ! i)) + 1 < max_snat LENGTH('l::len2)"
  shows "wcr_group_at TYPE('l) keys i (map Some bk,dummy) \<le> SPECT
    (emb (\<lambda>x. x = (map Some (bk[keys ! i := bk ! (keys ! i) @ [i]]),keys ! i))
      (lift_acost (mop_array_nth_cost + blk_bp)))"
  unfolding wcr_group_at_def prod.case
  by (rule spec_bind[OF wix_array_nth_spec[OF i]], hypsubst, rule wpub_append_spec[OF k fit])

lemma wcr_group_loop:
  assumes m: "m = length keys" "m < max_snat LENGTH('l::len2)" "2 * m + 1 < max_snat LENGTH('l)"
    and K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "wfor TYPE('l) 0 m (wcr_group_at TYPE('l) keys) (map Some (replicate n []),0) \<le> SPECT
    (emb (\<lambda>r. fst r = map Some (edge_rows n keys)) (lift_acost ((m+1) *m Kpub_bucket)))"
proof -
  let ?B = "\<lambda>i. wcr_buckets n keys i"
  let ?I = "\<lambda>i b. fst (b :: _ \<times> nat) = map Some (?B i)"
  let ?c = "mop_array_nth_cost + blk_bp"
  have L: "wfor TYPE('l) 0 m (wcr_group_at TYPE('l) keys) (map Some (replicate n []),0) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<m]) + 1) *m Kpub_bucket)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. ?c"])
    show "?I 0 (map Some (replicate n []),0)" by (simp add: bucket_def)
    show "wfR2 ?c" using wfR2_blk_bp_pub by simp
    show "?c + for_it_cost \<le> 1 *m Kpub_bucket" using Kpub_bucket_parts(4) by (simp only: costmult_one)
    show "for_exit_cost \<le> Kpub_bucket" by (rule Kpub_bucket_parts(3))
  next
    fix i bs assume i: "0 \<le> i" "i < m" and I: "?I i bs"
    obtain bk d where R: "bs = (map Some (?B i),d)" using I by (cases bs) auto
    have j: "i < length keys" using i m(1) by simp
    have u: "keys ! i < n" by (rule K[OF j])
    have xl: "keys ! i < length (?B i)" using u by (simp add: bucket_length)
    have l: "length (?B i ! (keys ! i)) \<le> i" by (rule wcr_group_row_le[OF K less_imp_le[OF j] u])
    have b: "length (?B i ! (keys ! i)) \<le> m" using l i by simp
    have fit: "length (?B i ! (keys ! i)) + length (?B i ! (keys ! i)) + 1 < max_snat LENGTH('l)"
      by (rule le_less_trans[OF _ m(3)]) (use add_le_mono[OF b b] in \<open>simp add: mult_2\<close>)
    have E: "?B (Suc i) = (?B i)[keys ! i := ?B i ! (keys ! i) @ [i]]"
      by (rule wcr_group_step[OF K j])
    show "wcr_group_at TYPE('l) keys i bs \<le> SPECT (emb (?I (Suc i)) (lift_acost ?c))"
      unfolding R by (rule spec_postK[OF wcr_group_at_spec[OF j xl fit]]) (simp only: fst_conv E)
  qed
  show ?thesis using L by (simp add: sum_list_triv m(1) bucket_rows[OF K])
qed

lemma wcr_group_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length keys" "m < max_snat LENGTH('l)" "2 * m + 1 < max_snat LENGTH('l)"
    and K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "wcr_group TYPE('l) n m keys \<le> SPECT (emb (\<lambda>r. r = map Some (edge_rows n keys))
     (lift_acost (((2*n+2)+(m+1)) *m Kpub_bucket)))"
proof -
  have G: "wfor TYPE('l) 0 m (wcr_group_at TYPE('l) keys) (map Some (replicate n []),0) \<le> SPECT
    (emb (\<lambda>r. fst r = map Some (edge_rows n keys)) (lift_acost ((m+1) *m Kpub_bucket)))"
    by (rule wcr_group_loop[OF m]) (erule K)
  show ?thesis unfolding wcr_group_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wonew_spec[OF n Kpub_bucket_parts(1,3,2)]], hypsubst)
     apply (rule spec_bindK[OF G])
     apply (simp only: split_beta)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

definition Kcr :: "(char list,nat) acost" where
  "Kcr = Kpub_bucket + (mop_array_nth_cost + (mop_array_upd_cost +
    (cost ''add'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))))"

lemma Kcr_parts:
  "Kpub_bucket \<le> Kcr" "mop_array_nth_cost \<le> Kcr" "mop_array_upd_cost \<le> Kcr" "cost ''add'' 1 \<le> Kcr"
  "cost'_narray_new 1 \<le> Kcr" "for_it_cost \<le> Kcr" "for_exit_cost \<le> Kcr"
  unfolding Kcr_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kcr:
  "wfR2 Kcr" unfolding Kcr_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Kpub_bucket)

lemma wcr_iter_K: "a *m Kcr + for_it_cost \<le> (a+1) *m Kcr"
  unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kcr_parts(6)])

lemma wcr_dnth_K:
  "j < length A \<Longrightarrow> mop_dnth A j \<le> SPECT (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kcr)))"
  by (rule spec_oneK[OF stack_nth_spec Kcr_parts(2)])

lemma wcr_nth_K:
  "j < length A \<Longrightarrow> mop_array_nth A j \<le> SPECT (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kcr)))"
  by (rule spec_oneK[OF wix_array_nth_spec Kcr_parts(2)])

lemma wcr_set_K:
  "j < length A \<Longrightarrow> mop_array_upd A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kcr)))"
  by (rule spec_oneK[OF array_upd_spec Kcr_parts(3)])

lemma wcr_write_spec:
  assumes j: "j < length row" "row ! j < length other"
    and p: "p < length dest" "p < length ids" "p+1 < max_snat LENGTH('l::len2)"
  shows "wcr_write_at TYPE('l) other row j (p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+1,st,dest[p := other ! (row ! j)],ids[p := row ! j])) (lift_acost (5 *m Kcr)))"
proof -
  have X: "wcr_write_at TYPE('l) other row j (p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+1,st,dest[p := other ! (row ! j)],ids[p := row ! j])) (lift_acost ((1+(1+(1+(1+(1+0))))) *m Kcr)))"
    unfolding wcr_write_at_def prod.case
    apply (rule spec_bindK[OF wcr_dnth_K[OF j(1)]], hypsubst)
    apply (rule spec_bindK[OF wcr_nth_K[OF j(2)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF p(1)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF p(2)]], hypsubst)
    apply (rule spec_assertK[OF p(3)])
    apply (rule spec_bindK[OF specc2_K[OF Kcr_parts(4)]], hypsubst)
    by (rule spec_retK[where n=0], rule refl)
  have E: "1+(1+(1+(1+(1+0)))) = (5::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wcr_write_row:
  assumes H: "\<And>v. v \<in> set row \<Longrightarrow> v < length other"
    and p: "p+length row \<le> length dest" "p+length row \<le> length ids" "p+length row < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 (length row) (wcr_write_at TYPE('l) other row) (p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+length row,st,cp_segment p (map ((!) other) row) dest,cp_segment p row ids))
      (lift_acost ((6 * length row + 1) *m Kcr)))"
proof -
  let ?k = "length row"
  let ?D = "\<lambda>i. cp_segment p (map ((!) other) (take i row)) dest"
  let ?E = "\<lambda>i. cp_segment p (take i row) ids"
  let ?I = "\<lambda>i x. x = (p+i,st,?D i,?E i)"
  have n: "?k < max_snat LENGTH('l)" using p(3) by linarith
  have S: "wfor TYPE('l) 0 ?k (wcr_write_at TYPE('l) other row) (p,st,dest,ids) \<le> SPECT
       (emb (?I ?k) (lift_acost ((sum_list (map (\<lambda>_. 6::nat) [0..<?k]) + 1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. 5 *m Kcr"])
    show "?I 0 (p,st,dest,ids)" by simp
    show "wfR2 (5 *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "5 *m Kcr + for_it_cost \<le> 6 *m Kcr" using wcr_iter_K[of "5::nat"] by simp
  next
    fix j x assume j: "0 \<le> j" "j < ?k" and x: "?I j x"
    have t: "length (take j row) = j" using j by simp
    have D: "p+j < length dest" "p+j < length ids" "(p+j)+1 < max_snat LENGTH('l)"
      using j(2) p by linarith+
    have O: "p+j < length (?D j)" "p+j < length (?E j)"
      using D(1,2) by (simp_all add: cp_segment_length t)
    have E: "?D (Suc j) = (?D j)[p+j := other ! (row ! j)]"
      unfolding take_Suc_conv_app_nth[OF j(2)] map_append list.map
      using cp_segment_snoc[of p "map ((!) other) (take j row)" dest "other ! (row ! j)"] D(1) t by simp
    have F: "?E (Suc j) = (?E j)[p+j := row ! j]"
      unfolding take_Suc_conv_app_nth[OF j(2)]
      using cp_segment_snoc[of p "take j row" ids "row ! j"] D(2) t by simp
    show "wcr_write_at TYPE('l) other row j x \<le> SPECT (emb (?I (Suc j)) (lift_acost (5 *m Kcr)))"
      using wcr_write_spec[OF j(2) H[OF nth_mem[OF j(2)]] O D(3), of st]
      unfolding x E F by simp
  qed
  show ?thesis using S by (simp add: sum_list_triv mult.commute)
qed

lemma wcr_fill_at_spec:
  assumes i: "i < length bk" "bk ! i \<noteq> None" "i < length st"
    and row: "row = the (bk ! i)" and H: "\<And>v. v \<in> set row \<Longrightarrow> v < length other"
    and p: "p+length row \<le> length dest" "p+length row \<le> length ids" "p+length row < max_snat LENGTH('l::len2)"
  shows "wcr_fill_at TYPE('l) other i (bk,p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (bk[i := None],p+length row,st[i := p],cp_segment p (map ((!) other) row) dest,cp_segment p row ids))
      (lift_acost ((6 * length row + 3) *m Kcr)))"
proof -
  let ?k = "length row"
  let ?P = "\<lambda>x. x = (bk[i:=None],p+?k,st[i:=p],cp_segment p (map ((!) other) row) dest,cp_segment p row ids)"
  have W: "wfor TYPE('l) 0 ?k (wcr_write_at TYPE('l) other row) (p,st[i:=p],dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+?k,st[i:=p],cp_segment p (map ((!) other) row) dest,cp_segment p row ids))
      (lift_acost ((6 * ?k + 1) *m Kcr)))"
    by (rule wcr_write_row[OF _ p]) (erule H)
  have X: "wcr_fill_at TYPE('l) other i (bk,p,st,dest,ids) \<le> SPECT
      (emb ?P (lift_acost ((1+(1+(0+((6 * ?k + 1)+(0+0))))) *m Kcr)))"
    unfolding wcr_fill_at_def prod.case
    apply (rule spec_bindK[OF extract_K[OF i(1,2) Kcr_parts(2)]], hypsubst)
    apply (simp only: prod.case row[symmetric])
    apply (rule spec_bindK[OF wcr_set_K[OF i(3)]], hypsubst)
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_bindK[OF W], hypsubst)
    apply (rule spec_bindK[OF vforget_K])
    by (rule spec_retK[where n=0], rule refl)
  have z: "1+(1+(0+((6 * ?k + 1)+(0+0)))) = 6 * ?k + 3" by simp
  show ?thesis by (rule X[unfolded z])
qed

type_synonym wproj_out = "nat list \<times> nat list \<times> int list"
abbreviation "wproj_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpint_assn TY"

definition wproj_at :: "arc list \<Rightarrow> nat \<Rightarrow> wproj_out \<Rightarrow> (wproj_out,ecost) nrest" where
  "wproj_at src i st = (case st of (ef,et,wl) \<Rightarrow> doN {
     (u,v,z) \<leftarrow> mop_dnth src i;
     ef \<leftarrow> mop_array_upd ef i u;
     et \<leftarrow> mop_array_upd et i v;
     wl \<leftarrow> mop_array_upd wl i z;
     RETURN (ef,et,wl) })"

definition wpub_proj :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (wproj_out,ecost) nrest" where
  "wpub_proj TY m src = doN {
     ef \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     et \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     wl \<leftarrow> wmsetup_labels TY m;
     wfor TY 0 m (wproj_at src) (ef,et,wl) }"

definition wpub_raw_at :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wpub_raw_at wl eid i raw = doN {
     j \<leftarrow> mop_array_nth eid i;
     z \<leftarrow> mop_array_nth wl j;
     mop_array_upd raw i z }"

definition wpub_raw :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> (int list,ecost) nrest" where
  "wpub_raw TY m wl eid = doN {
     raw \<leftarrow> wmsetup_labels TY m;
     wfor TY 0 m (wpub_raw_at wl eid) raw }"

sepref_register "wpub_proj TYPE('l::len2)" "wpub_raw TYPE('l::len2)"

sepref_def wpub_proj_impl is "uncurry (PR_CONST (wpub_proj TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wproj_assn TYPE('l)"
  unfolding PR_CONST_def wpub_proj_def wproj_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_raw_impl is "uncurry2 (PR_CONST (wpub_raw TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a cpint_assn TYPE('l)"
  unfolding PR_CONST_def wpub_raw_def wpub_raw_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition tpub_proj :: "arc list \<Rightarrow> wproj_out tick" where
  "tpub_proj src = do {
     ef \<leftarrow> tmap 1 fst src;
     et \<leftarrow> tmap 1 (fst \<circ> snd) src;
     wl \<leftarrow> tmap 1 (snd \<circ> snd) src;
     tret (ef,et,wl) }"

lemma wproj_at_spec:
  assumes i: "i < length src" "i < length ef" "i < length et" "i < length wl"
    and arc: "src ! i = (u,v,z)"
  shows "wproj_at src i (ef,et,wl) \<le> SPECT
    (emb (\<lambda>r. r = (ef[i:=u],et[i:=v],wl[i:=z])) (lift_acost (4 *m Kcr)))"
proof -
  have X: "wproj_at src i (ef,et,wl) \<le> SPECT
    (emb (\<lambda>r. r = (ef[i:=u],et[i:=v],wl[i:=z])) (lift_acost ((1+(1+(1+(1+0)))) *m Kcr)))"
    unfolding wproj_at_def prod.case
    apply (rule spec_bindK[OF wcr_dnth_K[OF i(1)]], hypsubst)
    apply (simp only: arc prod.case)
    apply (rule spec_bindK[OF wcr_set_K[OF i(2)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF i(3)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF i(4)]], hypsubst)
    by (rule spec_retK[where n=0], rule refl)
  have E: "1+(1+(1+(1+0))) = (4::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wpub_raw_at_spec:
  assumes i: "i < length eid" "eid ! i < length wl" "i < length raw"
  shows "wpub_raw_at wl eid i raw \<le> SPECT
    (emb (\<lambda>r. r = raw[i:=wl ! (eid ! i)]) (lift_acost (3 *m Kcr)))"
proof -
  have X: "wpub_raw_at wl eid i raw \<le> SPECT
    (emb (\<lambda>r. r = raw[i:=wl ! (eid ! i)]) (lift_acost ((1+(1+1)) *m Kcr)))"
    unfolding wpub_raw_at_def
    apply (rule spec_bindK[OF wcr_nth_K[OF i(1)]], hypsubst)
    apply (rule spec_bindK[OF wcr_nth_K[OF i(2)]], hypsubst)
    by (rule wcr_set_K[OF i(3)])
  have E: "1+(1+1) = (3::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wproj_snoc:
  assumes i: "i < length xs" "i < length a"
  shows "(cp_segment 0 (map f (take i xs)) a)[i := f (xs ! i)] = cp_segment 0 (map f (take (Suc i) xs)) a"
proof -
  have len: "length (map f (take i xs)) = i" using i by simp
  show ?thesis unfolding take_Suc_conv_app_nth[OF i(1)] map_append list.map
    using cp_segment_snoc[where b=0 and xs="map f (take i xs)" and a=a and x="f (xs ! i)"] i(2)
    by (simp only: len add_0)
qed

lemma wproj_loop:
  assumes m: "m = length src" "m < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 m (wproj_at src) (replicate m 0,replicate m 0,replicate m 0) \<le> SPECT
    (emb (\<lambda>r. r = (map fst src,map (fst \<circ> snd) src,map (snd \<circ> snd) src))
      (lift_acost ((5 * m + 1) *m Kcr)))"
proof -
  let ?z = "replicate m (0::nat)"
  let ?zi = "replicate m (0::int)"
  let ?F = "\<lambda>i. cp_segment 0 (map fst (take i src)) ?z"
  let ?T = "\<lambda>i. cp_segment 0 (map (fst \<circ> snd) (take i src)) ?z"
  let ?W = "\<lambda>i. cp_segment 0 (map (snd \<circ> snd) (take i src)) ?zi"
  let ?I = "\<lambda>i r. r = (?F i,?T i,?W i)"
  have L: "wfor TYPE('l) 0 m (wproj_at src) (?z,?z,?zi) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 5::nat) [0..<m])+1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 4 *m Kcr"])
    show "?I 0 (?z,?z,?zi)" by simp
    show "wfR2 (4 *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "4 *m Kcr + for_it_cost \<le> 5 *m Kcr" using wcr_iter_K[of "4::nat"] by simp
  next
    fix i r assume i: "0 \<le> i" "i<m" and r: "?I i r"
    have j: "i < length src" using i m by simp
    have a: "i < length ?z" "i < length ?zi" using i by simp_all
    have b: "i < length (?F i)" "i < length (?T i)" "i < length (?W i)"
      using a j by (simp_all add: cp_segment_length)
    obtain u v z where X: "src ! i = (u,v,z)" by (cases "src ! i" rule: prod_cases3)
    have E: "(?F i)[i:=u] = ?F (Suc i)" "(?T i)[i:=v] = ?T (Suc i)" "(?W i)[i:=z] = ?W (Suc i)"
      using wproj_snoc[OF j a(1), where f=fst] wproj_snoc[OF j a(1), where f="fst \<circ> snd"]
        wproj_snoc[OF j a(2), where f="snd \<circ> snd"] by (simp_all only: X fst_conv snd_conv comp_apply)
    show "wproj_at src i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (4 *m Kcr)))"
      using wproj_at_spec[OF j b X] unfolding r E .
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute m(1) cp_segment_def)
qed

lemma wpub_proj_simr:
  assumes m: "m = length src" "m < max_snat LENGTH('l::len2)"
  shows "simr (=) (2 *m Kcr) (tpub_proj src) (wpub_proj TYPE('l) m src)"
proof -
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 m \<le> SPECT
     (emb (\<lambda>r. r = replicate m 0) (lift_acost ((m+1) *m Kcr)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kcr_parts(5)]])
  have W: "wmsetup_labels TYPE('l) m \<le> SPECT
     (emb (\<lambda>r. r = replicate m 0) (lift_acost ((m+1) *m Kcr)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kcr_parts(5)]])
  have X: "wpub_proj TYPE('l) m src \<le> SPECT
     (emb (\<lambda>r. r = (map fst src,map (fst \<circ> snd) src,map (snd \<circ> snd) src))
       (lift_acost (((m+1)+((m+1)+((m+1)+(5 * m+1)))) *m Kcr)))"
    unfolding wpub_proj_def
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF W], hypsubst)
    by (rule wproj_loop[OF m])
  have T: "ttime (tpub_proj src) = 6 * m + 3"
    by (simp add: tpub_proj_def tmap_eq m(1)[symmetric] algebra_simps)
  have V: "tval (tpub_proj src) = (map fst src,map (fst \<circ> snd) src,map (snd \<circ> snd) src)"
    by (simp add: tpub_proj_def tmap_eq)
  have C: "(m+1)+((m+1)+((m+1)+(5 * m+1))) \<le> (6 * m + 3) * 2" by presburger
  show ?thesis unfolding simr_def T V costmult_assoc by (rule spec_moreK[OF X C])
qed

lemmas wpub_proj_llvm =
  llvm_costed_refinement[OF wpub_proj_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_proj_simr[unfolded simr_def]]

lemma wpub_raw_loop:
  assumes m: "m = length eid" "m < max_snat LENGTH('l::len2)"
    and ids: "\<And>i. i < m \<Longrightarrow> eid ! i < length wl"
  shows "wfor TYPE('l) 0 m (wpub_raw_at wl eid) (replicate m 0) \<le> SPECT
    (emb (\<lambda>r. r = map ((!) wl) eid) (lift_acost ((4 * m + 1) *m Kcr)))"
proof -
  let ?z = "replicate m (0::int)"
  let ?W = "\<lambda>i. cp_segment 0 (map ((!) wl) (take i eid)) ?z"
  let ?I = "\<lambda>i r. r = ?W i"
  have L: "wfor TYPE('l) 0 m (wpub_raw_at wl eid) ?z \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 4::nat) [0..<m])+1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 3 *m Kcr"])
    show "?I 0 ?z" by simp
    show "wfR2 (3 *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "3 *m Kcr + for_it_cost \<le> 4 *m Kcr" using wcr_iter_K[of "3::nat"] by simp
  next
    fix i r assume i: "0 \<le> i" "i<m" and r: "?I i r"
    have j: "i < length eid" using i m by simp
    have a: "i < length ?z" using i by simp
    have b: "i < length (?W i)" using a j by (simp add: cp_segment_length)
    have E: "(?W i)[i:=wl ! (eid ! i)] = ?W (Suc i)"
      by (rule wproj_snoc[OF j a, where f="(!) wl"])
    show "wpub_raw_at wl eid i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (3 *m Kcr)))"
      using wpub_raw_at_spec[OF j ids[OF i(2)] b] unfolding r E .
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute m(1) cp_segment_def)
qed

lemma wpub_raw_simr:
  assumes m: "m = length eid" "m < max_snat LENGTH('l::len2)"
    and ids: "\<And>i. i < m \<Longrightarrow> eid ! i < length wl"
  shows "simr (=) (3 *m Kcr) (tmap 1 ((!) wl) eid) (wpub_raw TYPE('l) m wl eid)"
proof -
  have A: "wmsetup_labels TYPE('l) m \<le> SPECT
     (emb (\<lambda>r. r = replicate m 0) (lift_acost ((m+1) *m Kcr)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kcr_parts(5)]])
  have X: "wpub_raw TYPE('l) m wl eid \<le> SPECT
     (emb (\<lambda>r. r = map ((!) wl) eid) (lift_acost (((m+1)+(4 * m+1)) *m Kcr)))"
    unfolding wpub_raw_def
    apply (rule spec_bindK[OF A], hypsubst)
    by (rule wpub_raw_loop[OF m ids])
  have T: "ttime (tmap 1 ((!) wl) eid) = 2 * m + 1"
    by (simp add: tmap_eq m(1)[symmetric])
  have V: "tval (tmap 1 ((!) wl) eid) = map ((!) wl) eid" by (simp add: tmap_eq)
  have C: "(m+1)+(4 * m+1) \<le> (2 * m + 1) * 3" by presburger
  show ?thesis unfolding simr_def T V costmult_assoc by (rule spec_moreK[OF X C])
qed

lemmas wpub_raw_llvm =
  llvm_costed_refinement[OF wpub_raw_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_raw_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  wpub_proj_simr wpub_proj_llvm wpub_raw_simr wpub_raw_llvm wfR2_Kcr

end
