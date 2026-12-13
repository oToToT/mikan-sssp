section \<open>Intersecting the local rows with an inherited exact set\<close>
theory Clip_W
  imports "Mikan_Batch_Wide.Batch_Dispatch"
begin

text \<open>Both inputs are growable vertex arrays. Their logical lengths
  are available in constant time. Use the same marking and filtering
  loops as for flat arrays and release the old row after copying.\<close>

definition wpaint :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> bool list \<Rightarrow> (bool list,ecost) nrest" where
  "wpaint TY xs flag ua = doN {
     n \<leftarrow> mop_dlen xs;
     wfor TY 0 n (\<lambda>i a. doN { v \<leftarrow> mop_dnth xs i; mop_array_upd a v flag }) ua }"

definition wclip_row :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "wclip_row TY ua xs = doN {
     n \<leftarrow> mop_dlen xs;
     acc \<leftarrow> mop_dempty (snat_assn' TY) TY;
     ys \<leftarrow> wfor TY 0 n (\<lambda>i a. doN {
       v \<leftarrow> mop_dnth xs i;
       t \<leftarrow> mop_array_nth ua v;
       MIf t (doN { ASSERT (length a + length a + 1 < max_snat LENGTH('l)); mop_dpush a v }) (RETURN a) }) acc;
     vforget xs;
     RETURN ys }"

sepref_register "wpaint TYPE('l::len2)" "wclip_row TYPE('l::len2)"

sepref_def wpaint_impl is "uncurry2 (PR_CONST (wpaint TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d
    \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wpaint_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wclip_row_impl is "uncurry (PR_CONST (wclip_row TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wclip_row_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma growable_read:
  "mop_dnth xs i = mop_array_nth xs i"
  unfolding mop_dnth_def mop_array_nth_def by (simp add: consume_RETURNT emb'_def fun_upd_def eq_commute)

lemma wpaint_flat:
  "wpaint TY xs flag ua = wmark TY xs (length xs) flag ua"
  unfolding wpaint_def wmark_def wmkb_def growable_read wm_flat_dlen_bind by (rule refl)

lemma wclip_row_flat:
  "wclip_row TY ua xs = wbfilt TY xs (length xs) ua"
  unfolding wclip_row_def wbfilt_def wbfb_def growable_read wm_flat_dlen_bind
  by (simp only: vforget_ret_flat nres_bind_left_identity f_nres_bind_right_identity)

definition wclip_slot :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wouter_array \<Rightarrow> (nat \<times> wouter_array,ecost) nrest" where
  "wclip_slot TY ua i os = doN {
     ((tag,xs),os) \<leftarrow> mop_oarray_extract os i;
     ys \<leftarrow> wclip_row TY ua xs;
     os' \<leftarrow> mop_oarray_upd os i (0,ys);
     RETURN (tag,os') }"

definition wclip_at where
  "wclip_at TY ua i os = doN { (_,a) \<leftarrow> wclip_slot TY ua i os; RETURN a }"

definition wclip_all :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wouter_array \<Rightarrow> (wouter_array,ecost) nrest" where
  "wclip_all TY ua no os = wfor TY 0 no (wclip_at TY ua) os"

sepref_register "wclip_slot TYPE('l::len2)" "wclip_at TYPE('l::len2)" "wclip_all TYPE('l::len2)"

sepref_def wclip_slot_impl is "uncurry2 (PR_CONST (wclip_slot TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wouter_array_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wouter_array_assn TYPE('l)"
  unfolding PR_CONST_def wclip_slot_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wclip_at_impl is "uncurry2 (PR_CONST (wclip_at TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wouter_array_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wouter_array_assn TYPE('l)"
  unfolding PR_CONST_def wclip_at_def
  by sepref_solver

sepref_def wclip_all_impl is "uncurry2 (PR_CONST (wclip_all TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wouter_array_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wouter_array_assn TYPE('l)"
  unfolding PR_CONST_def wclip_all_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kclip :: "(char list,nat) acost" where
  "Kclip = blk_bf + for_it_cost + for_exit_cost + cost'_narray_new 0 +
    mop_array_nth_cost + mop_array_upd_cost + (blk_mk + for_it_cost)"

lemma wfR2_Kclip: "wfR2 Kclip"
  unfolding Kclip_def for_it_cost_def for_exit_cost_def blk_mk_def by (simp add: wfR2_blk_bf)

lemma Kclip_parts:
  "blk_bf + for_it_cost \<le> Kclip" "for_exit_cost \<le> Kclip" "cost'_narray_new 0 \<le> Kclip"
  "mop_array_nth_cost \<le> Kclip" "mop_array_upd_cost \<le> Kclip" "for_it_cost \<le> Kclip"
  "blk_mk + for_it_cost \<le> Kclip"
  unfolding Kclip_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

abbreviation "clipped ua z \<equiv> (0::nat,filter ((!) ua) (snd z))"

definition clip_prefix where
  "clip_prefix ua i os = map Some (map (clipped ua) (take i os) @ drop i os)"

lemma clip_at_spec:
  assumes i: "i < length os" and xs: "os ! i = (tag,vs)"
    and fit: "length vs + length vs + 1 < max_snat LENGTH('l::len2)"
    and bound: "\<forall>v\<in>set vs. v < length ua"
  shows "wclip_at TYPE('l) ua i (clip_prefix ua i os) \<le>
    SPECT (emb (\<lambda>r. r = clip_prefix ua (Suc i) os) (lift_acost ((length vs+4) *m Kclip)))"
proof -
  let ?a = "clip_prefix ua i os"
  let ?pre = "map Some (map (clipped ua) (take i os))"
  have d: "drop i os = os!i # drop (Suc i) os" by (rule Cons_nth_drop_Suc[OF i, symmetric])
  have pre: "length ?pre = i" using i by simp
  have eq: "?a = ?pre @ Some (tag,vs) # map Some (drop (Suc i) os)"
    unfolding clip_prefix_def d xs by simp
  have ix: "i < length ?a" "?a ! i = Some (tag,vs)" unfolding eq by (simp_all only: length_append pre length_Cons nth_append, simp_all)
  have update: "?a[i := Some (0,filter ((!) ua) vs)] = clip_prefix ua (Suc i) os"
    apply (subst eq)
    unfolding clip_prefix_def take_Suc_conv_app_nth[OF i] xs
    by (simp only: list_update_append pre, simp)
  have full: "?a ! i \<noteq> None" using ix by simp
  have vacant: "i < length (?a[i := None])" "?a[i := None] ! i = None" using ix by simp_all
  note get = extract_K[OF ix(1) full Kclip_parts(4), unfolded ix(2) option.sel]
  have len: "length vs < max_snat LENGTH('l)" using fit by linarith
  note scan = wbfilt_spec[OF refl len bound fit Kclip_parts(1-3)]
  show ?thesis unfolding wclip_at_def wclip_slot_def
    apply (simp only: nres_acost_bind_assoc nres_bind_left_identity prod.case f_nres_bind_right_identity nres_bind_right_identity)
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF get], hypsubst)
     apply (simp only: prod.case wclip_row_flat nres_acost_bind_assoc nres_bind_left_identity f_nres_bind_right_identity nres_bind_right_identity)
     apply (rule spec_bindK[OF scan], hypsubst)
     apply (rule spec_postK[OF upd_K[OF vacant Kclip_parts(5)]])
     apply (simp only: list_update_overwrite update)
    by simp
qed
abbreviation "clip_charge os \<equiv> sum_list (map (\<lambda>z. length (snd z) + 4 + 1) os) + 1"

theorem clip_all_spec:
  assumes n: "length os < max_snat LENGTH('l::len2)"
    and fit: "\<And>z. z \<in> set os \<Longrightarrow> length (snd z) + length (snd z) + 1 < max_snat LENGTH('l)"
    and bound: "\<And>z. z \<in> set os \<Longrightarrow> \<forall>v\<in>set (snd z). v < length ua"
  shows "wclip_all TYPE('l) ua (length os) (map Some os) \<le>
    SPECT (emb (\<lambda>r. r = map Some (map (clipped ua) os)) (lift_acost (clip_charge os *m Kclip)))"
proof -
  let ?n = "length os"
  let ?I = "\<lambda>i r. r = clip_prefix ua i os"
  let ?rate = "\<lambda>i. length (snd (os!i)) + 4"
  have loop: "wfor TYPE('l) 0 ?n (wclip_at TYPE('l) ua) (map Some os) \<le>
    SPECT (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>i. ?rate i+1) [0..<?n]) + 1) *m Kclip)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. ?rate i *m Kclip"])
    show "?I 0 (map Some os)" by (simp add: clip_prefix_def)
    show "wfR2 (?rate i *m Kclip)" for i by (rule wfR2_costmult[OF wfR2_Kclip])
    show "?rate i *m Kclip + for_it_cost \<le> (?rate i+1) *m Kclip" for i
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kclip_parts(6))
    show "for_exit_cost \<le> Kclip" by (rule Kclip_parts(2))
  next
    fix i a assume "0 \<le> i" and i: "i < ?n" and a: "?I i a"
    note mem = nth_mem[OF i]
    show "wclip_at TYPE('l) ua i a \<le> SPECT (emb (?I (Suc i)) (lift_acost (?rate i *m Kclip)))"
      unfolding a by (rule clip_at_spec[OF i prod.collapse[symmetric] fit[OF mem] bound[OF mem]])
  qed
  have eq: "map (\<lambda>i. ?rate i+1) [0..<?n] = map (\<lambda>z. length (snd z)+4+1) os"
    by (subst map_map[symmetric, where g="(!) os" and f="\<lambda>z. length (snd z)+4+1", unfolded comp_def]) (simp only: map_nth)
  show ?thesis using loop unfolding wclip_all_def eq by (simp add: clip_prefix_def)
qed
end
