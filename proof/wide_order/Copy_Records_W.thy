section \<open>Creating an independent second view of a search trace\<close>
theory Copy_Records_W
  imports "Mikan_Driver.Driver_Rate"
begin

text \<open>The cursor search stores the records once. Immediately before
  the two distributions, make a second owned copy. Each record pays for
  one read and one amortized insertion into a growable array.\<close>

definition wcopy_point :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list
    \<Rightarrow> ((nat \<times> nat) list,ecost) nrest" where
  "wcopy_point TY pts i ys = doN {
     p \<leftarrow> mop_dnth pts i;
     ASSERT (length ys + length ys + 1 < max_snat LENGTH('l));
     mop_dpush ys p }"

definition wcopy_points :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list
    \<Rightarrow> ((nat \<times> nat) list,ecost) nrest" where
  "wcopy_points TY pts = doN {
     n \<leftarrow> mop_dlen pts;
     acc \<leftarrow> mop_dempty (wpair_assn TY) TY;
     wfor TY 0 n (wcopy_point TY pts) acc }"

sepref_register "wcopy_points TYPE('l::len2)"

sepref_def wcopy_points_impl is "PR_CONST (wcopy_points TYPE('l::len2))"
  :: "(bkt_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wcopy_points_def wcopy_point_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma copy_point_bound:
  assumes i: "i < length pts" and f: "length ys + length ys + 1 < max_snat LENGTH('l::len2)"
  shows "wcopy_point TYPE('l) pts i ys \<le> SPECT (emb
    (\<lambda>r. r = ys @ [pts ! i]) (lift_acost blk_bf))"
proof -
  have step: "mop_array_nth_cost + dpush_acost \<le> blk_bf"
    unfolding blk_bf_def by (fast intro: acost_add_mono_nat acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  show ?thesis unfolding wcopy_point_def
    apply (rule spec_weaken[OF _ step])
    apply (rule spec_bind[OF stack_nth_spec[OF i]], hypsubst)
    by (rule spec_assertK[OF f]) (simp add: mop_dpush_def)
qed

lemma copy_points_bound:
  assumes f: "length pts + length pts + 1 < max_snat LENGTH('l::len2)"
  shows "wcopy_points TYPE('l) pts \<le> SPECT (emb
    (\<lambda>r. r = pts) (lift_acost ((1+(length pts+1)) *m Kshape0)))"
proof -
  let ?I = "\<lambda>i ys. ys = take i pts"
  let ?n = "length pts"
  have fit: "?n < max_snat LENGTH('l)" using f by linarith
  have W: "wfor TYPE('l) 0 ?n (wcopy_point TYPE('l) pts) [] \<le> SPECT
     (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<?n]) + 1) *m Kshape0)))"
  proof (rule wfor_nrule[OF zero_le fit, where I = "?I" and C = "\<lambda>_. blk_bf"])
    show "?I 0 []" by simp
    show "wfR2 blk_bf" by (rule wfR2_blk_bf)
    show "blk_bf + for_it_cost \<le> 1 *m Kshape0" "for_exit_cost \<le> Kshape0"
      using Kshape0_parts(15,2) by (simp_all add: costmult_one)
  next
    fix i ys assume lo: "0 \<le> i" and i: "i < ?n" and I: "?I i ys"
    have l: "length ys \<le> ?n" unfolding I by simp
    have ff: "length ys + length ys + 1 < max_snat LENGTH('l)" using l f by linarith
    show "wcopy_point TYPE('l) pts i ys \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_bf))"
      by (simp only: take_Suc_conv_app_nth[OF i] I[symmetric] copy_point_bound[OF i ff])
  qed
  have init: "mop_dempty (wpair_assn TYPE('l)) TYPE('l) \<le>
      SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kshape0)))"
    unfolding mop_dempty_def by (rule spec_oneK[OF _ Kshape0_parts(8)]) simp
  show ?thesis unfolding wcopy_points_def mop_dlen_bind
    apply (rule spec_bindK[OF init], hypsubst)
    using W by (simp add: sum_list_triv)
qed

end
