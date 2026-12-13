section \<open>Updating the active mask after a light cut\<close>
theory Batch_Clear_W
  imports Batch_Visit_W "Mikan_Deep_LLVM.Deep_Group_W"
begin

text \<open>Use the existing unmarking loop on the longer mask. Only the
  first cursor matters. Each record in the prefix names a distinct
  active vertex, so its removal pays for one iteration.\<close>

lemma Ku_parts: "for_exit_cost \<le> Ku" "cost ''icmp_sle'' 1 \<le> Ku" "cost ''if'' 1 \<le> Ku"
  unfolding Ku_def by (fast intro: acost_le_refl acost_le_add_right_trans acost_le_add_left_trans)+

lemma wfR2_Ku: "wfR2 Ku" by (simp add: Ku_def wfR2_blk_um for_it_cost_def for_exit_cost_def)

context band_ram
begin

definition wide_mask where
  "wide_mask U ua \<longleftrightarrow> length ua = Suc (Suc N) \<and> U = {v. v < Suc (Suc N) \<and> ua!v}"

definition wide_remaining where
  "wide_remaining U s \<longleftrightarrow> wide_mask U (fst s) \<and> snd s = G.vol U"

lemma clear_id:
  assumes U: "U \<subseteq> V" and x: "x \<in> U" and mask: "wide_mask U ua"
  shows "x < N" "x < length ua" "ua!x" "wide_mask (U - {x}) (ua[x:=False])"
    "G.vol U - mass!x = G.vol (U - {x})"
proof -
  show "x < N" using U x region by blast
  show "x < length ua" "ua!x" using mask x unfolding wide_mask_def by auto
  show "wide_mask (U - {x}) (ua[x:=False])"
    using mask unfolding wide_mask_def
    by (auto simp: nth_list_update, metis nth_list_update_neq nth_list_update_eq less_Suc_eq)
  show "G.vol U - mass!x = G.vol (U - {x})"
    unfolding G.vol_def using sum_diff1_nat[of "(!) mass" U x] x by simp
qed

lemma clear_step:
  assumes U: "U \<subseteq> V" and mask: "wide_mask U ua" and ml: "length mass = N"
    and j: "j < length pts" and x: "snd (pts!j) \<in> U"
  shows "wumbody TYPE('l::len2) N mass pts j (ua,G.vol U) \<le>
    SPECT (emb (wide_remaining (U - {snd (pts!j)})) (lift_acost blk_um))"
proof -
  note a = clear_id[OF U x mask]
  obtain d0 v where p: "pts!j = (d0,v)" by (cases "pts!j")
  note h = a[unfolded p snd_conv]
  have mv: "mass!v \<le> G.vol U"
  proof -
    have sub: "{v} \<subseteq> U" using x unfolding p snd_conv by blast
    show ?thesis using G.vol_mono[OF sub U] unfolding G.vol_def by simp
  qed
  show ?thesis
    unfolding wumbody_def prod.case mop_dnth_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def
      mop_list_set_def wsubz_def p snd_conv
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, (auto simp: wide_remaining_def p h mv; fail),
        (unfold blk_um_def blk_sz_def lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
      | (auto simp: ml j p h mv; fail))+
    done
qed

abbreviation "clear_rest U pts i \<equiv> U - set (map snd (take i pts))"

lemma clear_next:
  assumes U: "U \<subseteq> V" and ps: "distinct (map snd pts)" "set (map snd pts) \<subseteq> U"
    and ml: "length mass = N" and i: "i < length pts" and st: "wide_remaining (clear_rest U pts i) s"
  shows "wumbody TYPE('l::len2) N mass pts i s \<le>
    SPECT (emb (wide_remaining (clear_rest U pts (Suc i))) (lift_acost blk_um))"
proof -
  let ?R = "clear_rest U pts i"
  have x: "snd (pts!i) \<in> U" using ps(2) nth_mem[OF i] by auto
  have out: "snd (pts!i) \<notin> set (map snd (take i pts))"
    using distinct_take[OF ps(1), of "Suc i"] by (simp add: take_map take_Suc_conv_app_nth[OF i])
  have id: "snd (pts!i) \<in> ?R" using x out by blast
  have eq: "clear_rest U pts (Suc i) = ?R - {snd (pts!i)}" unfolding take_Suc_conv_app_nth[OF i] by auto
  obtain ua where s: "s = (ua,G.vol ?R)" and mask: "wide_mask ?R ua" using st unfolding wide_remaining_def by (cases s) auto
  show ?thesis unfolding s eq by (rule clear_step[OF _ mask ml i id]) (use U in blast)
qed

end

context band_ram
begin

lemma clear_loop:
  assumes U: "U \<subseteq> V" and ps: "distinct (map snd pts)" "set (map snd pts) \<subseteq> U"
    and ml: "length mass = N" and mask: "wide_mask U ua" and m: "m \<le> length pts" "m < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 m (wumbody TYPE('l) N mass pts) (ua,G.vol U) \<le>
    SPECT (emb (wide_remaining (clear_rest U pts m)) (lift_acost ((m+1) *m Ku)))"
proof -
  let ?I = "\<lambda>i. wide_remaining (clear_rest U pts i)"
  have loop: "wfor TYPE('l) 0 m (wumbody TYPE('l) N mass pts) (ua,G.vol U) \<le>
    SPECT (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<m]) + 1) *m Ku)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. blk_um"])
    show "?I 0 (ua,G.vol U)" using mask by (simp add: wide_remaining_def)
    show "wfR2 blk_um" by (rule wfR2_blk_um)
    show "blk_um + for_it_cost \<le> 1 *m Ku" by (simp only: costmult_one Ku_it)
    show "for_exit_cost \<le> Ku" by (rule Ku_parts(1))
  next
    fix i s assume "0 \<le> i" and i: "i < m" and s: "?I i s"
    show "wumbody TYPE('l) N mass pts i s \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_um))"
      by (rule clear_next[OF U ps ml less_le_trans[OF i m(1)] s])
  qed
  have sum: "sum_list (map (\<lambda>_. 1::nat) ys) = length ys" for ys :: "nat list" by (induction ys) simp_all
  show ?thesis using loop by (simp only: sum length_upt diff_zero)
qed

lemma clear_prefix:
  assumes U: "U \<subseteq> V" and ps: "distinct (map snd pts)" "set (map snd pts) \<subseteq> U"
    and ml: "length mass = N" and mask: "wide_mask U ua" and f: "N < max_snat LENGTH('l::len2)"
  shows "wunmark TYPE('l) N mass pts a ua (G.vol U) \<le>
    SPECT (emb (wide_remaining (clear_rest U pts a)) (lift_acost ((min a (length pts)+3) *m Ku)))"
proof -
  let ?j = "min a (length pts)"
  have len: "length pts \<le> N"
    using target_capacity(1)[OF ps(1) refl subset_trans[OF ps(2) U]] by simp
  have fit: "?j < max_snat LENGTH('l)" using f len by arith
  note loop = clear_loop[OF U ps ml mask min.cobounded2 fit]
  have eq: "?j+3 = 1+((0+1)+(?j+1))" by arith
  have choose: "MIf (a \<le> length pts) (RETURNT a) (RETURNT (length pts)) \<le>
    SPECT (emb (\<lambda>x. x = ?j) (lift_acost ((0+1) *m Ku)))"
    by (rule mif_K[OF _ _ Ku_parts(3)]) (rule spec_retK, simp)+
  have tk: "take ?j pts = take a pts" by (cases "a \<le> length pts") auto
  show ?thesis unfolding wunmark_def mop_dlen_bind eq
    apply (rule spec_bindK[OF specc2_K[OF Ku_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF choose], hypsubst)
    by (rule loop[unfolded tk])
qed

end

context band_ram
begin

lemma unmark_volume:
  assumes U: "U \<subseteq> V" and ps: "trace_on U (map hrec pts)"
    and ml: "length mass = N" and mask: "wide_mask U ua" and f: "N < max_snat LENGTH('l::len2)"
    and core: "set (map snd (take a (map hrec pts))) = U-R" and R: "R \<subseteq> U"
  shows "wunmark TYPE('l) N mass pts a ua (G.vol U) \<le>
    SPECT (emb (wide_remaining R) (lift_acost ((G.vol (U-R)+3) *m Ku)))"
proof -
  have eq: "map snd (map hrec xs) = map snd xs" for xs by (induction xs) (simp_all add: hrec_def)
  have h: "map snd (take a (map hrec pts)) = map snd (take a pts)" by (simp only: take_map eq)
  have d: "distinct (map snd pts)" and ids: "set (map snd pts) \<subseteq> U"
    using ps unfolding trace_on_def eq by blast+
  have vv: "set (map snd (take a pts)) = U-R" using core unfolding h .
  have da: "distinct (map snd (take a pts))" using distinct_take[OF d, of a] by (simp only: take_map)
  have bound: "min a (length pts) \<le> G.vol (U-R)"
    using target_capacity(2)[OF da vv subset_trans[OF Diff_subset U]] by simp
  have post: "clear_rest U pts a = R" using vv R by blast
  show ?thesis by (rule spec_moreK[OF clear_prefix[where a=a, OF U d ids ml mask f, unfolded post] add_le_mono1[OF bound]])
qed

end

context band_ram
begin

lemmas wunmark_volume_llvm =
  llvm_costed_refinement[OF wunmark_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] unmark_volume]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wunmark_volume_llvm wfR2_Ku})
  then () else error "Unexpected oracle in clearing a batch core"
\<close>
end
