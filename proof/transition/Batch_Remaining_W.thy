section \<open>Listing the surviving vertices after a batch\<close>
theory Batch_Remaining_W
  imports "Mikan_Removal.Batch_Node_W"
begin

text \<open>The mask already represents the current remainder. Scan the
  sorted list of the last division, whose size decreases after each
  restart. A scan of the original input at each restart would lose
  the geometric bound.\<close>

definition wsurvivors :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow>
  (wflat_vertices,ecost) nrest" where
  "wsurvivors Ty Ps np ua = doN {
    xs \<leftarrow> wbfilt Ty Ps np ua;
    wvs_flat_take Ty xs }"

sepref_register "wsurvivors TYPE('l::len2)"

sepref_def wsurvivors_impl is "uncurry2 (PR_CONST (wsurvivors TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
     \<rightarrow>\<^sub>a wflat_vertices_assn TYPE('l)"
  unfolding PR_CONST_def wsurvivors_def by sepref_solver

abbreviation "Ksurvivors \<equiv> Kshape0 + Kflat_row"
lemma wfR2_Ksurvivors: "wfR2 Ksurvivors" by (simp add: wfR2_Kshape0 wfR2_Kflat_row)

context nested_word_ram
begin

theorem survivors_bound:
  assumes A: "A \<subseteq> V" and U: "U \<subseteq> A" and ps: "sorted_wrt (<) Ps" "set Ps = A"
    and mask: "wide_mask U ua" and fit: "2*G.vol A+1 < max_snat LENGTH('l::len2)"
  shows "wsurvivors TYPE('l) Ps (length Ps) ua \<le>
    SPECT (emb (\<lambda>x. x = (card U,sorted_list_of_set U)) (lift_acost ((2*G.vol A+3) *m Ksurvivors)))"
proof -
  have dist: "distinct Ps" using ps(1) by (simp add: strict_sorted_iff)
  note np = thin_capacity[OF dist ps(2) A]
  have size: "length Ps < max_snat LENGTH('l)" "length Ps+length Ps+1 < max_snat LENGTH('l)"
    using np fit by arith+
  have v: "\<forall>u\<in>set Ps. u < length ua" using ps(2) A region mask unfolding wide_mask_def by auto
  have eq: "sorted_list_of_set U = filter ((!) ua) Ps"
    by (rule ps_canonical[OF sorted_wrt_filter[OF ps(1)]])
       (use ps(2) U v mask in \<open>auto simp: wide_mask_def\<close>)
  have card: "length (filter ((!) ua) Ps) = card U" by (simp flip: eq)
  have n: "length (filter ((!) ua) Ps) \<le> length Ps" by (rule length_filter_le)
  note f = wbfilt_spec[OF refl size(1) v size(2) Kshape0_parts(15,2,8)]
  note copy = wvs_flat_take_spec[OF le_less_trans[OF n size(1)]]
  show ?thesis unfolding wsurvivors_def
    apply (rule spec_moreK[where a="length Ps+2+(length (filter ((!) ua) Ps)+1)"])
    apply (rule spec_bindK[OF spec_weaken[OF f costmult_mono_right[OF acost_le_add_right_trans[OF acost_le_refl]]]], hypsubst)
    apply (rule spec_postK[OF spec_weaken[OF copy costmult_mono_right[OF acost_le_add_left]]])
    apply (simp only: card eq)
    using np n by arith
qed

lemmas wsurvivors_llvm =
  llvm_costed_refinement[OF wsurvivors_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] survivors_bound]

end

end
