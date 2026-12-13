section \<open>Closing the recursive call in the LLVM and cost semantics\<close>
theory Region_Rec_W
  imports "Mikan_Region_Program.Region_Program_W"
begin
hide_const (open) Correctness.cost

text \<open>The recursive call leaves the interface of the child loop, passes
  through the residual dispatch and returns to exactly the same workspace type.
  Expose the generated defining equations to the fixed-point monotonicity
  prover on that entire path.\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of lthy
    fun expose (name, binding) ctxt =
      let
        val d = Thm.axiom thy (name ^ "_def_raw")
        val (lhs, _) = Logic.dest_equals (Thm.prop_of d)
        val (c, _) = Term.dest_Const (Term.head_of lhs)
        val _ = if c = name then () else error "Not a defining equation"
      in snd (Local_Theory.note ((binding, []), [d]) ctxt) end
  in fold expose [(@{const_name wregion_body_impl}, @{binding wregion_body_impl_raw}),
     (@{const_name wregion_nonempty_impl}, @{binding wregion_nonempty_impl_raw}),
     (@{const_name wsplit_action_impl}, @{binding wsplit_action_impl_raw}),
     (@{const_name wsmall_action_impl}, @{binding wsmall_action_impl_raw}),
     (@{const_name wlarge_action_impl}, @{binding wlarge_action_impl_raw}),
     (@{const_name wrun_grid_impl}, @{binding wrun_grid_impl_raw}),
     (@{const_name wrun_residual_impl}, @{binding wrun_residual_impl_raw}),
     (@{const_name wrun_wide_impl}, @{binding wrun_wide_impl_raw}),
     (@{const_name wrun_short_impl}, @{binding wrun_short_impl_raw}),
     (@{const_name wexecute_node_impl}, @{binding wexecute_node_impl_raw}),
     (@{const_name wbsolve_kids_impl}, @{binding wbsolve_kids_impl_raw}),
     (@{const_name wbsolve_kid_step_impl}, @{binding wbsolve_kid_step_impl_raw}),
     (@{const_name wdispatch_impl}, @{binding wdispatch_impl_raw}),
     (@{const_name wregion_arg_impl}, @{binding wregion_arg_impl_raw})] lthy end\<close>

lemma wregion_children_mono[partial_function_mono]:
  "M_mono (\<lambda>rec. wbsolve_kids_impl (wregion_arg_impl rec) n rows w)"
  unfolding wbsolve_kids_impl_raw wbsolve_kid_step_impl_raw wregion_arg_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wregion_dispatch_mono[partial_function_mono]:
  "M_mono (\<lambda>rec. wbsolve_kids_impl (wdispatch_impl (wregion_arg_impl rec)) n rows w)"
  unfolding wbsolve_kids_impl_raw wbsolve_kid_step_impl_raw wdispatch_impl_raw wregion_arg_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wregion_body_impl_mono:
  "M.mono_body (\<lambda>rec. wregion_body_impl rec x)"
  unfolding wregion_body_impl_raw wregion_nonempty_impl_raw wsplit_action_impl_raw wsmall_action_impl_raw wlarge_action_impl_raw wrun_grid_impl_raw wrun_residual_impl_raw wrun_wide_impl_raw wrun_short_impl_raw wexecute_node_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wregion_body_mono: "mono2 (wregion_body TYPE('l::len2))"
  unfolding wregion_body_def wregion_nonempty_def wsplit_action_def wsmall_action_def wlarge_action_def wrun_grid_def wrun_residual_def wrun_wide_def wrun_short_def wexecute_node_def wbsolve_kids_def wbsolve_kid_step_def wdispatch_def wregion_arg_def wfor_def
  apply (simp only: split_beta)
  by refine_mono

definition wregion :: "'l::len2 itself \<Rightarrow> region_in \<Rightarrow> (region_out,ecost) nrest" where
  "wregion TY = RECT' (wregion_body TY)"

definition wregion_impl where
  "wregion_impl x = (ll_call (REC' wregion_body_impl x) :: _ llM)"

lemma wregion_unfold:
  "wregion TYPE('l::len2) x = consume (wregion_body TYPE('l) (wregion TYPE('l)) x) (cost ''call'' 1)"
  unfolding wregion_def by (rule RECT'_unfold[OF wregion_body_mono])

lemma wregion_hnr:
  fixes AI AO
  defines "AI \<equiv> region_in_assn TYPE('l::len2)" and "AO \<equiv> region_out_assn TYPE('l)"
  shows "hn_refine (hn_ctxt AI ax px) (wregion_impl px)
      (hn_invalid AI ax px) AO (wregion TYPE('l) ax)"
proof -
  have P: "hn_refine (hn_ctxt AI ax px ** \<box>) (ll_call (REC' wregion_body_impl px) :: _ llM)
      (hn_invalid AI ax px) AO (RECT' (wregion_body TYPE('l)) ax)"
  proof (rule hnr_RECT_aux[where cB="wregion_body_impl :: (_ \<Rightarrow> _ llM) \<Rightarrow> _ \<Rightarrow> _ llM" and F="\<box>" and Rx=AI and Ry=AO and F'="hn_invalid AI"])
    fix cf :: "_ \<Rightarrow> _ llM" and af ax px
    assume Rec: "\<And>x y. hn_refine (hn_ctxt AI x y ** \<box>) (cf y) (hn_invalid AI x y) AO (af x)"
    have Rec0: "\<And>x y. hn_refine (hn_ctxt AI x y) (cf y) (hn_invalid AI x y) AO (af x)"
      using Rec by (simp only: sep_conj_empty)
    have H: "(cf, PR_CONST af) \<in> AI\<^sup>d \<rightarrow>\<^sub>a AO"
      by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule Rec0[unfolded hn_ctxt_def])
    have Body: "hn_refine (hn_ctxt AI ax px) (wregion_body_impl cf px)
       (hn_invalid AI ax px) AO (wregion_body TYPE('l) af ax)"
      using wregion_body_impl.refine[OF H[unfolded AI_def AO_def], to_hnr, unfolded APP_def PR_CONST_def]
      unfolding AI_def AO_def .
    show "hn_refine (hn_ctxt AI ax px ** \<box>) (wregion_body_impl cf px)
        (hn_invalid AI ax px) AO (wregion_body TYPE('l) af ax)"
      using Body by (simp only: sep_conj_empty)
  next
    show "\<And>x. M.mono_body (\<lambda>f. wregion_body_impl f x)" by (rule wregion_body_impl_mono)
  qed
  show ?thesis unfolding wregion_def wregion_impl_def using P by (simp only: sep_conj_empty)
qed

lemma wregion_refine:
  "(wregion_impl, PR_CONST (wregion TYPE('l::len2))) \<in>
    (region_in_assn TYPE('l) )\<^sup>d \<rightarrow>\<^sub>a region_out_assn TYPE('l)"
  by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule wregion_hnr[unfolded hn_ctxt_def])


ML_val \<open>if null (Thm_Deps.all_oracles @{thms wregion_hnr wregion_unfold}) then () else error "Oracle"\<close>

end
