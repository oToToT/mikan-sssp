section \<open>Recursing on the padded children\<close>
theory Walk_W
  imports "Mikan_Batch_Traverse.Splice_Bill"
begin

definition wwalk_expand :: "'l::len2 itself \<Rightarrow> seek_config \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wrws
    \<Rightarrow> (wexpansion,ecost) nrest" where
  "wwalk_expand TY config vs xs W = (case config of
    (cfg,M,fuel,D,d,gridW) \<Rightarrow> wexpand_piece TY cfg D d gridW vs xs W)"

sepref_register "wwalk_expand TYPE('l::len2)"
sepref_def wwalk_expand_impl is "uncurry3 (PR_CONST (wwalk_expand TYPE('l::len2)))"
  :: "(seek_config_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d
      *\<^sub>a (wrws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wexpansion_assn TYPE('l)"
  unfolding PR_CONST_def wwalk_expand_def by sepref_solver

definition wwalk_body :: "'l::len2 itself \<Rightarrow> wwalk \<Rightarrow> wwalk" where
  "wwalk_body TY H x = (case x of (vs,e,xs,depth,buff,cfg,W) \<Rightarrow> doN {
    ASSERT (2 < max_snat LENGTH('l));
    (big,compact) \<leftarrow> wseek_route TY cfg vs e 2;
    bottom \<leftarrow> SPECc2 ''icmp_eq'' (=) depth 0;
    stop \<leftarrow> SPECc2 ''or'' (\<or>) bottom compact;
    MIf big
      (MIf stop
        (doN { y \<leftarrow> wemit_leaf TY vs e xs buff; RETURN (y,cfg,W) })
        (doN {
          ASSERT (1 \<le> depth);
          k \<leftarrow> SPECc2 ''sub'' (-) depth 1;
          (nk,rows,W) \<leftarrow> wwalk_expand TY cfg vs xs W;
          ASSERT (nk+nk < max_snat LENGTH('l));
          total \<leftarrow> SPECc2 ''add'' (+) nk nk;
          ASSERT (1 \<le> total);
          no \<leftarrow> SPECc2 ''sub'' (-) total 1;
          wsplice_loop TY H k no rows (buff,cfg,W) }))
      (doN { y \<leftarrow> wemit_leaf TY vs e xs buff; RETURN (y,cfg,W) }) })"

context
  fixes H :: wwalk and HI
  assumes H_rule [sepref_fr_rules]: "(HI, PR_CONST H) \<in>
    (wwalk_input_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a wwalk_state_assn TYPE('l)"
begin

lemmas splice_loop_rule[sepref_fr_rules] = wsplice_loop_impl.refine[OF H_rule]
sepref_register "wwalk_body TYPE('l::len2) H"
sepref_register wsplice_loop_rec: "wsplice_loop TYPE('l::len2) H"

sepref_def wwalk_body_impl is "PR_CONST (wwalk_body TYPE('l::len2) H)"
  :: "(wwalk_input_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wwalk_state_assn TYPE('l)"
  unfolding PR_CONST_def wwalk_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end

text \<open>As for the band recursion, prove monotonicity from the
  defining equations of the generated functions. This step has no
  hypothesis about a supplied implementation of the recursive call.\<close>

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
  in fold expose [(@{const_name wwalk_body_impl}, @{binding wwalk_body_impl_raw}),
       (@{const_name wsplice_loop_impl}, @{binding wsplice_loop_impl_raw}),
       (@{const_name wsplice_step_impl}, @{binding wsplice_step_impl_raw})] lthy end\<close>

lemma wsplice_loop_impl_mono[partial_function_mono]:
  "M_mono (\<lambda>rec. wsplice_loop_impl rec s n ks w)"
  unfolding wsplice_loop_impl_raw wsplice_step_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wwalk_body_impl_mono:
  "M.mono_body (\<lambda>rec. wwalk_body_impl rec x)"
  unfolding wwalk_body_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wwalk_body_mono: "mono2 (wwalk_body TYPE('l::len2))"
  unfolding wwalk_body_def wsplice_loop_def wsplice_step_def wfor_def
  apply (simp only: split_beta)
  by refine_mono

definition wwalk :: "'l::len2 itself \<Rightarrow> wwalk_input \<Rightarrow> (wwalk_state,ecost) nrest" where
  "wwalk TY = RECT' (wwalk_body TY)"

definition wwalk_impl where
  "wwalk_impl x = (ll_call (REC' wwalk_body_impl x) :: _ llM)"

lemma wwalk_unfold:
  "wwalk TYPE('l::len2) x = consume (wwalk_body TYPE('l) (wwalk TYPE('l)) x) (cost ''call'' 1)"
  unfolding wwalk_def by (rule RECT'_unfold[OF wwalk_body_mono])

lemma wwalk_hnr:
  fixes AI AO
  defines "AI \<equiv> wwalk_input_assn TYPE('l::len2)" and "AO \<equiv> wwalk_state_assn TYPE('l)"
  shows "hn_refine (hn_ctxt AI ax px) (wwalk_impl px)
      (hn_invalid AI ax px) AO (wwalk TYPE('l) ax)"
proof -
  have P: "hn_refine (hn_ctxt AI ax px ** \<box>) (ll_call (REC' wwalk_body_impl px) :: _ llM)
      (hn_invalid AI ax px) AO (RECT' (wwalk_body TYPE('l)) ax)"
  proof (rule hnr_RECT_aux[where cB="wwalk_body_impl :: (_ \<Rightarrow> _ llM) \<Rightarrow> _ \<Rightarrow> _ llM" and F="\<box>" and Rx=AI and Ry=AO and F'="hn_invalid AI"])
    fix cf :: "_ \<Rightarrow> _ llM" and af ax px
    assume Rec: "\<And>x y. hn_refine (hn_ctxt AI x y ** \<box>) (cf y) (hn_invalid AI x y) AO (af x)"
    have Rec0: "\<And>x y. hn_refine (hn_ctxt AI x y) (cf y) (hn_invalid AI x y) AO (af x)"
      using Rec by (simp only: sep_conj_empty)
    have H: "(cf, PR_CONST af) \<in> AI\<^sup>d \<rightarrow>\<^sub>a AO"
      by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule Rec0[unfolded hn_ctxt_def])
    have Body: "hn_refine (hn_ctxt AI ax px) (wwalk_body_impl cf px)
       (hn_invalid AI ax px) AO (wwalk_body TYPE('l) af ax)"
      using wwalk_body_impl.refine[OF H[unfolded AI_def AO_def], to_hnr, unfolded APP_def PR_CONST_def]
      unfolding AI_def AO_def .
    show "hn_refine (hn_ctxt AI ax px ** \<box>) (wwalk_body_impl cf px)
        (hn_invalid AI ax px) AO (wwalk_body TYPE('l) af ax)"
      using Body by (simp only: sep_conj_empty)
  next
    show "\<And>x. M.mono_body (\<lambda>f. wwalk_body_impl f x)" by (rule wwalk_body_impl_mono)
  qed
  show ?thesis unfolding wwalk_def wwalk_impl_def using P by (simp only: sep_conj_empty)
qed

lemma wwalk_refine:
  "(wwalk_impl, PR_CONST (wwalk TYPE('l::len2))) \<in>
    (wwalk_input_assn TYPE('l) )\<^sup>d \<rightarrow>\<^sub>a wwalk_state_assn TYPE('l)"
  by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule wwalk_hnr[unfolded hn_ctxt_def])

end
