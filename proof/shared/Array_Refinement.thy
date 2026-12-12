section \<open>Array operations and signed constants for Sepref\<close>
theory Array_Refinement
  imports NREST_Loops
begin

lemma sint_scast_up: "is_up' SCAST('a::len \<rightarrow> 'b::len) \<Longrightarrow> sint (SCAST('a \<rightarrow> 'b) x) = sint x"
  by (rule sint_up_scast) (simp add: is_up is_up')

lemma sint_sext_64_128_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_sext x TYPE(128 word), PR_CONST (SPECc1 ''sext'' (id :: int \<Rightarrow> int)))
     \<in> (sint_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE(128)"
proof -
  have up: "is_up' SCAST(64 \<rightarrow> 128)"
    by (simp add: is_up')
  show ?thesis
    unfolding SPECc1_def PR_CONST_def
    unfolding one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv sint_rel_def sint.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_sext_simp[OF up])
    apply vcg
    apply (simp add: sint_scast_up[OF up] sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

text \<open>Sepref needs these registered to bind constant arguments, and a rule for the constant 0.\<close>

sepref_register mop_array_upd mop_array_nth

lemma hn_sint_0'[sepref_fr_rules]:
  "hn_refine \<box> (return 0::_ llM) \<box> (sint_assn' TYPE('a::len)) (RETURNTecost$PR_CONST (sint_const TYPE('a) 0))"
  unfolding APP_def
  apply sepref_to_hoare unfolding sint_rel_def sint.rel_def in_br_conv by vcg

text \<open>The frame rule frees arrays with a bare \<open>narray_free\<close>; inline it so code generation accepts it.\<close>

declare narray_free_def [llvm_inline]

end
