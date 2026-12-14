section \<open>One charged operation for arithmetic and comparisons\<close>
theory RAM_Arithmetic
  imports RAM_Refinement
begin

definition ram_binary :: "('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> ('w::len2,'c) ram_prog" where
  "ram_binary f a b = M.M (SUCC (f a b) 1)"

abbreviation op_sim where
  "op_sim \<equiv> rel_fun (=) (rel_fun (=) (ram_rel (=)))"

lemma ram_binaryI:
  assumes "\<And>a b h x c h'. run (p a b) h = SUCC x c h' \<Longrightarrow> x=f a b \<and> h'=h \<and> charges c=1"
  shows "op_sim p (ram_binary f)"
  by (auto simp: rel_fun_def ram_rel_def ram_binary_def dest: assms)

context llvm_prim_arith_setup
begin

lemma add_op: "op_sim ll_add (ram_binary (+))"
  and sub_op: "op_sim ll_sub (ram_binary (-))"
  and mul_op: "op_sim ll_mul (ram_binary (\<lambda>a b. a*b))"
  and and_op: "op_sim ll_and (ram_binary (AND))"
  and or_op: "op_sim ll_or (ram_binary (OR))"
  and xor_op: "op_sim ll_xor (ram_binary (XOR))"
  and eq_op: "op_sim ll_icmp_eq (ram_binary (\<lambda>a b. from_bool (a=b)))"
  and ne_op: "op_sim ll_icmp_ne (ram_binary (\<lambda>a b. from_bool (a\<noteq>b)))"
  and sle_op: "op_sim ll_icmp_sle (ram_binary (\<lambda>a b. from_bool (a <=s b)))"
  and slt_op: "op_sim ll_icmp_slt (ram_binary (\<lambda>a b. from_bool (a <s b)))"
  by (rule ram_binaryI, auto simp: ll_add_simp ll_sub_simp ll_mul_simp ll_and_simp ll_or_simp
       ll_xor_simp ll_icmp_simps run_simps Monad.consume_def sum_credits_single)+

lemma udiv_op: "op_sim ll_udiv (ram_binary (div))"
proof (rule ram_binaryI)
  fix a b h x c h'
  assume ok: "run (ll_udiv a b) h = SUCC x c h'"
  have "b \<noteq> 0" using ok
    by (auto simp: ll_udiv_def op_lift_arith2_def Let_def udivrem_is_undef_word_conv
        run_simps Monad.consume_def)
  then show "x=a div b \<and> h'=h \<and> charges c=1" using ok
    by (auto simp: ll_udiv_simp run_simps Monad.consume_def sum_credits_single)
qed

lemma shift_ok:
  fixes a b :: "'a::len word"
  assumes "run (op_lift_arith2 name shift_ovf f a b) h = SUCC x c h'"
  shows "unat b < LENGTH('a)"
  using assms by (auto simp: op_lift_arith2_def Let_def shift_ovf_def word_to_lint_to_uint_conv
     run_simps Monad.consume_def split: if_splits)

lemma shl_op: "op_sim ll_shl (ram_binary (\<lambda>a b. a << unat b))"
proof (rule ram_binaryI)
  fix a b h x c h'
  assume ok: "run (ll_shl a b) h = SUCC x c h'"
  show "x=a << unat b \<and> h'=h \<and> charges c=1"
    using ok by (auto simp: ll_shl_simp[OF shift_ok[OF ok[unfolded ll_shl_def]]]
      run_simps Monad.consume_def sum_credits_single)
qed

lemma ashr_op: "op_sim ll_ashr (ram_binary (\<lambda>a b. a >>> unat b))"
proof (rule ram_binaryI)
  fix a b h x c h'
  assume ok: "run (ll_ashr a b) h = SUCC x c h'"
  show "x=a >>> unat b \<and> h'=h \<and> charges c=1"
    using ok by (auto simp: ll_ashr_simp[OF shift_ok[OF ok[unfolded ll_ashr_def]]]
      run_simps Monad.consume_def sum_credits_single)
qed

end

end
