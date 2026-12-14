section \<open>Running the timed word program on a concrete edge list\<close>
theory Witness_Run
  imports "Mikan_Witness_ABI.Witness_ABI" "Mikan_Array_Memory.Array_Memory"
begin
hide_const (open) Correctness.cost

type_synonym 'l word_edge = "'l word \<times> 'l word \<times> 'l word"

definition word_edges :: "arc list \<Rightarrow> 'l::len2 word_edge list" where
  "word_edges A = map (\<lambda>(u,v,z). (of_nat u,of_nat v,word_of_int z)) A"

lemma pack_index:
  assumes fit: "i < max_snat LENGTH('l::len2)"
  shows "(of_nat i, i) \<in> snat_rel' TYPE('l)"
proof -
  have "i \<in> Range (snat_rel' TYPE('l))" using fit by (simp add: snat_rel_range)
  then obtain y :: "'l word" where rel: "(y,i) \<in> snat_rel" by blast
  have "snat_invar y \<and> i=snat y" using rel
    by (simp add: snat_rel_def snat.rel_def in_br_conv)
  then have "of_nat i=y" by (simp add: snat_eq_unat(2))
  then show ?thesis using rel by simp
qed

lemma pack_weight:
  assumes "mag z \<le> B" "B < max_snat LENGTH('l::len2)"
  shows "(word_of_int z,z) \<in> sint_rel' TYPE('l)"
  using scale_mag_fits[OF assms]
  by (simp only: sint_rel_def sint.rel_def in_br_conv word_sint.Abs_inverse)

lemma pack_edges:
  assumes bound: "mag A < max_snat LENGTH('l::len2)"
  shows "(word_edges A,A)\<in>\<langle>the_pure (wpub_arc_assn TYPE('l))\<rangle>list_rel"
proof -
  have e: "(of_nat u,u) \<in> snat_rel' TYPE('l) \<and> (of_nat v,v) \<in> snat_rel' TYPE('l) \<and>
      (word_of_int z,z) \<in> sint_rel' TYPE('l)" if "(u,v,z)\<in>set A" for u v z
    using mag_list_elem[OF that] bound
    by (auto simp: mag_prod_def intro: pack_index pack_weight[OF _ bound])
  from e show ?thesis unfolding word_edges_def
  proof (induction A)
    case Nil then show ?case by simp
  next
    case (Cons a xs)
    obtain u v z where a: "a=(u,v,z)" by (cases a)
    have tail: "(map (\<lambda>(u,v,z). (of_nat u,of_nat v,word_of_int z)) xs,xs)
          \<in>\<langle>the_pure (wpub_arc_assn TYPE('l))\<rangle>list_rel"
      by (rule Cons.IH, rule Cons.prems) simp
    show ?case using tail Cons.prems[of u v z] unfolding a by simp
  qed
qed

lemma witness_inputs:
  fixes A :: "arc list"
  assumes w: "witness_width b n A s \<le> LENGTH('l::len2)"
  shows "n < max_snat LENGTH('l)" "length A < max_snat LENGTH('l)"
        "s < max_snat LENGTH('l)" "mag A < max_snat LENGTH('l)"
proof -
  have aux: "a \<le> k+8*(a+8)" for a k :: nat by arith
  have small: "n + length A + mag A < max_snat LENGTH('l)"
    by (rule le_less_trans[OF aux witness_fits(1)[OF w, unfolded public_max_def]])
  show "n < max_snat LENGTH('l)" using small by linarith
  show "length A < max_snat LENGTH('l)" using small by linarith
  show "mag A < max_snat LENGTH('l)" using small by linarith
  show "s < max_snat LENGTH('l)" by (rule witness_fits(4)[OF w])
qed

abbreviation run_assn where
  "run_assn TY \<equiv> wpub_result_assn TY \<times>\<^sub>a wcycle_assn TY"

lemma initialized_triple:
  assumes w: "witness_width b n A s \<le> LENGTH('l::len2)"
  shows "llvm_htriple ($lift_acost (witness_credits n A s) ** wpub_arcs_assn TYPE('l) A p)
        (wcycle_entry_impl (of_nat n::'l word) (of_nat (length A)) (of_nat s) p)
        (\<lambda>r. (EXS x. \<up>(witness_contract n A s x) ** run_assn TYPE('l) x r) **
              wpub_arcs_assn TYPE('l) A p)"
proof -
  note pack = pack_index[OF witness_inputs(1)[OF w]] pack_index[OF witness_inputs(2)[OF w]]
    pack_index[OF witness_inputs(3)[OF w]]
  note spec = witness_ram_llvm[OF w, where ai="of_nat n" and bib="of_nat (length A)"
     and bia="of_nat s" and bi=p]
  show ?thesis using spec
    by (simp only: hn_ctxt_def pure_def pack pure_true_conv sep_conj_empty')
qed

definition witness_run where
  "witness_run TYPE('l::len2) n A s =
    run (wcycle_entry_impl (of_nat n::'l word) (of_nat (length A)) (of_nat s) (array_base (word_edges A)))
     (array_memory (word_edges A::'l word_edge list))"

definition witness_storage where
  "witness_storage TYPE('l::len2) A x r h \<longleftrightarrow>
     memory_holds (run_assn TYPE('l) x r **
         wpub_arcs_assn TYPE('l) A (array_base (word_edges A)) ** GC) h"

theorem witness_succeeds:
  assumes w: "witness_width b n A s \<le> LENGTH('l::len2)"
  obtains r x c h where
    "witness_run TYPE('l) n A s = SUCC r c h"
    "witness_contract n A s x" "witness_storage TYPE('l) A x r h"
    "c \<le> witness_credits n A s"
proof -
  let ?a = "wpub_arc_assn TYPE('l)"
  let ?ys = "word_edges A::'l word_edge list"
  have pure: "is_pure ?a" by simp
  note rep = pack_edges[OF witness_inputs(4)[OF w]]
  note pre = llvm_prim_mem_setup.array_prepared[OF pure rep]
  have refund: "snd z = lift_acost (array_deposit A)"
    if "wpub_arcs_assn TYPE('l) A (array_base ?ys) z" for z
    by (rule llvm_prim_mem_setup.represented_credit[OF pure that])
  show thesis
    apply (rule preserved_run[OF initialized_triple[OF w] pre refund])
    apply assumption
    subgoal for r x c h
      apply (rule that[where r=r and x=x and c=c and h=h])
      by (simp_all only: witness_run_def witness_storage_def)
    done
qed

theorem witness_execution:
  assumes w: "witness_width b n A s \<le> LENGTH('l::len2)"
  obtains r x c h where
    "witness_run TYPE('l) n A s = SUCC r c h"
    "witness_contract n A s x" "witness_storage TYPE('l) A x r h"
    "wfR2 c"
    "real (Sum_any (the_acost c)) \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "b * (ram_size n A s + Sum_any (the_acost c)) < max_snat LENGTH('l)"
proof -
  obtain r x c h where run: "witness_run TYPE('l) n A s = SUCC r c h"
    and spec: "witness_contract n A s x" "witness_storage TYPE('l) A x r h"
    and le: "c \<le> witness_credits n A s" by (rule witness_succeeds[OF w])
  note sum_le = spent_sum_le[OF le witness_instruction_bound(1)]
  have time: "real (Sum_any (the_acost c)) \<le>
       2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    by (rule order_trans[OF of_nat_mono[OF sum_le(2)]])
       (use witness_instruction_bound(2)[of n A s] in \<open>simp only: cycle_total of_nat_numeral\<close>)
  have space: "b * (ram_size n A s + Sum_any (the_acost c)) \<le> witness_space b n A s"
    unfolding witness_space_def by (intro mult_le_mono2 add_left_mono sum_le(2))
  show thesis by (rule that[OF run spec sum_le(1) time le_less_trans[OF space witness_fits(3)[OF w]]])
qed

lemmas input64_execution = witness_execution[OF input64_width]

ML_val \<open>if null (Thm_Deps.all_oracles @{thms witness_succeeds witness_execution input64_execution})
  then () else error "Oracle in the concrete execution proof"\<close>

end
