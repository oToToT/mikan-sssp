section \<open>Decoding the solver response from the returned words and memory\<close>
theory Read_Witness
  imports Witness_Run "Mikan_Array_Memory.Read_Block"
begin

type_synonym 'l word_reply =
  "('l word \<times> 1 word ptr \<times> 'l word ptr) \<times> 'l word \<times> 'l word_edge ptr"

definition read_edges :: "llvm_memory \<Rightarrow> 'l::len2 word_edge ptr \<Rightarrow> arc list" where
  "read_edges h p = map (\<lambda>(u,v,z). (unat u,unat v,sint z)) (read_block h p)"

definition read_witness :: "llvm_memory \<Rightarrow> 'l::len2 word_reply \<Rightarrow> wpub_result \<times> nat \<times> arc list" where
  "read_witness h r =
    (case r of ((t,bs,ds),k,zs) \<Rightarrow>
      ((unat t, map to_bool (read_block h bs), map sint (read_block h ds)), unat k, read_edges h zs))"

abbreviation readable_block where
  "readable_block h p \<equiv> stored_block h p (read_block h p)"

definition readable_reply :: "llvm_memory \<Rightarrow> 'l::len2 word_reply \<Rightarrow> bool" where
  "readable_reply h r \<longleftrightarrow> (case r of ((t,bs,ds),k,zs) \<Rightarrow>
    readable_block h bs \<and> readable_block h ds \<and> readable_block h zs)"

lemma unpack_index:
  assumes "(w,n) \<in> snat_rel' TYPE('l::len2)"
  shows "unat w = n"
  using assms by (simp add: snat_rel_def snat.rel_def in_br_conv snat_eq_unat(2))

lemma unpack_edges:
  assumes held: "held_in (wpub_arcs_assn TYPE('l::len2) A p) h"
  shows "read_edges h p = A"
proof -
  have pure: "is_pure (wpub_arc_assn TYPE('l))" by simp
  show ?thesis
    unfolding read_edges_def
    apply (rule llvm_prim_mem_setup.read_decoded[OF pure held])
    subgoal for y x
      by (cases y; cases x; auto simp: sint_rel_def sint.rel_def in_br_conv dest: unpack_index)
    done
qed

lemma input_block:
  assumes held: "held_in (wpub_arcs_assn TYPE('l::len2) A p) h"
  shows "stored_block h p (word_edges A)"
proof -
  have pure: "is_pure (wpub_arc_assn TYPE('l))" by simp
  have eq: "read_block h p = word_edges A"
    unfolding word_edges_def
    apply (rule llvm_prim_mem_setup.read_encoded[OF pure held])
    subgoal for y x
      by (cases y; cases x; auto simp: sint_rel_def sint.rel_def in_br_conv
          word_sint.Rep_inverse dest: unpack_index)
    done
  show ?thesis using llvm_prim_mem_setup.held_read(1)[OF pure held] unfolding eq .
qed

lemma read_representation:
  assumes out: "held_in (run_assn TYPE('l::len2) x r) h"
  shows "read_witness h r = x" "readable_reply h r"
proof -
  obtain t marks labels k arcs where x: "x=((t,marks,labels),k,arcs)" by (cases x; rename_tac a b c; case_tac a; auto)
  obtain u bs ds v zs where r: "r=((u,bs,ds),v,zs)" by (cases r; rename_tac a b c; case_tac a; auto)
  note pub = held_pair(1)[OF out[unfolded x r]]
  note arrays = held_pair(2)[OF pub]
  note cyc = held_pair(2)[OF out[unfolded x r]]
  note tag = unpack_index[OF held_pure[OF held_pair(1)[OF pub]]]
  note len = unpack_index[OF held_pure[OF held_pair(1)[OF cyc]]]
  note M = held_pair(1)[OF arrays]
  note D = held_pair(2)[OF arrays]
  note Z = held_pair(2)[OF cyc]
  have a: "is_pure bool1_assn" and b: "is_pure (sint_assn' TYPE('l))"
    and c: "is_pure (wpub_arc_assn TYPE('l))" by simp_all
  have marks: "map to_bool (read_block h bs) = marks"
    by (rule llvm_prim_mem_setup.read_decoded[OF a M])
       (simp add: bool1_rel_def bool.rel_def in_br_conv)
  have labels: "map sint (read_block h ds) = labels"
    by (rule llvm_prim_mem_setup.read_decoded[OF b D])
       (simp add: sint_rel_def sint.rel_def in_br_conv)
  show "read_witness h r = x"
    by (simp only: read_witness_def r x prod.case tag marks labels len unpack_edges[OF Z])
  show "readable_reply h r"
    using llvm_prim_mem_setup.held_read(1)[OF a M] llvm_prim_mem_setup.held_read(1)[OF b D]
      llvm_prim_mem_setup.held_read(1)[OF c Z] by (simp add: readable_reply_def r)
qed

lemma read_storage:
  assumes stored: "witness_storage TYPE('l::len2) A x r h"
  shows "read_witness h r = x" "readable_reply h r"
    "stored_block h (array_base (word_edges A)) (word_edges A::'l word_edge list)"
proof -
  let ?p = "array_base (word_edges A)"
  have both: "held_in (run_assn TYPE('l) x r ** wpub_arcs_assn TYPE('l) A ?p) h"
    using stored unfolding witness_storage_def held_in_def by (auto simp: sep_conj_assoc)
  show "read_witness h r = x" "readable_reply h r"
    by (rule read_representation[OF held_conj(1)[OF both]])+
  show "stored_block h ?p (word_edges A::'l word_edge list)"
    by (rule input_block[OF held_conj(2)[OF both]])
qed

text \<open>Read the answer directly from the result of the evaluator. Each
  non-null pointer denotes a full block with the encoded values.\<close>

theorem witness_reply:
  assumes w: "witness_width b n A s \<le> LENGTH('l::len2)"
  obtains r c h where
    "witness_run TYPE('l) n A s = SUCC r c h"
    "readable_reply h r"
    "witness_contract n A s (read_witness h r)"
    "stored_block h (array_base (word_edges A)) (word_edges A::'l word_edge list)"
    "wfR2 c"
    "real (Sum_any (the_acost c)) \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
    "b * (ram_size n A s + Sum_any (the_acost c)) < max_snat LENGTH('l)"
proof (rule witness_execution[OF w])
  fix r x c h
  assume run: "witness_run TYPE('l) n A s = SUCC r c h"
    and answer: "witness_contract n A s x" and storage: "witness_storage TYPE('l) A x r h"
    and cost: "wfR2 c"
      "real (Sum_any (the_acost c)) \<le> 2^95 * 823294 * public_growth n (length A) (weight_bound A)"
      "b * (ram_size n A s + Sum_any (the_acost c)) < max_snat LENGTH('l)"
  note mem = read_storage[OF storage]
  show thesis by (rule that[OF run mem(2) _ mem(3) cost]) (simp only: mem(1) answer)
qed

lemmas input64_reply = witness_reply[OF input64_width]

ML_val \<open>if null (Thm_Deps.all_oracles @{thms witness_reply input64_reply})
  then () else error "Oracle in the output decoding proof"\<close>

end
