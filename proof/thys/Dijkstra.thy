section \<open>Refining the fixed-width Dijkstra pass to LLVM\<close>
theory Dijkstra
  imports Mikan_Shared.Dijkstra_Core
begin

sepref_def heap_push_impl is "uncurry4 heap_push"
  :: "(array_assn key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a key_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a array_assn key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn"
  unfolding heap_push_def sift_up_prog_def heap_swap_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

sepref_def heap_pop_impl is "uncurry2 heap_pop"
  :: "(array_assn key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a array_assn key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a key_assn \<times>\<^sub>a vid_assn"
  unfolding heap_pop_def sift_down_prog_def min_child_prog_def heap_swap_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

sepref_register heap_push heap_pop

text \<open>Refine the scan of one adjacency list once. The outer loop
  can then use its refinement rule without reopening the relaxation loop.\<close>

abbreviation "dijkstra_state_assn \<equiv> array_assn key_assn \<times>\<^sub>a array_assn bool1_assn
  \<times>\<^sub>a array_assn key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn"

sepref_def settle_impl is "uncurry6 settle_prog"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
      *\<^sub>a (array_assn key_assn)\<^sup>k *\<^sub>a (array_assn key_assn)\<^sup>k
      *\<^sub>a vid_assn\<^sup>k *\<^sub>a key_assn\<^sup>k *\<^sub>a dijkstra_state_assn\<^sup>d
      \<rightarrow>\<^sub>a dijkstra_state_assn"
  unfolding settle_prog_def relax_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(256)")
  by sepref_solver

sepref_register settle_prog
declare settle_impl_def[llvm_inline]

sepref_def dijkstra_impl is "uncurry4 dijkstra_prog"
  :: "vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
      *\<^sub>a (array_assn key_assn)\<^sup>k *\<^sub>a (array_assn key_assn)\<^sup>k
      \<rightarrow>\<^sub>a array_assn key_assn \<times>\<^sub>a array_assn bool1_assn"
  unfolding dijkstra_prog_def dloop_prog_def dbody_def
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(256)")
  by sepref_solver

text \<open>The heap operations are inlined. No C header: the arrays hold 256-bit integers, which the
  header generator cannot declare.\<close>

declare heap_push_impl_def [llvm_inline] heap_pop_impl_def [llvm_inline]

export_llvm dijkstra_impl file "../generated/mikan_dijkstra.ll"

abbreviation "dijkstra_input n st to sc pr ni sti toi sci pri \<equiv>
    vid_assn n ni ** array_assn vid_assn st sti ** array_assn vid_assn to toi
    ** array_assn key_assn sc sci ** array_assn key_assn pr pri"

abbreviation "dijkstra_post n st to sc pr \<equiv> \<lambda>(lab, fin).
    length lab = n \<and> length fin = n \<and> (\<forall>v<n.
    (fin ! v \<longleftrightarrow> reachable (rarcs n st to sc pr) 0 v) \<and>
    (fin ! v \<longrightarrow> is_shortest_distance (rarcs n st to sc pr) 0 v (lab ! v)))"

theorem dijkstra_impl_correct:
  assumes pre: "dpre n st to sc pr"
  shows "llvm_htriple
    ($lift_acost (dijkstra_cost n (length to)) ** dijkstra_input n st to sc pr ni sti toi sci pri)
    (dijkstra_impl ni sti toi sci pri)
    (\<lambda>r. (EXS res. \<up>(dijkstra_post n st to sc pr res) **
                  (array_assn key_assn \<times>\<^sub>a array_assn bool1_assn) res r)
              ** dijkstra_input n st to sc pr ni sti toi sci pri)"
  by (rule llvm_costed_refinement[OF dijkstra_impl.refine[to_hnr, unfolded APP_def hn_ctxt_def]
         dijkstra_correct[OF pre]])

end
