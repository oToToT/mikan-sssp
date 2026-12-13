section \<open>Using the division workspace to assemble the wide node\<close>
theory Pair_End_W
  imports Pair_Start_W
begin

text \<open>The bucket array is empty when the traversal returns. Reuse it
  to distribute the wide cuts, returning the same empty buckets. The
  two extra vertices in the search workspace never enter the mask.\<close>

type_synonym wgrid_data = "nat \<times> nat \<times> nat \<times> nat \<times> nat"
abbreviation "wgrid_data_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"

type_synonym wpacked_side = "nat \<times> wsized_node \<times> bool list \<times> wrws"
abbreviation "wpacked_side_assn TY \<equiv> wbcw TY \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wrws_assn TY"

definition wpack_side :: "'l::len2 itself \<Rightarrow> wgrid_data \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcollected \<Rightarrow> wrws
    \<Rightarrow> (wpacked_side,ecost) nrest" where
  "wpack_side TY sizes Ps np y W = (case (sizes,W) of ((D,d,den,num,peel),(a,b,pa,qa,bk,wm)) \<Rightarrow> doN {
     (i,node,ua,bk) \<leftarrow> wassemble_wide TY D d den num peel Ps np y bk;
     ua \<leftarrow> wmark TY Ps np False ua;
     RETURN (i,node,ua,a,b,pa,qa,bk,wm) })"

sepref_register "wpack_side TYPE('l::len2)"
sepref_def wpack_side_impl is "uncurry4 (PR_CONST (wpack_side TYPE('l::len2)))"
  :: "(wgrid_data_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wcollected_assn TYPE('l))\<^sup>d *\<^sub>a (wrws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpacked_side_assn TYPE('l)"
  unfolding PR_CONST_def wpack_side_def by sepref_solver

type_synonym wmerge_pair = "wflat_vertices \<times> wsized_node \<times> nat \<times> wsized_node"
type_synonym wpair_result = "wmerge_pair \<times> wside_memory \<times> seek_ws"
abbreviation "wmerge_pair_assn TY \<equiv> wflat_vertices_assn TY \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wsized_node_assn TY"
abbreviation "wpair_result_assn TY \<equiv> wmerge_pair_assn TY \<times>\<^sub>a wside_memory_assn TY \<times>\<^sub>a seek_ws_assn TY"

definition wpair_end :: "'l::len2 itself \<Rightarrow> wgrid_data \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wdriver
    \<Rightarrow> (wpair_result,ecost) nrest" where
  "wpair_end TY sizes Ps np z = (case z of (((vs,retry,nd,pa,qa),y,aux),cfg,W) \<Rightarrow> doN {
     (i,node,ua,W) \<leftarrow> wpack_side TY sizes Ps np y W;
     RETURN ((vs,nd,i,node),(ua,pa,qa,aux),cfg,W) })"

sepref_register "wpair_end TYPE('l::len2)"
sepref_def wpair_end_impl is "uncurry3 (PR_CONST (wpair_end TYPE('l::len2)))"
  :: "(wgrid_data_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wdriver_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpair_result_assn TYPE('l)"
  unfolding PR_CONST_def wpair_end_def by sepref_solver

context band_ram
begin

abbreviation "grid_data \<equiv> (D,d,batch_k e_pass,batch_count e_pass,batch_w e_pass)"

definition packed_side where
  "packed_side X Ps W z \<longleftrightarrow> (case z of (i,wide_nd,ua,work) \<Rightarrow>
     dispatch_index X i \<and> sized_layout Ps (batch_wide X e_pass) wide_nd \<and> wide_mask {} ua \<and> work = W)"

definition merge_pair where
  "merge_pair X Ps x \<longleftrightarrow> (case x of (vs,nd,i,wide_nd) \<Rightarrow>
     vs = remaining_array (rest_set X) \<and> sized_layout (snd vs) (batch_inner X e_pass) nd \<and>
     dispatch_index X i \<and> sized_layout Ps (batch_wide X e_pass) wide_nd)"

definition pair_result where
  "pair_result X Ps t B p z \<longleftrightarrow> merge_pair X Ps (fst z) \<and>
    side_memory t (fst (snd z)) \<and> build_memory X B p (snd (snd z))"


lemma pack_side:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and C: "bconst B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
    and hist: "stored_history X (batch_cuts X e_pass) ts (rest_set X)"
    and st: "collected (4*G.vol X) (rest_set X) ts y" and mem: "split_memory B p W"
  shows "wpack_side TYPE('l) grid_data Ps (length Ps) y W \<le>
    SPECT (emb (packed_side X Ps W) (lift_acost ((209 * G.vol X + 39) *m Kassemble)))"
proof -
  have M: "0 < G.vol X" by (rule less_le_trans[OF _ on]) simp
  have e: "2 \<le> (2::nat)^e_pass"
    using power_increasing[OF batch_exponent_choice(1)[OF b], of "2::nat"] by simp
  note path = batch_output(1)[OF X inv M e]
  note sub = batch_wide_plan(2)[OF X inv M e]
  obtain a b0 pa qa bk m where W: "W = (a,b0,pa,qa,map Some bk,m)" "emptied N bk"
    using mem by (cases W rule: prod_cases6) (auto simp: split_memory_def rws_ok_def)
  have mask: "wide_mask (rest_set X) (fst y)" using st unfolding collected_def case_prod_unfold by blast
  have dis: "distinct Ps" using ps(1) by (simp add: strict_sorted_iff)
  have np: "length Ps \<le> G.vol X" by (rule target_capacity(2)[OF dis ps(2) X])
  have n: "length Ps < max_snat LENGTH('l)" using wide_space(2)[OF C X fit] np by arith
  note pack = assemble_bound[OF X M b ps hist path st W(2) C fit]
  note clear = spec_weaken[OF pair_mark[OF X ps(2) mask sub n, of False, unfolded if_False]
      costmult_mono_right[OF assemble_parts(1)]]
  note idx = wide_dispatch[OF X inv M e hist]
  note wide_nd = packed_batch_node[OF X ps hist]
  show ?thesis unfolding wpack_side_def W(1) prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF pack], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF clear])
     apply (rule spec_retK[where n=0])
     apply (simp only: packed_side_def prod.case)
     apply (intro conjI idx wide_nd refl TrueI)
    using np by arith
qed


lemma pair_end:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and on: "(2::nat)^(2*2^e_pass) \<le> G.vol X" and b: "6 \<le> b"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and C: "bconst B"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)"
    and result: "driver_result (4*G.vol X) X t (build_memory X B p) z"
  shows "wpair_end TYPE('l) grid_data Ps (length Ps) z \<le>
     SPECT (emb (pair_result X Ps (t+epochs_for (pass_list X e_pass)) B p)
        (lift_acost ((209 * G.vol X + 39) *m Kassemble)))"
proof -
  let ?t = "t+epochs_for (pass_list X e_pass)"
  obtain vs retry nd pa qa y aux cfg W where z: "z = (((vs,retry,nd,pa,qa),y,aux),cfg,W)"
    by (metis prod.collapse)
  note finish = result[unfolded z driver_done_def prod.case driver_env_def fst_conv snd_conv]
  obtain ts where hist: "stored_history X (batch_cuts X e_pass) ts (rest_set X)"
    "collected (4 * G.vol X) (rest_set X) ts y" using finish by blast
  have mem: "split_memory B p W" using finish unfolding walk_memory_def fst_conv snd_conv by blast
  note pack = pack_side[OF X inv on b ps C fit hist mem]
  show ?thesis unfolding z wpair_end_def prod.case
    apply (rule spec_moreK[where a="209 * G.vol X + 39 + 0"])
     apply (rule spec_bindK[OF pack])
    subgoal for x
    proof -
      assume pack: "packed_side X Ps W x"
      obtain i wide_nd ua work where x: "x = (i,wide_nd,ua,work)" by (cases x rule: prod_cases4) auto
      show ?thesis unfolding x prod.case
        by (rule spec_retK) (use finish pack[unfolded x] in
          \<open>unfold pair_result_def merge_pair_def packed_side_def side_memory_def fst_conv snd_conv prod.case; blast\<close>)
    qed
    by simp
qed

end
end
