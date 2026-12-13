section \<open>One return through a layer of peels\<close>
theory Ascend_W
  imports "Mikan_Layer_Join.Keep_Join_W" "Mikan_Layer_Join.Pop_Source_W"
begin

hide_const (open) Correctness.cost

definition wascend :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wbout_table \<Rightarrow> wtgi_row \<Rightarrow> wlayer_done \<Rightarrow> (wlayer_done,ecost) nrest" where
  "wascend TY gr vs n m k b outs u y = (case u of (nu,Us) \<Rightarrow> case y of (cs,ok,ys,W) \<Rightarrow>
    MIf ok (doN {
      (ids,tg) \<leftarrow> wbtgo TY m k outs;
      (cs,r) \<leftarrow> wbsource_append TY m cs (nu,Us,ys);
      (cs,ok,ls,W) \<leftarrow> wkeep_join TY gr vs n r k b (cs,ids,tg) W;
      cs \<leftarrow> wpop_source TY m cs;
      RETURN (cs,ok,ls,W) })
    (doN {
      wbi_free_outer TY k outs;
      mop_free Us;
      RETURN (cs,False,ys,W) }))"

sepref_register "wascend TYPE('l::len2)"

sepref_def wascend_impl is "uncurry8 (PR_CONST (wascend TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (wbout_assn TYPE('l))\<^sup>d *\<^sub>a (wtarget_row_assn TYPE('l))\<^sup>d *\<^sub>a (wlayer_done_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wlayer_done_assn TYPE('l)"
  unfolding PR_CONST_def wascend_def by sepref_solver

definition Kascend :: "(char list,nat) acost" where
  "Kascend = Kbtgo_total + Kbsrc + Kkeep_join + Kbcfree + cost ''if'' 1"
lemma ascend_parts:
  "Kbtgo_total \<le> Kascend" "Kbsrc \<le> Kascend" "Kkeep_join \<le> Kascend" "Kbcfree \<le> Kascend"
  "cost ''if'' 1 \<le> Kascend"
  unfolding Kascend_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kascend: "wfR2 Kascend"
  by (simp add: Kascend_def wfR2_Kbtgo_total wfR2_Kbsrc wfR2_Kkeep_join wfR2_Kbcfree)

definition layer_out where
  "layer_out srcs vs Us z \<longleftrightarrow> distinct (snd z) \<and> set (snd z) \<subseteq> set vs \<and>
     (case fst z of None \<Rightarrow> set (snd z) \<subseteq> set Us
       | Some i \<Rightarrow> i < length srcs \<and> set (snd z) \<subseteq> set (fst (srcs!i)))"

abbreviation "routed srcs os \<equiv> map (bout_target (length srcs)) os"

lemma layer_targets:
  assumes outs: "\<forall>z\<in>set os. layer_out srcs vs Us z"
  shows "\<forall>t\<in>set (routed srcs os). target_ok (srcs@[(Us,ys)]) vs t"
proof
  fix t assume "t \<in> set (routed srcs os)"
  then obtain z where z: "z \<in> set os" "t = bout_target (length srcs) z" by auto
  show "target_ok (srcs@[(Us,ys)]) vs t" unfolding z(2)
    using bspec[OF outs z(1)] by (cases "fst z") (auto simp: layer_out_def target_ok_def nth_append)
qed

lemma layer_restrictions:
  assumes outs: "\<forall>z\<in>set os. layer_out srcs vs Us z"
  shows "restrictions (srcs@[(Us,ys)]) (routed srcs os) =
     map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (Us,ys) | Some i \<Rightarrow> srcs!i) (snd z)) os"
  unfolding map_map comp_def
  by (rule map_cong[OF refl]) (use outs in \<open>auto simp: layer_out_def nth_append split: option.splits\<close>)

context signed_rows
begin

definition ascend_result where
  "ascend_result vs srcs os b Us res = (case res of NegCycle \<Rightarrow> NegCycle | Return ys \<Rightarrow>
    combine vs (map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (Us,ys) | Some i \<Rightarrow> srcs!i) (snd z)) os) b)"

abbreviation "up_price vs srcs os b Us \<equiv>
   220 * (Suc b * (row_size vs + target_work os) + (source_items srcs + length Us) + Suc (length srcs) + length os + 1)"
abbreviation "ascend_price vs srcs os b Us \<equiv> 2*length os + 1 + (5*Suc (length srcs) +
   (up_price vs srcs os b Us + (4*length srcs+3+0))) + 1"

lemma up_exact: "layer_price vs (srcs@[(Us,ys)]) (routed srcs os) b = up_price vs srcs os b Us"
  by (simp add: comp_def)

end

context signed_rows
begin

theorem ascend_bound:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and src: "\<forall>z\<in>set srcs. source_ok z"
    and outs: "\<forall>z\<in>set os. layer_out srcs vs Us z"
    and ans: "region_answer E c (set Us) Us res" "set Us \<subseteq> {..<N}"
    and prev: "layer_done N srcs res y"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (up_price vs srcs os b Us)"
  shows "wascend TYPE('l) join_graph vs (length vs) (length srcs) (length os) b
      (wbout_rows os) (length Us,Us) y \<le> SPECT
       (emb (layer_done N srcs (ascend_result vs srcs os b Us res))
          (lift_acost (ascend_price vs srcs os b Us *m Kascend)))"
proof -
  let ?m = "length srcs" and ?n = "length os"
  obtain ok ys W where y: "y=(cp_children_of srcs,ok,ys,W)" and r: "mround_result (ok,ys)=res"
    and mem: "layer_clear N W" using prev unfolding layer_done_def by (cases y) auto
  have n: "?n < max_snat LENGTH('l)" "Suc ?m < max_snat LENGTH('l)"
    by (insert fit(2) room; unfold distrib_left mult_Suc_right; linarith)+
  show ?thesis unfolding wascend_def y prod.case
    apply (rule mif_K[OF _ _ ascend_parts(5)])
    subgoal premises ok
    proof -
      have r0: "res=Return ys" using r ok by (simp add: mround_result_def)
      have good: "source_ok (Us,ys)" using source_of_labels[OF _ ans(2)] ans(1)
        by (simp add: r0 region_answer_def)
      let ?src = "srcs@[(Us,ys)]"
      have S: "\<forall>z\<in>set ?src. source_ok z" using src good by simp
      have budget: "word_limit B (layer_price vs ?src (routed srcs os) b)" unfolding up_exact by (rule room)
      have nr: "length (routed srcs os)=?n" "length ?src = Suc ?m" by simp_all
      have target: "combine vs (restrictions ?src (routed srcs os)) b = ascend_result vs srcs os b Us res"
        unfolding layer_restrictions[OF outs] ascend_result_def r0 by simp
      note step = keep_join_bound[OF vs S layer_targets[OF outs] mem fit budget, unfolded up_exact, unfolded nr target]
      note keep = spec_weaken[OF step costmult_mono_right[OF ascend_parts(3)]]
      note ids = spec_weaken[OF wbtgo_spec[OF refl n(1), where m="?m"] costmult_mono_right[OF ascend_parts(1)]]
      note push = spec_weaken[OF wbsource_append_spec[OF refl n(2), where z="(Us,ys)"] costmult_mono_right[OF ascend_parts(2)]]
      have pair: "cp_child_of (Us,ys) = (length Us,Us,ys)" by (simp only: cp_child_of_def fst_conv snd_conv)
      note pop = spec_weaken[OF pop_source_bound[OF refl n(2), where z="(Us,ys)"] costmult_mono_right[OF ascend_parts(2)]]
      show ?thesis
        apply (rule spec_bindK[OF ids], hypsubst, simp only: prod.case)
        apply (rule spec_bindK[OF push[unfolded pair]], hypsubst, simp only: prod.case)
        apply (rule spec_bindK[OF keep])
        apply (simp only: split_paired_all layer_done_def prod.case)
        apply (rule spec_bindK[OF pop], hypsubst)
        by (rule spec_retK) (simp add: layer_done_def)
    qed
    subgoal premises fail
    proof -
      have r0: "res=NegCycle" using r fail by (simp add: mround_result_def)
      note drop = spec_weaken[OF wbi_free_outer_spec[OF refl n(1)] costmult_mono_right[OF ascend_parts(4)]]
      show ?thesis unfolding mop_free_def nres_bind_left_identity
        apply (rule spec_bindK[OF drop])
        by (rule spec_retK) (simp only: layer_done_def prod.case ascend_result_def r0 mresult.case mround_result_def mem; simp)
    qed
    done
qed

lemmas wascend_llvm =
  llvm_costed_refinement[OF wascend_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] ascend_bound]

end
end
