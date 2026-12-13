section \<open>Joining the innermost band and the layer that requested it\<close>
theory One_Layer_W
  imports "Mikan_Layer_Step.Descend_W"
begin

type_synonym wlevel = "nat \<times> wbout_table \<times> nat"
abbreviation "wlevel_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wbout_assn TY \<times>\<^sub>a snat_assn' TY"
abbreviation "given_level os bo \<equiv> (length os,wbout_rows os,bo)"

definition wone_level :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    cp_children \<Rightarrow> wlevel \<Rightarrow> wlayer_ws \<Rightarrow> (wlayer_done,ecost) nrest" where
  "wone_level TY gr vs n m bi cs level W = (case level of (k,os,bo) \<Rightarrow> doN {
     (os,u,y) \<leftarrow> wbase TY gr vs n m k bi cs os W;
     wascend TY gr vs n m k bo os u y })"

sepref_register "wone_level TYPE('l::len2)"
sepref_def wone_level_impl is "uncurry7 (PR_CONST (wone_level TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d
     *\<^sub>a (wlevel_assn TYPE('l))\<^sup>d *\<^sub>a (wlayer_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wlayer_done_assn TYPE('l)"
  unfolding PR_CONST_def wone_level_def by sepref_solver

definition Kone_level :: "(char list,nat) acost" where "Kone_level = Kbase + Kascend"
lemma one_level_parts: "Kbase \<le> Kone_level" "Kascend \<le> Kone_level"
  unfolding Kone_level_def by (rule acost_le_add_nat, rule acost_le_add_left)
lemma wfR2_Kone_level: "wfR2 Kone_level" by (simp add: Kone_level_def wfR2_Kbase wfR2_Kascend)

context signed_rows
begin

abbreviation "level_result vs srcs bi os bo \<equiv>
  ascend_result vs srcs os bo (active_band vs os) (base_answer vs srcs os bi)"
abbreviation "one_price vs srcs bi os bo \<equiv>
  base_price vs srcs os bi + ascend_price vs srcs os bo (active_band vs os)"

definition ready_level where
  "ready_level vs srcs os \<longleftrightarrow> distinct vs \<and> set vs \<subseteq> {..<N} \<and>
    (\<forall>z\<in>set os. layer_out srcs vs (active_band vs os) z)"

lemma ready_facts:
  assumes ready: "ready_level vs srcs os"
  shows "distinct vs" "set vs \<subseteq> {..<N}" "\<forall>z\<in>set os. distinct (snd z) \<and> set (snd z) \<subseteq> set vs"
    "\<forall>z\<in>set os. layer_out srcs vs (active_band vs os) z" "set (active_band vs os) \<subseteq> {..<N}"
  using ready unfolding ready_level_def layer_out_def by (auto; blast)+

abbreviation "good_reply vs res \<equiv> region_answer E c (set vs) vs res"
abbreviation "base_ready vs srcs bi os \<equiv> good_reply (active_band vs os) (base_answer vs srcs os bi)"

lemma word_limit_le: "x \<le> y \<Longrightarrow> word_limit B y \<Longrightarrow> word_limit B x"
  by (rule order_trans[rotated], assumption, intro add_mono mult_le_mono order_refl, assumption)

lemma ascend_room:
  assumes room: "word_limit B (ascend_price vs srcs os b Us)"
  shows "word_limit B (up_price vs srcs os b Us)"
  by (rule word_limit_le[OF _ room], arith)

theorem one_level_bound:
  assumes ready: "ready_level vs srcs os" and src: "\<forall>z\<in>set srcs. source_ok z"
    and first: "base_ready vs srcs bi os" and mem: "layer_clear N W"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (one_price vs srcs bi os bo)"
  shows "wone_level TYPE('l) join_graph vs (length vs) (length srcs) bi (cp_children_of srcs)
      (given_level os bo) W \<le> SPECT (emb (layer_done N srcs (level_result vs srcs bi os bo))
        (lift_acost (one_price vs srcs bi os bo *m Kone_level)))"
proof -
  note R = ready_facts[OF ready]
  note base = base_bound[OF R(1,2) src R(3) mem fit word_limit_le[OF le_add1 room]]
  note up = ascend_bound[OF R(1,2) src R(4) first R(5) _ fit ascend_room[OF word_limit_le[OF le_add2 room]]]
  show ?thesis unfolding wone_level_def prod.case
    apply (rule spec_bindK[OF spec_weaken[OF base costmult_mono_right[OF one_level_parts(1)]]])
    subgoal premises hx for x
    proof -
      obtain os' u y where x: "x=(os',u,y)" by (cases x)
      have out: "os'=wbout_rows os" "u=flat_domain (active_band vs os)"
        "layer_done N srcs (base_answer vs srcs os bi) y" using hx unfolding x base_done_def prod.case by blast+
      show ?thesis unfolding x out(1,2) prod.case
        by (rule spec_weaken[OF up[OF out(3)] costmult_mono_right[OF one_level_parts(2)]])
    qed
    done
qed

lemmas wone_level_llvm =
  llvm_costed_refinement[OF wone_level_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] one_level_bound]

end
end
