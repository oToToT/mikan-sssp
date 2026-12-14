section \<open>Preserving the source table for the next merge\<close>
theory Keep_Join_W
  imports Drop_Join_W
begin

text \<open>Each merge consumes its restricted rows. All original source
  arrays remain available when the two peels use the same children.\<close>

type_synonym wlayer_ws = "bool list \<times> nat list \<times> nat list option list \<times> int list"
type_synonym wlayer_done = "cp_children \<times> bool \<times> int list \<times> wlayer_ws"
type_synonym wlayer_rows = "cp_children \<times> nat list \<times> wtarget_rows"
abbreviation "wlayer_ws_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a cpint_assn TY"
abbreviation "wlayer_done_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a wlayer_ws_assn TY"
abbreviation "wlayer_rows_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a wtarget_assn TY"

definition wkeep_join :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wlayer_rows \<Rightarrow> wlayer_ws \<Rightarrow> (wlayer_done,ecost) nrest" where
  "wkeep_join TY gr vs n ns nt b rows W = (case rows of (cs,ids,tg) \<Rightarrow> case W of (mb,ix,mm,sq) \<Rightarrow> doN {
     (cs,ks,mm,sq) \<leftarrow> wmany TY ns nt (cs,ids,tg,mm,sq);
     (ok,l,mb,ix) \<leftarrow> wdrop_join TY gr vs n nt b ks mb ix;
     RETURN (cs,ok,l,mb,ix,mm,sq) })"

sepref_register "wkeep_join TYPE('l::len2)"

sepref_def wkeep_join_impl is "uncurry7 (PR_CONST (wkeep_join TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (wlayer_rows_assn TYPE('l))\<^sup>d *\<^sub>a (wlayer_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wlayer_done_assn TYPE('l)"
  unfolding PR_CONST_def wkeep_join_def by sepref_solver

definition Kkeep_join :: "(char list,nat) acost" where "Kkeep_join = Kwmany + Kdrop_join"
lemma keep_join_parts: "Kwmany \<le> Kkeep_join" "Kdrop_join \<le> Kkeep_join"
  unfolding Kkeep_join_def by (rule acost_le_add_nat, rule acost_le_add_left)
lemma wfR2_Kkeep_join: "wfR2 Kkeep_join"
  by (simp add: Kkeep_join_def wfR2_Kwmany wfR2_Kdrop_join)

abbreviation "layer_data N sq \<equiv> (empty_bits N,empty_indices N,wmarked (replicate N []),sq)"
definition layer_clear :: "nat \<Rightarrow> wlayer_ws \<Rightarrow> bool" where
  "layer_clear N W \<longleftrightarrow> (\<exists>sq. length sq=N \<and> W=layer_data N sq)"

definition layer_done where
  "layer_done N srcs res z \<longleftrightarrow> (case z of (cs,ok,l,W) \<Rightarrow>
    cs = cp_children_of srcs \<and> mround_result (ok,l)=res \<and> layer_clear N W)"

abbreviation "layer_rows srcs ts \<equiv> (cp_children_of srcs,map fst ts,wtarget_rows ts)"
abbreviation "restrictions srcs ts \<equiv> map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) ts"
abbreviation "source_items srcs \<equiv> sum_list (map (length \<circ> fst) srcs)"
abbreviation "target_items ts \<equiv> sum_list (map (length \<circ> snd) ts)"

definition target_ok where
  "target_ok srcs vs t \<longleftrightarrow> fst t < length srcs \<and> distinct (snd t) \<and>
    set (snd t) \<subseteq> set (fst (srcs ! fst t)) \<and> set (snd t) \<subseteq> set vs"

context signed_rows
begin

definition source_ok where
  "source_ok z \<longleftrightarrow> src_ok N z \<and> valid_region E c (set (fst z)) (fst z) (snd z)"

lemma source_of_labels:
  assumes valid: "valid_region E c (set vs) vs ys" and dom: "set vs \<subseteq> {..<N}"
  shows "source_ok (vs,ys)"
  using valid dom unfolding source_ok_def src_ok_def valid_region_def by (auto simp: in_set_conv_nth)

lemma valid_restrictions:
  assumes src: "\<forall>z\<in>set srcs. source_ok z" and tg: "\<forall>t\<in>set ts. target_ok srcs vs t"
  shows "\<forall>z\<in>set (restrictions srcs ts). valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
proof
  fix z assume "z \<in> set (restrictions srcs ts)"
  then obtain t where t: "t \<in> set ts" and z: "z = restrict_to (srcs ! fst t) (snd t)" by auto
  obtain us ys where us: "srcs!fst t = (us,ys)" by (cases "srcs!fst t")
  have i: "fst t < length srcs" and ws: "distinct (snd t)" "set (snd t) \<subseteq> set us" "set (snd t) \<subseteq> set vs"
    using bspec[OF tg t] unfolding target_ok_def us by auto
  have v: "valid_region E c (set us) us ys"
    using bspec[OF src nth_mem[OF i]] by (simp add: us source_ok_def)
  have j: "fst z = snd t" by (simp add: z restrict_to_def)
  show "valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
    unfolding j unfolding z us by (intro conjI restrict_valid[OF v ws(1,2) lower] ws(3))
qed

abbreviation "target_work ts \<equiv> sum_list (map (\<lambda>t. row_size (snd t)) ts)"
abbreviation "layer_units vs srcs ts b \<equiv>
  Suc b * (row_size vs + target_work ts) + source_items srcs + length srcs + length ts + 1"
abbreviation "layer_price vs srcs ts b \<equiv> 220 * layer_units vs srcs ts b"

lemma layer_price_bound:
  shows "15*(source_items srcs + target_items ts + length srcs + length ts + 1) +
      (join_limit vs (restrictions srcs ts) b + (2*length ts+1+0) + 0) \<le> layer_price vs srcs ts b"
proof -
  have a: "kid_work (restrictions srcs ts) = target_work ts"
    by (simp add: kid_work_def restrict_to_def comp_def)
  have b: "target_items ts \<le> target_work ts" by (rule sum_list_mono) simp
  have p: "length vs + target_items ts \<le> Suc b * (row_size vs + target_work ts)"
    by (subst mult_Suc, rule le_add1[THEN order_trans[rotated]]) (intro add_mono b le_add1)
  have calc: "15*(s+t+i+j+1)+(180*p+4*x+j+4+(2*j+1+0)+0) \<le> 220*(p+s+i+j+1)"
    if "x+t \<le> p" for s t i j x p :: nat using that by (simp only: distrib_left; linarith)
  show ?thesis unfolding a length_map by (rule calc[OF p])
qed

theorem keep_join_bound:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and src: "\<forall>z\<in>set srcs. source_ok z" and tg: "\<forall>t\<in>set ts. target_ok srcs vs t"
    and W: "layer_clear N W"
    and fit: "length to \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (layer_price vs srcs ts b)"
  shows "wkeep_join TYPE('l) join_graph vs (length vs) (length srcs) (length ts) b
       (layer_rows srcs ts) W \<le> SPECT
    (emb (layer_done N srcs (combine vs (restrictions srcs ts) b))
       (lift_acost (layer_price vs srcs ts b *m Kkeep_join)))"
proof -
  obtain sq where sq: "length sq=N" "W=layer_data N sq" using W unfolding layer_clear_def by blast
  have s: "\<forall>z\<in>set srcs. src_ok N z" using src unfolding source_ok_def by blast
  have t: "\<forall>t\<in>set ts. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    using tg unfolding target_ok_def by blast
  let ?M = "max_snat LENGTH('l)"
  let ?ks = "restrictions srcs ts"
  have n: "length srcs < ?M" "2*length ts+1 < ?M" "2*N+1 < ?M" "2 < ?M" "N < ?M" "length ?ks < ?M"
    using room fit(2) unfolding length_map distrib_left by linarith+
  have up: "join_limit vs ?ks b \<le> layer_price vs srcs ts b"
    by (rule order_trans[OF _ layer_price_bound], arith)
  have budget: "word_limit B (join_limit vs ?ks b)"
    by (rule order_trans[OF _ room], intro add_mono mult_le_mono order_refl up)
  note many = spec_weaken[OF wmany_bound[OF s t sq(1) refl n(1) refl n(2-4)] costmult_mono_right[OF keep_join_parts(1)]]
  note drop = spec_weaken[OF drop_join_bound[OF vs valid_restrictions[OF src tg] n(5) fit n(6) budget,
     unfolded length_map] costmult_mono_right[OF keep_join_parts(2)]]
  show ?thesis unfolding wkeep_join_def sq(2) prod.case
    apply (rule spec_moreK[OF _ layer_price_bound[unfolded length_map]])
    apply (rule spec_bindK[OF many], elim exE conjE, rotate_tac, erule ssubst, simp only: prod.case)
    apply (rule spec_bindK[OF drop])
    apply (simp only: split_paired_all join_stage_def prod.case)
    by (rule spec_retK) (unfold layer_done_def layer_clear_def prod.case, blast)
qed

lemmas wkeep_join_llvm =
  llvm_costed_refinement[OF wkeep_join_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] keep_join_bound]

end
end
