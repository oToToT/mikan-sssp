section \<open>Constructing the target table from the residual node\<close>
theory Batch_Table_W
  imports Batch_Choose_W
begin

type_synonym candidate_row = "nat list \<times> nat list \<times> nat"
type_synonym wrows = "(nat list \<times> nat) option list \<times> (nat \<times> nat list) option list"
type_synonym wtable_state = "wrows \<times> wselection"
abbreviation "wrows_assn TY \<equiv> eoarray_assn (vs_assn TY \<times>\<^sub>a snat_assn' TY)
  \<times>\<^sub>a eoarray_assn (snat_assn' TY \<times>\<^sub>a vs_assn TY)"
abbreviation "wtable_state_assn TY \<equiv> wrows_assn TY \<times>\<^sub>a wselection_assn TY"

definition wtable_body :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    wtable_state \<Rightarrow> (wtable_state,ecost) nrest" where
  "wtable_body TY mass M fuel i s = (case s of ((ks,os),y) \<Rightarrow> doN {
    ASSERT (i+i < max_snat LENGTH('l));
    j \<leftarrow> SPECc2 ''add'' (+) i i;
    ((vs,e),ks) \<leftarrow> mop_oarray_extract ks i;
    ((tag,xs),os) \<leftarrow> mop_oarray_extract os j;
    z \<leftarrow> wselect_pair TY mass M fuel xs vs y;
    ks \<leftarrow> mop_oarray_upd ks i (vs,e);
    os \<leftarrow> mop_oarray_upd os j (tag,xs);
    RETURN ((ks,os),z) })"

definition wtable :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wrows
    \<Rightarrow> (wtable_state,ecost) nrest" where
  "wtable TY mass M fuel n rows = doN {
    table \<leftarrow> mop_oarray_new n;
    wfor TY 0 n (wtable_body TY mass M fuel) (rows,0,0,table) }"

sepref_register "wtable_body TYPE('l::len2)" "wtable TYPE('l::len2)"

sepref_def wtable_body_impl is "uncurry4 (PR_CONST (wtable_body TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wtable_state_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wtable_state_assn TYPE('l)"
  unfolding PR_CONST_def wtable_body_def by sepref_solver

sepref_def wtable_impl is "uncurry4 (PR_CONST (wtable TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wrows_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wtable_state_assn TYPE('l)"
  unfolding PR_CONST_def wtable_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

abbreviation "exact_part (rs::candidate_row list) \<equiv> map fst rs"
abbreviation "pad_part (rs::candidate_row list) \<equiv> map (fst \<circ> snd) rs"

definition rows_match :: "candidate_row list \<Rightarrow> wrows \<Rightarrow> bool" where
  "rows_match rs rows \<longleftrightarrow> length rs \<le> length (fst rows) \<and>
    (\<forall>i<length rs. 2*i < length (snd rows) \<and> fst rows!i = Some (snd (rs!i)) \<and>
      (\<exists>tag. snd rows!(2*i) = Some (tag,fst (rs!i))))"

context band_ram
begin

definition valid_rows where
  "valid_rows rs \<longleftrightarrow> (\<forall>vs\<in>set (exact_part rs) \<union> set (pad_part rs). distinct vs \<and> set vs \<subseteq> V)"

abbreviation "chosen_lists M fuel rs \<equiv>
  concat (map (\<lambda>row. selected_row M fuel (fst row) (fst (snd row))) rs)"

lemma selected_limits:
  "length (chosen_lists M fuel rs) \<le> length rs"
  "row_volume (chosen_lists M fuel rs) \<le> row_volume (exact_part rs)"
  "set (chosen_lists M fuel rs) \<subseteq> set (exact_part rs)"
  by (induction rs) (auto split: if_splits)

end

context band_ram
begin

lemma row_body:
  assumes xs: "distinct xs" "set xs \<subseteq> V" and vs: "distinct vs" "set vs \<subseteq> V"
    and m: "length mass = N" and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and fuel: "0 < fuel" and room: "length ts < n" "n < max_snat LENGTH('l)"
    and total: "row_volume ts + G.vol (set xs) \<le> B"
    and item: "i < length ks" "ks!i = Some (vs,e)" "2*i < length os" "os!(2*i) = Some (tag,xs)"
    and off: "2*i < max_snat LENGTH('l)"
  shows "wtable_body TYPE('l) mass M fuel i ((ks,os),selection n ts) \<le>
    SPECT (emb (\<lambda>x. x = ((ks,os),selection n (ts @ selected_row M fuel xs vs)))
      (lift_acost ((select_price xs vs + 5) *m Kchoose)))"
proof -
  have k: "ks!i \<noteq> None" and o1: "os!(2*i) \<noteq> None" using item by simp_all
  note a = extract_K[OF item(1) k choose_ops(4), unfolded item(2) option.sel]
  note b = extract_K[OF item(3) o1 choose_ops(4), unfolded item(4) option.sel]
  have kslot: "i < length (ks[i:=None])" "(ks[i:=None])!i = None" using item(1) by simp_all
  have oslot: "2*i < length (os[2*i:=None])" "(os[2*i:=None])!(2*i) = None" using item(3) by simp_all
  have kid: "ks[i:=None,i:=Some (vs,e)] = ks" by (simp only: item(2)[symmetric] list_update_overwrite list_update_id)
  have outer: "os[2*i:=None,2*i:=Some (tag,xs)] = os" by (simp only: item(4)[symmetric] list_update_overwrite list_update_id)
  have off': "i+i < max_snat LENGTH('l)" using off by simp
  note call = select_bound[where M=M, OF xs vs m C fit fuel room total]
  have eq: "select_price xs vs+5 = 1+(1+(1+(select_price xs vs+(1+(1+0)))))" by arith
  show ?thesis unfolding wtable_body_def prod.case eq
    apply (rule spec_assertK[OF off'])
    apply (rule spec_bindK[OF specc2_K[OF choose_ops(1)]], hypsubst)
    apply (simp only: mult_2[symmetric])
    apply (rule spec_bindK[OF a], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF b], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF call], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF kslot choose_ops(3)]], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF oslot choose_ops(3)]], hypsubst)
    by (rule spec_retK, simp only: kid outer)
qed

end

context band_ram
begin

abbreviation "stage_selection M fuel rs i \<equiv> selection (length rs) (chosen_lists M fuel (take i rs))"
abbreviation "row_price r0 \<equiv> select_price (fst r0) (fst (snd r0)) + 5"

lemma row_iteration:
  assumes i: "i < length rs" and rows: "rows_match rs rows" and ok: "valid_rows rs"
    and m: "length mass = N" and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and fuel: "0 < fuel" and room: "2 * length rs < max_snat LENGTH('l)"
    and total: "row_volume (exact_part rs) \<le> B"
  shows "wtable_body TYPE('l) mass M fuel i (rows,stage_selection M fuel rs i) \<le>
    SPECT (emb (\<lambda>x. x = (rows,stage_selection M fuel rs (Suc i)))
      (lift_acost (row_price (rs!i) *m Kchoose)))"
proof -
  let ?ts = "chosen_lists M fuel (take i rs)"
  obtain ks os where row: "rows = (ks,os)" by (cases rows)
  obtain xs vs e where z: "rs!i = (xs,vs,e)" by (cases "rs!i")
  have len: "length rs \<le> length ks" using rows unfolding rows_match_def row fst_conv by blast
  note ix = less_le_trans[OF i len]
  obtain tag where item: "i < length ks" "ks!i = Some (vs,e)" "2*i < length os" "os!(2*i) = Some (tag,xs)"
    using rows ix i unfolding rows_match_def row fst_conv snd_conv by (auto simp: z)
  have x: "xs \<in> set (exact_part rs)" and v: "vs \<in> set (pad_part rs)"
    using nth_mem[OF i] unfolding z set_map by (force simp: image_iff)+
  have data: "distinct xs" "set xs \<subseteq> V" "distinct vs" "set vs \<subseteq> V"
    using x v ok unfolding valid_rows_def by blast+
  have l: "length ?ts < length rs" using selected_limits(1)[of M fuel "take i rs"] i by simp
  have fit': "length rs < max_snat LENGTH('l)" "2*i < max_snat LENGTH('l)" using room i by arith+
  have sum: "row_volume ?ts + G.vol (set xs) \<le> B"
  proof -
    have bound: "row_volume (exact_part (take i rs)) + G.vol (set xs) \<le> row_volume (exact_part rs)"
    proof -
      have eq: "row_volume (exact_part rs) = row_volume (exact_part (take i rs @ rs!i # drop (Suc i) rs))"
        by (rule arg_cong[where f="\<lambda>ys. row_volume (exact_part ys)"], rule id_take_nth_drop[OF i])
      show ?thesis by (subst eq) (simp add: z)
    qed
    show ?thesis by (rule order_trans[OF add_le_mono1[OF selected_limits(2)] order_trans[OF bound total]])
  qed
  note step = row_body[where M=M, OF data m C fit fuel l fit'(1) sum item fit'(2)]
  show ?thesis unfolding take_Suc_conv_app_nth[OF i] row z map_append concat_append list.map concat.simps
    fst_conv snd_conv append_Nil2 by (rule step[unfolded map_append])
qed

end

context band_ram
begin

abbreviation "table_limit rs \<equiv> length rs + 1 + (sum_list (map (\<lambda>r0. row_price r0+1) rs) + 1)"

theorem table_bound:
  assumes rows: "rows_match rs rows" and ok: "valid_rows rs"
    and m: "length mass = N" and C: "bconst B" and fit: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and fuel: "0 < fuel" and room: "2 * length rs < max_snat LENGTH('l)"
    and total: "row_volume (exact_part rs) \<le> B"
  shows "wtable TYPE('l) mass M fuel (length rs) rows \<le>
    SPECT (emb (\<lambda>x. x = (rows,selection (length rs) (chosen_lists M fuel rs))) (lift_acost (table_limit rs *m Kchoose)))"
proof -
  let ?n = "length rs"
  let ?I = "\<lambda>i x. x = (rows,stage_selection M fuel rs i)"
  let ?rate = "\<lambda>i. row_price (rs!i)"
  have n: "?n < max_snat LENGTH('l)" using room by arith
  have loop: "wfor TYPE('l) 0 ?n (wtable_body TYPE('l) mass M fuel) (rows,0,0,replicate ?n None) \<le>
    SPECT (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>i. ?rate i+1) [0..<?n]) + 1) *m Kchoose)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. ?rate i *m Kchoose"])
    show "?I 0 (rows,0,0,replicate ?n None)" by simp
    show "wfR2 (?rate i *m Kchoose)" for i by (rule wfR2_costmult[OF wfR2_Kchoose])
    show "?rate i *m Kchoose + for_it_cost \<le> (?rate i+1) *m Kchoose" for i
      by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one choose_ops(6))
    show "for_exit_cost \<le> Kchoose" by (rule choose_ops(7))
  next
    fix i s assume "0 \<le> i" and i: "i < ?n" and s: "?I i s"
    show "wtable_body TYPE('l) mass M fuel i s \<le>
      SPECT (emb (?I (Suc i)) (lift_acost (?rate i *m Kchoose)))"
      unfolding s by (rule row_iteration[OF i rows ok m C fit fuel room total])
  qed
  have alloc: "mop_oarray_new ?n \<le> SPECT
     (emb (\<lambda>rs. rs = replicate ?n (None :: (nat list \<times> nat) option)) (lift_acost ((?n+1) *m Kchoose)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF choose_ops(5)]])
  have eq: "map (\<lambda>i. ?rate i+1) [0..<?n] = map (\<lambda>r0. row_price r0+1) rs"
    by (subst map_map[symmetric, where g="(!) rs" and f="\<lambda>r0. row_price r0+1", unfolded comp_def]) (simp only: map_nth)
  have full: "take ?n rs = rs" by simp
  show ?thesis unfolding wtable_def
    by (rule spec_bindK[OF alloc], hypsubst, rule loop[unfolded full eq])
qed

lemmas wtable_llvm =
  llvm_costed_refinement[OF wtable_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] table_bound]

end

abbreviation "pair_fields (rs::candidate_row list) \<equiv> map (\<lambda>r0. (set (fst (snd r0)),snd (snd r0))) rs"

context band_ram
begin

lemma chosen_sets:
  "map set (chosen_lists M (2^t) rs) = batch_targets G.vol M t (map set (exact_part rs)) (pair_fields rs)"
proof (induction rs)
  case Nil then show ?case by simp
next
  case (Cons r0 rs)
  obtain xs vs e where "r0 = (xs,vs,e)" by (cases r0)
  then show ?case using Cons.IH by (simp add: Let_def split: if_splits)
qed

lemma chosen_table:
  assumes rows: "valid_rows rs"
  shows "exact_table (map set (chosen_lists M fuel rs)) (exact_cells (length rs) (chosen_lists M fuel rs))"
proof -
  let ?ts = "chosen_lists M fuel rs"
  have d: "distinct (?ts!i)" if i: "i < length ?ts" for i
    using rows nth_mem[OF i] selected_limits(3)[of M fuel rs] unfolding valid_rows_def by blast
  have slot: "exact_cells (length rs) ?ts ! i = Some (?ts!i,length (?ts!i))" if "i < length ?ts" for i
    using that by (simp add: nth_append)
  show ?thesis unfolding exact_table_def length_map
    apply (intro conjI allI impI)
    subgoal by simp
    subgoal for i by (rule exI[of _ "?ts!i"]) (simp add: slot d)
    done
qed

end
end
