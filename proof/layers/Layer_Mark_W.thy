section \<open>Collecting the vertices of the next band\<close>
theory Layer_Mark_W
  imports Layer_Rows
begin

hide_const (open) Correctness.cost

subsection \<open>Marking the free outer targets\<close>

text \<open>The outer target table owns a flat vertex array in each occupied
  slot. The tag zero selects the targets of the inner merge. Tags \<open>Suc i\<close>
  designate targets already assigned a source, whose vertex arrays can
  be left untouched. Each slot is restored after use.\<close>

type_synonym wbout_entry = "nat \<times> nat \<times> nat list"
type_synonym wbout_table = "wbout_entry option list"
type_synonym wbmark_state = "wbout_table \<times> bool list"

definition wbout_tag :: "nat option \<Rightarrow> nat" where
  "wbout_tag a = (case a of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j)"

lemma wbout_tag_zero [simp]: "wbout_tag a = 0 \<longleftrightarrow> a = None"
  by (cases a) (simp_all add: wbout_tag_def)

lemma wbout_tag_some [simp]: "wbout_tag (Some j) = Suc j"
  by (simp add: wbout_tag_def)

lemma wbout_tag_fit:
  assumes B: "n < U" and I: "\<And>j. tag = Some j \<Longrightarrow> j < n"
  shows "wbout_tag tag < U"
proof (cases tag)
  case None then show ?thesis using B by (simp add: wbout_tag_def; linarith)
next
  case (Some j)
  then show ?thesis using I[OF Some] B by simp
qed

definition wbout_of :: "nat option \<times> nat list \<Rightarrow> wbout_entry" where
  "wbout_of z = (wbout_tag (fst z), length (snd z), snd z)"

abbreviation "wbout_rows outs \<equiv> map (Some \<circ> wbout_of) outs"
abbreviation "wbout_entry_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a array_assn (snat_assn' TY)"
abbreviation "wbout_assn TY \<equiv> eoarray_assn (wbout_entry_assn TY)"
abbreviation "wbmark_assn TY \<equiv> wbout_assn TY \<times>\<^sub>a array_assn bool1_assn"

definition wbmark_step :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wbmark_state
    \<Rightarrow> (wbmark_state, ecost) nrest" where
  "wbmark_step TY x i s = (case s of (rows, mb) \<Rightarrow> doN {
     (ent, rows) \<leftarrow> mop_oarray_extract rows i;
     (case ent of (tag, nv, vs) \<Rightarrow> doN {
       free \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 0;
       mb \<leftarrow> MIf free (wmp_mark TY vs nv x mb) (RETURN mb);
       rows \<leftarrow> mop_oarray_upd rows i (tag, nv, vs);
       RETURN (rows, mb) }) })"

definition wbmark_none :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wbout_table
    \<Rightarrow> bool list \<Rightarrow> (wbmark_state, ecost) nrest" where
  "wbmark_none TY x n rows mb = wfor TY 0 n (wbmark_step TY x) (rows, mb)"

sepref_register "wbmark_step TYPE('l::len2)" "wbmark_none TYPE('l::len2)"

sepref_def wbmark_step_impl is "uncurry2 (PR_CONST (wbmark_step TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k
       *\<^sub>a (wbmark_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbmark_assn TYPE('l)"
  unfolding PR_CONST_def wbmark_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbmark_none_impl is "uncurry3 (PR_CONST (wbmark_none TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k
       *\<^sub>a (wbout_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wbmark_assn TYPE('l)"
  unfolding PR_CONST_def wbmark_none_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbmark :: "(char list, nat) acost" where
  "Kbmark = (blk_mp_mark + for_it_cost) + (for_exit_cost + (mop_array_nth_cost +
      (mop_array_upd_cost + (cost ''icmp_eq'' 1 + (cost ''if'' 1 + for_it_cost)))))"

lemma Kbmark_parts:
  "blk_mp_mark + for_it_cost \<le> Kbmark" "for_exit_cost \<le> Kbmark"
  "mop_array_nth_cost \<le> Kbmark" "mop_array_upd_cost \<le> Kbmark"
  "cost ''icmp_eq'' 1 \<le> Kbmark" "cost ''if'' 1 \<le> Kbmark" "for_it_cost \<le> Kbmark"
  unfolding Kbmark_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbmark: "wfR2 Kbmark"
  unfolding Kbmark_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_mp_mark)

lemma Kbmark_mark_budget: "blk_mp_mark + for_it_cost \<le> 2 *m Kbmark" "for_exit_cost \<le> 1 *m Kbmark"
  by (rule le_nK[OF Kbmark_parts(1)], simp) (simp only: costmult_one Kbmark_parts(2))

lemma Kbmark_loop: "a *m Kbmark + for_it_cost \<le> (a + 1) *m Kbmark"
  unfolding costmult_add_left costmult_one by (intro acost_add_mono_nat acost_le_refl Kbmark_parts)

lemma wbmark_step_spec:
  assumes i: "i < length outs"
    and f: "fst (outs ! i) = None \<Longrightarrow> length (snd (outs ! i)) < max_snat LENGTH('l::len2)"
    and V: "fst (outs ! i) = None \<Longrightarrow> \<forall>v\<in>set (snd (outs ! i)). v < length mb"
  shows "wbmark_step TYPE('l) x i (wbout_rows outs, mb) \<le> SPECT
    (emb (\<lambda>r. r = (wbout_rows outs, if fst (outs ! i) = None
      then fold (\<lambda>v a. a[v := x]) (snd (outs ! i)) mb else mb))
      (lift_acost ((2 * length (snd (outs ! i)) + 5) *m Kbmark)))"
proof -
  let ?z = "outs ! i"
  let ?tag = "wbout_tag (fst ?z)"
  let ?vs = "snd ?z"
  let ?n = "length ?vs"
  let ?ent = "(?tag, ?n, ?vs)"
  let ?rs = "wbout_rows outs"
  let ?out = "if fst ?z = None then fold (\<lambda>v a. a[v := x]) ?vs mb else mb"
  have I: "i < length ?rs" "?rs ! i \<noteq> None" using i by simp_all
  have E: "?rs ! i = Some ?ent" using i by (simp add: wbout_of_def)
  have X: "mop_oarray_extract ?rs i \<le> SPECT
    (emb (\<lambda>r. r = (?ent, ?rs[i := None])) (lift_acost (1 *m Kbmark)))"
    using extract_K[OF I Kbmark_parts(3)] by (simp only: E option.sel)
  have R: "(?rs[i := None])[i := Some ?ent] = ?rs"
    unfolding list_update_overwrite E[symmetric] by (rule list_update_id)
  have U: "mop_oarray_upd (?rs[i := None]) i ?ent \<le> SPECT
    (emb (\<lambda>r. r = ?rs) (lift_acost (1 *m Kbmark)))"
    using upd_K[where xs="?rs[i := None]" and i=i, OF _ _ Kbmark_parts(4), of ?ent] I(1) R by simp
  have M: "MIf (?tag = 0) (wmp_mark TYPE('l) ?vs ?n x mb) (RETURN mb) \<le> SPECT
     (emb (\<lambda>r. r = ?out) (lift_acost (((2 * ?n + 1) + 1) *m Kbmark)))"
  proof (rule mif_K[OF _ _ Kbmark_parts(6)])
    assume Z: "?tag = 0"
    have T: "fst ?z = None" using Z by simp
    show "wmp_mark TYPE('l) ?vs ?n x mb \<le> SPECT
       (emb (\<lambda>r. r = ?out) (lift_acost ((2 * ?n + 1) *m Kbmark)))"
      using wmp_mark_simr[OF refl f[OF T] V[OF T] Kbmark_mark_budget, of x]
      by (simp only: simr_def tick_simps T if_True simp_thms)
  next
    assume Z: "\<not> (?tag = 0)"
    have T: "fst ?z \<noteq> None" using Z by simp
    show "RETURN mb \<le> SPECT (emb (\<lambda>r. r = ?out) (lift_acost ((2 * ?n + 1) *m Kbmark)))"
      by (rule spec_retK) (simp only: T if_False)
  qed
  show ?thesis unfolding wbmark_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF specc2_K[OF Kbmark_parts(5)]], hypsubst)
     apply (rule spec_bindK[OF M], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by presburger
qed

definition Kbmark_total :: "(char list, nat) acost" where "Kbmark_total = 6 *m Kbmark"

lemma wfR2_Kbmark_total: "wfR2 Kbmark_total"
  unfolding Kbmark_total_def by (rule wfR2_costmult[OF wfR2_Kbmark])

lemma wbmark_none_len:
  "length (mark_none x outs mb) = length mb"
  unfolding mark_none_def
  by (induction outs arbitrary: mb) (simp_all add: wmp_fold_set_len)

lemma wbmark_none_snoc:
  "mark_none x (outs @ [z]) mb =
     (if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) (mark_none x outs mb)
      else mark_none x outs mb)"
  by (simp add: mark_none_def)

lemma wbmark_none_spec:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
    and f: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> length (snd z) < max_snat LENGTH('l)"
    and V: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> \<forall>v\<in>set (snd z). v < length mb"
  shows "wbmark_none TYPE('l) x n (wbout_rows outs) mb \<le> SPECT
    (emb (\<lambda>r. r = (wbout_rows outs, mark_none x outs mb))
      (lift_acost ((2 * sum_list (map (length \<circ> snd) outs) + 6 * length outs + 1) *m Kbmark)))"
proof -
  let ?A = "\<lambda>i. mark_none x (take i outs) mb"
  let ?I = "\<lambda>i r. r = (wbout_rows outs, ?A i)"
  let ?len = "\<lambda>i. length (snd (outs ! i))"
  have W: "wfor TYPE('l) 0 n (wbmark_step TYPE('l) x) (wbout_rows outs, mb) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>i. 2 * ?len i + 6) [0..<n]) + 1) *m Kbmark)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>i. (2 * ?len i + 5) *m Kbmark"])
    show "?I 0 (wbout_rows outs, mb)" by (simp add: mark_none_def)
    show "wfR2 ((2 * ?len i + 5) *m Kbmark)" for i by (rule wfR2_costmult[OF wfR2_Kbmark])
    show "(2 * ?len i + 5) *m Kbmark + for_it_cost \<le> (2 * ?len i + 6) *m Kbmark" for i
      using Kbmark_loop[of "2 * ?len i + 5"] by (simp add: add_ac)
    show "for_exit_cost \<le> Kbmark" by (rule Kbmark_parts(2))
  next
    fix i r assume i: "0 \<le> i" "i < n" and R: "?I i r"
    have j: "i < length outs" using i(2) n(1) by simp
    have V': "fst (outs ! i) = None \<Longrightarrow> \<forall>v\<in>set (snd (outs ! i)). v < length (?A i)"
      unfolding wbmark_none_len by (rule V[OF nth_mem[OF j]])
    have N: "?A (Suc i) = (if fst (outs ! i) = None then fold (\<lambda>v a. a[v := x]) (snd (outs ! i)) (?A i) else ?A i)"
      unfolding take_Suc_conv_app_nth[OF j] by (rule wbmark_none_snoc)
    show "wbmark_step TYPE('l) x i r \<le> SPECT (emb (?I (Suc i)) (lift_acost ((2 * ?len i + 5) *m Kbmark)))"
      unfolding R N by (rule wbmark_step_spec[OF j]) (assumption | rule f[OF nth_mem[OF j]] V')+
  qed
  have M: "map (\<lambda>i. 2 * ?len i + 6) [0..<n] = map (\<lambda>z. 2 * length (snd z) + 6) outs"
    using n by (intro nth_equalityI) simp_all
  have L: "sum_list (map (\<lambda>z. 2 * length (snd z) + 6) outs) =
      2 * sum_list (map (length \<circ> snd) outs) + 6 * length outs"
    by (simp add: sum_list_addf sum_list_const_mult sum_list_triv comp_def)
  have E: "sum_list (map (\<lambda>i. 2 * ?len i + 6) [0..<n]) =
      2 * sum_list (map (length \<circ> snd) outs) + 6 * length outs"
    using arg_cong[OF M, of sum_list] L by (rule trans)
  show ?thesis unfolding wbmark_none_def n(1)
    using W[unfolded n(1)] by (simp only: E[unfolded n(1)] take_all[OF order_refl])
qed

lemma wbmark_none_simr:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
    and f: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> length (snd z) < max_snat LENGTH('l)"
    and V: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> \<forall>v\<in>set (snd z). v < length mb"
  shows "simr (\<lambda>r a. r = (wbout_rows outs, a)) Kbmark_total (tmark_none x outs mb)
      (wbmark_none TYPE('l) x n (wbout_rows outs) mb)"
  unfolding simr_def tmark_none_eq tick_simps Kbmark_total_def costmult_assoc
  apply (rule spec_moreK)
   apply (rule wbmark_none_spec[OF n])
    apply (erule (1) f)
   apply (erule (1) V)
  by presburger

lemma wbmark_none_restore:
  assumes V: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "mark_none False outs (mark_none True outs (replicate N False)) = replicate N False"
proof -
  have A: "\<forall>v<N. \<not> replicate N False ! v" by simp
  note B = mark_none_true[OF length_replicate A V]
  show ?thesis by (rule mark_none_false[OF B V])
qed

end
