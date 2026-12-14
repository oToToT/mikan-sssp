section \<open>Allocating and consuming rows for each layer\<close>
theory Route_Layer_W
  imports Prepare_Layer_W Sized_Combine_W
begin

hide_const (open) Correctness.cost

definition wbi_free_outer_at :: "nat \<Rightarrow> wbout_table \<times> nat \<Rightarrow> (wbout_table \<times> nat,ecost) nrest" where
  "wbi_free_outer_at i x = (case x of (rows,dummy) \<Rightarrow> doN {
     ((_,_,vs), rows) \<leftarrow> mop_oarray_extract rows i;
     mop_free vs;
     RETURN (rows,dummy) })"

definition wbi_free_outer :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wbout_table \<Rightarrow> (unit,ecost) nrest" where
  "wbi_free_outer TY n rows = doN {
     (rows,dummy) \<leftarrow> wfor TY 0 n wbi_free_outer_at (rows,0);
     mop_oarray_free rows }"

sepref_register wbi_free_outer_at "wbi_free_outer TYPE('l::len2)"

sepref_def wbi_free_outer_at_impl is "uncurry wbi_free_outer_at"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbout_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbout_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding wbi_free_outer_at_def by sepref

sepref_def wbi_free_outer_impl is "uncurry (PR_CONST (wbi_free_outer TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbout_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wbi_free_outer_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wbi_free_outer_at_spec:
  assumes i: "i < length rows" "rows ! i = Some ent"
  shows "wbi_free_outer_at i (rows,dummy) \<le> SPECT (emb (\<lambda>r. r = (rows[i:=None],dummy))
     (lift_acost mop_array_nth_cost))"
proof -
  obtain a b vs where E: "ent = (a,b,vs)" by (cases ent) auto
  show ?thesis unfolding wbi_free_outer_at_def prod.case
    apply (subst add_0_right[symmetric, of mop_array_nth_cost])
    apply (rule spec_bind[OF cp_extract_spec[OF i]], hypsubst)
    using E by (simp add: mop_free_def ret_spec)
qed

lemma wbi_free_outer_spec:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
  shows "wbi_free_outer TYPE('l) n (wbout_rows outs) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
proof -
  let ?xs = "wbout_rows outs"
  let ?I = "\<lambda>i x. x = (replicate i None @ drop i ?xs,0::nat)"
  let ?K = Kbcfree
  have W: "wfor TYPE('l) 0 n wbi_free_outer_at (?xs,0) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 2::nat) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I 0 (?xs,0)" by simp
    show "wfR2 mop_array_nth_cost" by simp
    have A: "mop_array_nth_cost + for_it_cost \<le> 1 *m ?K + 1 *m ?K"
      unfolding costmult_one by (rule acost_add_mono_nat[OF Kbcfree_parts(1,2)])
    have D: "(1 + 1::nat) = 2" by simp
    have E: "1 *m Kbcfree + 1 *m Kbcfree = 2 *m Kbcfree"
      using costmult_add_left[of 1 1 Kbcfree] unfolding D by (rule sym)
    show "mop_array_nth_cost + for_it_cost \<le> 2 *m ?K"
      using A unfolding E .
    show "for_exit_cost \<le> ?K" by (rule Kbcfree_parts(3))
  next
    fix i x assume i: "0 \<le> i" "i < n" and X: "?I i x"
    have il: "i < length ?xs" using i n by simp
    note E = rnone_step[OF il]
    have ni: "i < length (replicate i None @ drop i ?xs)" using E il by simp
    have some: "(replicate i None @ drop i ?xs) ! i = Some (wbout_of (outs ! i))" using E il by simp
    show "wbi_free_outer_at i x \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      using wbi_free_outer_at_spec[OF ni some, of 0] unfolding X E(3) .
  qed
  have R: "wfor TYPE('l) 0 n wbi_free_outer_at (?xs,0) \<le> SPECT
     (emb (\<lambda>r. r = (replicate n None,0::nat)) (lift_acost ((2*n+1) *m ?K)))"
    using W n(1) by (simp add: sum_list_triv mult.commute)
  have free: "set (replicate n None) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have Z: "mop_oarray_free (replicate n None) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost (0 *m ?K)))" by (rule oarray_free_K[OF free])
  show ?thesis unfolding wbi_free_outer_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF R], hypsubst)
     apply (simp only: prod.case)
     apply (rule Z)
    by simp
qed

subsection \<open>Transferring the outer target records to restriction\<close>

text \<open>The outer pass removes the tags from the owned vertex rows and
  collects their decoded source IDs in a flat array. In each step the
  vertex array is moved into the new table, so no vertex list is copied.
  Zero chooses the appended source; a nonzero tag is decremented.\<close>

type_synonym wbtgo_state = "wbout_table \<times> nat list \<times> wtarget_rows"

abbreviation "wbtgo_assn TY \<equiv> array_assn (snat_assn' TY) \<times>\<^sub>a wtarget_assn TY"
abbreviation "wbtgo_state_assn TY \<equiv> wbout_assn TY \<times>\<^sub>a wbtgo_assn TY"

abbreviation "bout_target m z \<equiv> (case fst z of None \<Rightarrow> m | Some i \<Rightarrow> i, snd z)"

definition wbtgo_decode :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wbtgo_decode TY m tag = doN {
     zero \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 0;
     MIf zero (RETURN m)
       (doN { ASSERT (1 \<le> tag); SPECc2 ''sub'' (-) tag 1 }) }"

definition wbtgo_step :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wbtgo_state
    \<Rightarrow> (wbtgo_state, ecost) nrest" where
  "wbtgo_step TY m i s = (case s of (os, ids, rows) \<Rightarrow> doN {
     (ent, os) \<leftarrow> mop_oarray_extract os i;
     (case ent of (tag, nv, vs) \<Rightarrow> doN {
        id \<leftarrow> wbtgo_decode TY m tag;
        ids \<leftarrow> mop_array_upd ids i id;
        rows \<leftarrow> mop_oarray_upd rows i (nv, vs);
        RETURN (os, ids, rows) }) })"

definition wbtgo :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wbout_table
    \<Rightarrow> (nat list \<times> wtarget_rows, ecost) nrest" where
  "wbtgo TY m n os = doN {
     ids \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     rows \<leftarrow> mop_oarray_new n;
     (os, ids, rows) \<leftarrow> wfor TY 0 n (wbtgo_step TY m) (os, ids, rows);
     mop_oarray_free os;
     RETURN (ids, rows) }"

sepref_register "wbtgo_decode TYPE('l::len2)" "wbtgo_step TYPE('l::len2)" "wbtgo TYPE('l::len2)"

sepref_def wbtgo_decode_impl is "uncurry (PR_CONST (wbtgo_decode TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wbtgo_decode_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbtgo_step_impl is "uncurry2 (PR_CONST (wbtgo_step TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (wbtgo_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbtgo_state_assn TYPE('l)"
  unfolding PR_CONST_def wbtgo_step_def
  by sepref

sepref_def wbtgo_impl is "uncurry2 (PR_CONST (wbtgo TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (wbout_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbtgo_assn TYPE('l)"
  unfolding PR_CONST_def wbtgo_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbtgo :: "(char list, nat) acost" where
  "Kbtgo = cost ''icmp_eq'' 1 + (cost ''sub'' 1 + (cost ''if'' 1 + (mop_array_nth_cost +
      (mop_array_upd_cost + (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))))"

lemma Kbtgo_parts:
  "cost ''icmp_eq'' 1 \<le> Kbtgo" "cost ''sub'' 1 \<le> Kbtgo" "cost ''if'' 1 \<le> Kbtgo"
  "mop_array_nth_cost \<le> Kbtgo" "mop_array_upd_cost \<le> Kbtgo"
  "cost'_narray_new 1 \<le> Kbtgo" "for_it_cost \<le> Kbtgo" "for_exit_cost \<le> Kbtgo"
  unfolding Kbtgo_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbtgo: "wfR2 Kbtgo"
  unfolding Kbtgo_def for_it_cost_def for_exit_cost_def by simp

lemma Kbtgo_loop: "a *m Kbtgo + for_it_cost \<le> (a + 1) *m Kbtgo"
  unfolding costmult_add_left costmult_one by (intro acost_add_mono_nat acost_le_refl Kbtgo_parts)

lemma wbtgo_decode_spec:
  "wbtgo_decode TYPE('l::len2) m (wbout_tag a) \<le> SPECT
     (emb (\<lambda>r. r = (case a of None \<Rightarrow> m | Some i \<Rightarrow> i)) (lift_acost (3 *m Kbtgo)))"
proof -
  let ?T = "wbout_tag a"
  let ?q = "\<lambda>r. r = (case a of None \<Rightarrow> m | Some i \<Rightarrow> i)"
  have M: "MIf (?T = 0) (RETURN m) (doN { ASSERT (1 \<le> ?T); SPECc2 ''sub'' (-) ?T 1 })
     \<le> SPECT (emb ?q (lift_acost ((1 + 1) *m Kbtgo)))"
  proof (rule mif_K[OF _ _ Kbtgo_parts(3)])
    assume Z: "?T = 0"
    have A: "a = None" using Z by simp
    show "RETURN m \<le> SPECT (emb ?q (lift_acost (1 *m Kbtgo)))"
      by (rule spec_retK) (simp only: A option.case)
  next
    assume Z: "\<not> (?T = 0)"
    obtain j where A: "a = Some j" using Z by (cases a) auto
    have P: "1 \<le> ?T" by (simp add: A)
    show "doN { ASSERT (1 \<le> ?T); SPECc2 ''sub'' (-) ?T 1 } \<le> SPECT (emb ?q (lift_acost (1 *m Kbtgo)))"
      apply (rule spec_assertK[OF P])
      apply (rule spec_postK[OF specc2_K[OF Kbtgo_parts(2)]])
      by (simp add: A)
  qed
  show ?thesis unfolding wbtgo_decode_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF Kbtgo_parts(1)]], hypsubst)
     apply (rule M)
    by simp
qed

lemma wbtgo_step_spec:
  assumes i: "i < length os" "os ! i = Some (wbout_of z)"
    and s: "i < length ids" and r: "i < length rows" "rows ! i = None"
  shows "wbtgo_step TYPE('l::len2) m i (os,ids,rows) \<le> SPECT
    (emb (\<lambda>b. b = (os[i := None], ids[i := fst (bout_target m z)],
        rows[i := Some (length (snd z), snd z)])) (lift_acost (6 *m Kbtgo)))"
proof -
  let ?id = "fst (bout_target m z)"
  let ?ent = "(wbout_tag (fst z), length (snd z), snd z)"
  let ?vs = "(length (snd z), snd z)"
  have E: "os ! i = Some ?ent" using i(2) by (simp only: wbout_of_def)
  have X: "mop_oarray_extract os i \<le> SPECT
    (emb (\<lambda>b. b = (?ent, os[i := None])) (lift_acost (1 *m Kbtgo)))"
    using extract_K[OF i(1) _ Kbtgo_parts(4)] by (simp only: E option.distinct option.sel simp_thms)
  have D: "wbtgo_decode TYPE('l) m (wbout_tag (fst z)) \<le> SPECT
    (emb (\<lambda>x. x = ?id) (lift_acost (3 *m Kbtgo)))"
    using wbtgo_decode_spec[of m "fst z"] by (simp only: fst_conv)
  have A: "mop_array_upd ids i ?id \<le> SPECT (emb (\<lambda>x. x = ids[i := ?id]) (lift_acost (1 *m Kbtgo)))"
    by (rule spec_oneK[OF array_upd_spec[OF s] Kbtgo_parts(5)])
  have U: "mop_oarray_upd rows i ?vs \<le> SPECT (emb (\<lambda>x. x = rows[i := Some ?vs]) (lift_acost (1 *m Kbtgo)))"
    by (rule upd_K[OF r Kbtgo_parts(5)])
  show ?thesis unfolding wbtgo_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF D], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wbtgo_fill_one:
  assumes i: "i < length xs"
  shows "(map f (take i xs) @ replicate (length xs - i) d)[i := f (xs ! i)] =
     map f (take (Suc i) xs) @ replicate (length xs - Suc i) d"
proof -
  have A: "length (map f (take i xs)) = i" using i by simp
  have B: "length xs - i = Suc (length xs - Suc i)" using i by simp
  have C: "take (Suc i) xs = take i xs @ [xs ! i]" by (rule take_Suc_conv_app_nth[OF i])
  show ?thesis using list_update_length[of "map f (take i xs)" d "replicate (length xs - Suc i) d" "f (xs ! i)"]
    by (simp only: A B C replicate_Suc list.map map_append append_assoc) simp
qed

lemma wbtgo_loop_spec:
  assumes f: "length outs < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 (length outs) (wbtgo_step TYPE('l) m)
     (wbout_rows outs, replicate (length outs) 0, replicate (length outs) None) \<le> SPECT
    (emb (\<lambda>r. r = (replicate (length outs) None, map fst (map (bout_target m) outs), wtarget_rows (map (bout_target m) outs)))
      (lift_acost ((7 * length outs + 1) *m Kbtgo)))"
proof -
  let ?n = "length outs"
  let ?os = "wbout_rows outs"
  let ?F = "\<lambda>z. fst (bout_target m z)"
  let ?G = "\<lambda>z. Some (length (snd z), snd z)"
  let ?O = "\<lambda>i. replicate i None @ drop i ?os"
  let ?A = "\<lambda>i. map ?F (take i outs) @ replicate (?n - i) (0::nat)"
  let ?R = "\<lambda>i. map ?G (take i outs) @ replicate (?n - i) None"
  let ?I = "\<lambda>i s. s = (?O i, ?A i, ?R i)"
  have L: "wfor TYPE('l) 0 ?n (wbtgo_step TYPE('l) m)
     (?os, replicate ?n 0, replicate ?n None) \<le> SPECT
      (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>_. 7) [0..<?n]) + 1) *m Kbtgo)))"
  proof (rule wfor_nrule[OF zero_le f, where I="?I" and C="\<lambda>_. 6 *m Kbtgo"])
    show "?I 0 (?os, replicate ?n 0, replicate ?n None)" by simp
    show "wfR2 (6 *m Kbtgo)" by (rule wfR2_costmult[OF wfR2_Kbtgo])
    show "6 *m Kbtgo + for_it_cost \<le> 7 *m Kbtgo" using Kbtgo_loop[of 6] by simp
    show "for_exit_cost \<le> Kbtgo" by (rule Kbtgo_parts(8))
  next
    fix i s assume j: "0 \<le> i" "i < ?n" and S: "?I i s"
    let ?z = "outs ! i"
    have io: "i < length ?os" using j by simp
    note O = rnone_step[OF io]
    have L: "i < length (?O i)" "?O i ! i = Some (wbout_of ?z)" using O(1,2) j by simp_all
    have A: "i < length (?A i)" "i < length (?R i)" using j by simp_all
    have R: "?R i ! i = None" using j by (simp add: nth_append)
    have An: "(?A i)[i := ?F ?z] = ?A (Suc i)" by (rule wbtgo_fill_one[OF j(2)])
    have Rn: "(?R i)[i := ?G ?z] = ?R (Suc i)" by (rule wbtgo_fill_one[OF j(2)])
    show "wbtgo_step TYPE('l) m i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m Kbtgo)))"
      using wbtgo_step_spec[OF L A R, of m] unfolding S O(3) An Rn .
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute comp_def)
qed

definition Kbtgo_total :: "(char list, nat) acost" where "Kbtgo_total = 5 *m Kbtgo"

lemma wfR2_Kbtgo_total: "wfR2 Kbtgo_total"
  unfolding Kbtgo_total_def by (rule wfR2_costmult[OF wfR2_Kbtgo])

lemma wbtgo_spec:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
  shows "wbtgo TYPE('l) m n (wbout_rows outs) \<le> SPECT
    (emb (\<lambda>r. r = (map fst (map (bout_target m) outs), wtarget_rows (map (bout_target m) outs)))
      (lift_acost ((2 * n + 1) *m Kbtgo_total)))"
proof -
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 n \<le> SPECT
    (emb (\<lambda>r. r = replicate n 0) (lift_acost ((n + 1) *m Kbtgo)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kbtgo_parts(6)]])
  have B: "mop_oarray_new n \<le> SPECT
    (emb (\<lambda>r. r = replicate n (None :: (nat \<times> nat list) option)) (lift_acost ((n + 1) *m Kbtgo)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kbtgo_parts(6)]])
  have F: "mop_oarray_free (replicate n (None :: wbout_entry option)) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost (0 *m Kbtgo)))"
    by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  note L = wbtgo_loop_spec[OF n(2)[unfolded n(1)], of m]
  show ?thesis
    unfolding wbtgo_def Kbtgo_total_def costmult_assoc n(1)
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A[unfolded n(1)]], hypsubst)
     apply (rule spec_bindK[OF B[unfolded n(1)]], hypsubst)
     apply (rule spec_bindK[OF L], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF F[unfolded n(1)]])
     apply (rule spec_retK[where n=0], rule refl)
    by presburger
qed

lemma wbtgo_simr:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r tg. r = (map fst tg, wtarget_rows tg)) Kbtgo_total (tmap 1 (bout_target m) outs)
    (wbtgo TYPE('l) m n (wbout_rows outs))"
  unfolding simr_def tmap_eq tick_simps n(1)[symmetric]
  using wbtgo_spec[OF n, of m] by (simp add: mult_2)

subsection \<open>Appending the inner piece for the outer restrictions\<close>

text \<open>The last source is the inner piece and its labels. Move existing
  child records into the enlarged table without copying any vertex or
  label array. The counted router can pay for the header scan from the
  per-source work of the subsequent sort.\<close>

definition wbsource_move :: "nat \<Rightarrow> cp_children \<times> cp_children
  \<Rightarrow> (cp_children \<times> cp_children,ecost) nrest" where
  "wbsource_move i z = (case z of (src,dst) \<Rightarrow> doN {
      (ent,src) \<leftarrow> mop_oarray_extract src i;
      dst \<leftarrow> mop_oarray_upd dst i ent;
      RETURN (src,dst) })"

definition wbsource_append :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> cp_child
  \<Rightarrow> (cp_children \<times> nat,ecost) nrest" where
  "wbsource_append TY n cs z = doN {
     ASSERT (n + 1 < max_snat LENGTH('l));
     m \<leftarrow> SPECc2 ''add'' (+) n 1;
     dst \<leftarrow> mop_oarray_new m;
     (cs,dst) \<leftarrow> wfor TY 0 n wbsource_move (cs,dst);
     mop_oarray_free cs;
     dst \<leftarrow> mop_oarray_upd dst n z;
     RETURN (dst,m) }"

sepref_register wbsource_move "wbsource_append TYPE('l::len2)"

sepref_def wbsource_move_impl is "uncurry wbsource_move"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l) \<times>\<^sub>a cpcs_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a cpcs_assn TYPE('l)"
  unfolding wbsource_move_def by sepref

sepref_def wbsource_append_impl is "uncurry2 (PR_CONST (wbsource_append TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (cpc_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wbsource_append_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbsrc :: "(char list, nat) acost" where
  "Kbsrc = mop_array_nth_cost + (mop_array_upd_cost + (for_it_cost +
     (for_exit_cost + (cost'_narray_new 1 + cost ''add'' 1))))"

lemma Kbsrc_parts:
  "mop_array_nth_cost \<le> Kbsrc" "mop_array_upd_cost \<le> Kbsrc"
  "for_it_cost \<le> Kbsrc" "for_exit_cost \<le> Kbsrc"
  "cost'_narray_new 1 \<le> Kbsrc" "cost ''add'' 1 \<le> Kbsrc"
  unfolding Kbsrc_def by kh_le+

lemma wfR2_Kbsrc: "wfR2 Kbsrc"
  unfolding Kbsrc_def for_it_cost_def for_exit_cost_def by simp

lemma wbsource_move_spec:
  assumes i: "i < length src" "src ! i = Some ent" "i < length dst" "dst ! i = None"
  shows "wbsource_move i (src,dst) \<le> SPECT
    (emb (\<lambda>x. x = (src[i := None],dst[i := Some ent])) (lift_acost (2 *m Kbsrc)))"
proof -
  have A: "mop_oarray_extract src i \<le>
    SPECT (emb (\<lambda>x. x = (ent,src[i := None])) (lift_acost (1 *m Kbsrc)))"
    using extract_K[OF i(1) _ Kbsrc_parts(1)] i(2) by simp
  have t: "(1 + (1 + 0)) = (2::nat)" by simp
  show ?thesis unfolding wbsource_move_def prod.case t[symmetric]
    apply (rule spec_bindK[OF A], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF upd_K[OF i(3,4) Kbsrc_parts(2)]], hypsubst)
    by (rule spec_retK[where n=0]) simp
qed

lemma wbsource_append_spec:
  assumes n: "n = length srcs" "Suc n < max_snat LENGTH('l::len2)"
  shows "wbsource_append TYPE('l) n (cp_children_of srcs) (cp_child_of z) \<le> SPECT
    (emb (\<lambda>x. x = (cp_children_of (srcs @ [z]),Suc n)) (lift_acost ((5 * Suc n) *m Kbsrc)))"
proof -
  let ?C = Kbsrc
  let ?old = "cp_children_of srcs"
  let ?new = "replicate (Suc n) (None :: cp_child option)"
  let ?J = "\<lambda>i. take i ?old @ replicate (Suc n-i) None"
  let ?R = "\<lambda>i. replicate i None @ drop i ?old"
  let ?I = "\<lambda>i x. x = (?R i,?J i)"
  let ?E = "\<lambda>x. x = (cp_children_of (srcs @ [z]),Suc n)"
  have h: "n < max_snat LENGTH('l)" using n(2) by simp
  have W: "wfor TYPE('l) 0 n wbsource_move (?old,?new) \<le> SPECT
    (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 3::nat) [0..<n]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le h, where I="?I" and C="\<lambda>_. 2 *m ?C"])
    show "?I 0 (?old,?new)" by simp
    show "wfR2 (2 *m ?C)" by (rule wfR2_costmult[OF wfR2_Kbsrc])
    show "for_exit_cost \<le> ?C" by (rule Kbsrc_parts(4))
    have B: "for_it_cost \<le> 1 *m ?C" using Kbsrc_parts(3) by (simp only: costmult_one)
    have E: "2 *m ?C + 1 *m ?C = (2 + 1) *m ?C" by (rule costmult_add_left[symmetric])
    show "2 *m ?C + for_it_cost \<le> 3 *m ?C" using acost_add_mono_nat[OF acost_le_refl B, of "2 *m ?C"] E by simp
  next
    fix i x assume i: "0 \<le> i" "i < n" and X: "?I i x"
    have l: "i < length ?old" using n(1) i by simp
    note R = rnone_step[OF l]
    have a: "i < length (?R i)" "?R i ! i = Some (cp_child_of (srcs ! i))" using R l by simp_all
    have e: "Suc n-i = Suc (n-i)" using i by simp
    have j: "i < length (?J i)" "?J i ! i = None" using l unfolding e by (simp_all add: nth_append)
    have J: "(?J i)[i := Some (cp_child_of (srcs ! i))] = ?J (Suc i)"
      unfolding e replicate_Suc
      using l i by (simp add: take_Suc_conv_app_nth list_update_append)
    show "wbsource_move i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (2 *m ?C)))"
      unfolding X using wbsource_move_spec[OF a j] unfolding R(3) J .
  qed
  have R: "?R n = replicate n None" "?J n = ?old @ [None]" using n(1) by simp_all
  have F: "mop_oarray_free (?R n) \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost (0 *m ?C)))"
    unfolding R(1) by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  have i: "n < length (?J n)" "?J n ! n = None" using n(1) unfolding R(2) by (simp_all add: nth_append)
  have O: "(?J n)[n := Some (cp_child_of z)] = cp_children_of (srcs @ [z])"
    using n(1) unfolding R(2) by (simp add: list_update_append)
  have A: "mop_oarray_new (Suc n) \<le> SPECT (emb (\<lambda>x. x = ?new) (lift_acost ((Suc n + 1) *m ?C)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kbsrc_parts(5)]])
  have S: "SPECc2 ''add'' (+) n 1 \<le> SPECT (emb (\<lambda>x. x = Suc n) (lift_acost (1 *m ?C)))"
    using specc2_K[OF Kbsrc_parts(6), where f="(+)" and a=n and b=1] by simp
  have B: "wfor TYPE('l) 0 n wbsource_move (?old,?new) \<le>
      SPECT (emb (?I n) (lift_acost ((n * 3 + 1) *m ?C)))"
    using W by (simp add: sum_list_triv)
  show ?thesis unfolding wbsource_append_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use n(2) in simp)
     apply (rule spec_bindK[OF S], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF B], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF F])
     apply (rule spec_bindK[OF upd_K[OF i Kbsrc_parts(2)]], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: O)
    by presburger
qed

lemmas wbsource_append_llvm = llvm_costed_refinement[OF wbsource_append_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wbsource_append_spec]

end
