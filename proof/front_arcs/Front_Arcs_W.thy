section \<open>Writing certificate records in row order\<close>
theory Front_Arcs_W
  imports "Mikan_Front_Pack.Front_Pack_W"
begin
hide_const (open) Correctness.cost

lemma length_arcs:
  assumes s: "sorted st" "length st = Suc N"
  shows "length (arcs N st to w) = st ! N - st ! 0"
proof -
  have "k \<le> N \<Longrightarrow> sum_list (map (\<lambda>u. length (out_edges st u)) [0..<k]) = st ! k - st ! 0" for k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have m: "st ! 0 \<le> st ! k" "st ! k \<le> st ! Suc k" using s Suc.prems by (simp_all add: sorted_nth_mono)
    show ?case using Suc m by (simp add: out_edges_def)
  qed
  then show ?thesis by (simp add: arcs_def length_concat comp_def)
qed
definition tarcs :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> arc list tick" where
  "tarcs N st to w m = step (2 * N + 4 * m + 2) (arcs N st to w)"

definition wpub_arc_write :: "nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (arc list,ecost) nrest" where
  "wpub_arc_write to raw u e xs = doN {
     v \<leftarrow> mop_array_nth to e;
     z \<leftarrow> mop_array_nth raw e;
     mop_array_upd xs e (u,v,z) }"

definition wpub_arc_row :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow>
    nat \<Rightarrow> arc list \<Rightarrow> (arc list,ecost) nrest" where
  "wpub_arc_row TY st to raw u xs = doN {
     a \<leftarrow> mop_array_nth st u;
     ASSERT (u + 1 < max_snat LENGTH('l));
     up \<leftarrow> SPECc2 ''add'' (+) u 1;
     b \<leftarrow> mop_array_nth st up;
     wfor TY a b (wpub_arc_write to raw u) xs }"

definition wpub_arcs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow>
    nat list \<Rightarrow> int list \<Rightarrow> (arc list,ecost) nrest" where
  "wpub_arcs TY n m st to raw = doN {
     xs \<leftarrow> mop_array_new (wpub_arc_assn TY) (0,0,0) m;
     wfor TY 0 n (wpub_arc_row TY st to raw) xs }"

sepref_register "wpub_arc_row TYPE('l::len2)" "wpub_arcs TYPE('l::len2)"

lemma wpa_arc_init[sepref_gen_algo_rules]:
  "GEN_ALGO (snat_const TYPE('l::len2) 0,snat_const TYPE('l) 0,sint_const TYPE('l) 0)
    (is_init (wpub_arc_assn TYPE('l)))"
  using is_init_medge[where 'l='l] by simp

sepref_def wpub_arc_row_impl is "uncurry4 (PR_CONST (wpub_arc_row TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
      (cpint_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_arcs_assn TYPE('l)"
  unfolding PR_CONST_def wpub_arc_row_def wpub_arc_write_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_arcs_impl is "uncurry4 (PR_CONST (wpub_arcs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
      (cpint_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_arcs_assn TYPE('l)"
  unfolding PR_CONST_def wpub_arcs_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

text \<open>The CSR rows already partition the output index range. Write each tuple
  directly at its edge index, preserving the counted row order, including empty rows.\<close>

lemma wpa_arc_append:
  "arcs (Suc u) st to raw =
   arcs u st to raw @ map (\<lambda>e. (u,to ! e,raw ! e)) [st ! u..<st ! Suc u]"
  by (simp add: arcs_def out_edges_def upt_Suc_append)

lemma wpa_prefix_length:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0"
    and k: "k \<le> n"
  shows "length (arcs k st to raw) = st ! k"
  using k
proof (induction k)
  case 0
  show ?case using S(3) by (simp add: arcs_def)
next
  case (Suc k)
  have l: "Suc k < length st" using S(2) Suc.prems by simp
  have a: "st ! k \<le> st ! Suc k" by (rule sorted_nth_mono[OF S(1) _ l]) simp
  have p: "length (arcs k st to raw) = st ! k" by (rule Suc.IH) (use Suc.prems in simp)
  show ?case unfolding wpa_arc_append using a by (simp add: p)
qed

lemma wpa_arc_nth:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0"
    and u: "u < n" and e: "st ! u \<le> e" "e < st ! Suc u"
  shows "arcs n st to raw ! e = (u,to ! e,raw ! e)"
proof -
  let ?R = "\<lambda>v. map (\<lambda>j. (v,to ! j,raw ! j)) (out_edges st v)"
  let ?L = "map (\<lambda>j. (u,to ! j,raw ! j)) [st ! u..<st ! Suc u]"
  have k: "Suc u \<le> n" using u by simp
  have U: "[0..<n] = [0..<Suc u] @ [Suc u..<n]"
    using upt_add_eq_append[of 0 "Suc u" "n - Suc u"] k by simp
  have W: "arcs n st to raw = arcs (Suc u) st to raw @ concat (map ?R [Suc u..<n])"
    unfolding arcs_def by (subst U) simp
  have A: "length (arcs (Suc u) st to raw) = st ! Suc u" by (rule wpa_prefix_length[OF S k])
  have B: "length (arcs u st to raw) = st ! u" by (rule wpa_prefix_length[OF S less_imp_le[OF u]])
  have i: "e - st ! u < st ! Suc u - st ! u" using e by presburger
  have h: "st ! u + (e - st ! u) = e" using e(1) by simp
  have "arcs n st to raw ! e = arcs (Suc u) st to raw ! e"
    by (simp only: W nth_append A if_P[OF e(2)])
  also have "\<dots> = ?L ! (e - st ! u)"
    unfolding wpa_arc_append nth_append B using e(1) by simp
  also have "\<dots> = (u,to ! e,raw ! e)"
    using i by (simp add: nth_upt h)
  finally show ?thesis .
qed

lemma wpa_row_units:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0"
    and k: "k \<le> n"
  shows "sum_list (map (\<lambda>u. 4 * (st ! Suc u - st ! u) + 5) [0..<k]) =
     4 * st ! k + 5 * k"
  using k
proof (induction k)
  case 0
  show ?case using S(3) by simp
next
  case (Suc k)
  have l: "Suc k < length st" using S(2) Suc.prems by simp
  have a: "st ! k \<le> st ! Suc k" by (rule sorted_nth_mono[OF S(1) _ l]) simp
  have b: "k \<le> n" using Suc.prems by simp
  have "sum_list (map (\<lambda>u. 4 * (st ! Suc u - st ! u) + 5) [0..<Suc k]) =
      (4 * st ! k + 5 * k) + (4 * (st ! Suc k - st ! k) + 5)"
    by (simp only: upt_Suc_append zero_le map_append sum_list_append list.map sum_list.Cons sum_list.Nil
         add_0_right Suc.IH[OF b])
  also have "\<dots> = 4 * st ! Suc k + 5 * Suc k" using a by presburger
  finally show ?case .
qed

definition Kpub_arcs0 :: "(char list,nat) acost" where
  "Kpub_arcs0 = mop_array_nth_cost + (mop_array_upd_cost +
    (cost ''add'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))"

lemma Kpub_arcs0_parts:
  "mop_array_nth_cost \<le> Kpub_arcs0" "mop_array_upd_cost \<le> Kpub_arcs0"
  "cost ''add'' 1 \<le> Kpub_arcs0" "cost'_narray_new 1 \<le> Kpub_arcs0"
  "for_it_cost \<le> Kpub_arcs0" "for_exit_cost \<le> Kpub_arcs0"
  unfolding Kpub_arcs0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_arcs0: "wfR2 Kpub_arcs0"
  unfolding Kpub_arcs0_def for_it_cost_def for_exit_cost_def by simp

definition Kpub_arcs :: "(char list,nat) acost" where "Kpub_arcs = 3 *m Kpub_arcs0"

lemma wfR2_Kpub_arcs: "wfR2 Kpub_arcs"
  unfolding Kpub_arcs_def by (rule wfR2_costmult[OF wfR2_Kpub_arcs0])

lemma wpa_iter_K: "a *m Kpub_arcs0 + for_it_cost \<le> (a+1) *m Kpub_arcs0"
  unfolding costmult_add_left costmult_one
  by (rule acost_add_mono_nat[OF acost_le_refl Kpub_arcs0_parts(5)])

lemma wpa_nth_K:
  "j < length A \<Longrightarrow> mop_array_nth A j \<le> SPECT (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kpub_arcs0)))"
  by (rule spec_oneK[OF wix_array_nth_spec Kpub_arcs0_parts(1)])

lemma wpa_arc_write_spec:
  assumes e: "e < length to" "e < length raw" "e < length xs"
  shows "wpub_arc_write to raw u e xs \<le> SPECT
     (emb (\<lambda>r. r = xs[e := (u,to ! e,raw ! e)]) (lift_acost (3 *m Kpub_arcs0)))"
  unfolding wpub_arc_write_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF wpa_nth_K[OF e(1)]], hypsubst)
   apply (rule spec_bindK[OF wpa_nth_K[OF e(2)]], hypsubst)
   apply (rule spec_oneK[OF array_upd_spec[OF e(3)] Kpub_arcs0_parts(2)])
  by simp

abbreviation "wpa_inv m A e xs \<equiv> length xs = m \<and> (\<forall>j<e. xs ! j = A ! j)"

lemma wpa_arc_inner_spec:
  assumes ab: "a \<le> b" "b < max_snat LENGTH('l::len2)" "b \<le> m"
    and len: "length to = m" "length raw = m"
    and A: "\<And>e. a \<le> e \<Longrightarrow> e < b \<Longrightarrow> A ! e = (u,to ! e,raw ! e)"
    and I: "wpa_inv m A a xs"
  shows "wfor TYPE('l) a b (wpub_arc_write to raw u) xs \<le> SPECT
     (emb (wpa_inv m A b) (lift_acost ((4 * (b-a)+1) *m Kpub_arcs0)))"
proof -
  let ?K = Kpub_arcs0
  have L: "wfor TYPE('l) a b (wpub_arc_write to raw u) xs \<le> SPECT
     (emb (wpa_inv m A b) (lift_acost ((sum_list (map (\<lambda>_. 4) [a..<b])+1) *m ?K)))"
  proof (rule wfor_nrule[OF ab(1,2), where I="wpa_inv m A" and C="\<lambda>_. 3 *m ?K"])
    show "wpa_inv m A a xs" by (rule I)
    show "wfR2 (3 *m ?K)" by (rule wfR2_costmult[OF wfR2_Kpub_arcs0])
    show "3 *m ?K + for_it_cost \<le> 4 *m ?K" using wpa_iter_K[of 3] by simp
    show "for_exit_cost \<le> ?K" by (rule Kpub_arcs0_parts(6))
  next
    fix e ys assume e: "a \<le> e" "e < b" and C: "wpa_inv m A e ys"
    have T: "e < length to" "e < length raw" "e < length ys" using e(2) ab(3) len C by auto
    have P: "wpa_inv m A (Suc e) (ys[e := (u,to ! e,raw ! e)])"
      using C A[OF e] T(3) by (auto simp: nth_list_update less_Suc_eq)
    show "wpub_arc_write to raw u e ys \<le> SPECT
      (emb (wpa_inv m A (Suc e)) (lift_acost (3 *m ?K)))"
      by (rule spec_postK[OF wpa_arc_write_spec[OF T]]) (hypsubst, rule P)
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute)
qed

lemma wpa_arc_row_spec:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    and len: "length to = m" "length raw = m"
    and fit: "n < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)"
    and u: "u < n" and I: "wpa_inv m (arcs n st to raw) (st ! u) xs"
  shows "wpub_arc_row TYPE('l) st to raw u xs \<le> SPECT
    (emb (wpa_inv m (arcs n st to raw) (st ! Suc u))
      (lift_acost ((4 * (st ! Suc u - st ! u) + 4) *m Kpub_arcs0)))"
proof -
  let ?K = Kpub_arcs0
  let ?b = "st ! Suc u"
  let ?a = "st ! u"
  have k: "Suc u \<le> n" using u by simp
  have l: "n < length st" using S(2) by simp
  have sl: "Suc u < length st" using k l by simp
  have ul: "u < length st" using sl by simp
  have z: "?b \<le> m" unfolding S(4)[symmetric] by (rule sorted_nth_mono[OF S(1) k l])
  have ab: "?a \<le> ?b" "?b < max_snat LENGTH('l)"
    by (rule sorted_nth_mono[OF S(1) _ sl], simp, rule le_less_trans[OF z fit(2)])
  have W: "wfor TYPE('l) ?a ?b (wpub_arc_write to raw u) xs \<le> SPECT
      (emb (wpa_inv m (arcs n st to raw) ?b) (lift_acost ((4 * (?b-?a)+1) *m ?K)))"
    by (rule wpa_arc_inner_spec[OF ab z len _ I]) (rule wpa_arc_nth[OF S(1,2,3) u]; assumption)
  have ul': "u+1 < length st" using sl by simp
  have uf: "u+1 < max_snat LENGTH('l)" using k fit(1) by simp
  show ?thesis unfolding wpub_arc_row_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wpa_nth_K[OF ul]], hypsubst)
     apply (rule spec_assertK[OF uf])
     apply (rule spec_bindK[OF specc2_K[OF Kpub_arcs0_parts(3)]], hypsubst)
     apply (rule spec_bindK[OF wpa_nth_K[OF ul']], hypsubst)
     apply (simp only: Suc_eq_plus1[symmetric])
     apply (rule W)
    by presburger
qed

lemma wpub_arcs_spec:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    and len: "length to = m" "length raw = m"
    and fit: "n < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)"
  shows "wpub_arcs TYPE('l) n m st to raw \<le> SPECT
     (emb (\<lambda>r. r = arcs n st to raw) (lift_acost (((m+1) + (4 * m + 5 * n + 1)) *m Kpub_arcs0)))"
proof -
  let ?K = Kpub_arcs0
  let ?A = "arcs n st to raw"
  let ?Z = "replicate m (0,0,0)"
  let ?I = "\<lambda>u. wpa_inv m ?A (st ! u)"
  let ?c = "\<lambda>u. 4 * (st ! Suc u - st ! u)"
  have L: "wfor TYPE('l) 0 n (wpub_arc_row TYPE('l) st to raw) ?Z \<le> SPECT
      (emb (?I n) (lift_acost ((sum_list (map (\<lambda>u. ?c u + 5) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le fit(1), where I="?I" and C="\<lambda>u. (?c u + 4) *m ?K"])
    show "?I 0 ?Z" using S(3) by simp
    show "wfR2 ((?c u + 4) *m ?K)" for u by (rule wfR2_costmult[OF wfR2_Kpub_arcs0])
    have add5: "(?c u + 4) + 1 = ?c u + 5" for u by presburger
    show "(?c u + 4) *m ?K + for_it_cost \<le> (?c u + 5) *m ?K" for u
      by (rule wpa_iter_K[of "?c u + 4", unfolded add5[of u]])
    show "for_exit_cost \<le> ?K" by (rule Kpub_arcs0_parts(6))
  next
    fix u xs assume "0 \<le> u" and u: "u < n" and I: "?I u xs"
    show "wpub_arc_row TYPE('l) st to raw u xs \<le> SPECT
        (emb (?I (Suc u)) (lift_acost ((?c u + 4) *m ?K)))"
      by (rule wpa_arc_row_spec[OF S len fit u I])
  qed
  have count: "sum_list (map (\<lambda>u. ?c u + 5) [0..<n]) = 4 * m + 5 * n"
    using wpa_row_units[OF S(1,2,3) order_refl] S(4) by simp
  have lengthA: "length ?A = m" using wpa_prefix_length[OF S(1,2,3) order_refl] S(4) by simp
  have out: "xs = ?A" if "?I n xs" for xs
    using that lengthA S(4) by (intro nth_equalityI) auto
  have Z: "mop_array_new (wpub_arc_assn TYPE('l)) (0,0,0) m \<le> SPECT
      (emb (\<lambda>r. r = ?Z) (lift_acost ((m+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_arcs0_parts(4)]])
  show ?thesis unfolding wpub_arcs_def
    by (rule spec_bindK[OF Z], hypsubst, rule spec_postK[OF L[unfolded count] out])
qed

lemma tarcs_csr_exact:
  assumes C: "csr n st to raw" and m: "m = length to"
  shows "tval (tarcs n st to raw m) = arcs n st to raw"
    "ttime (tarcs n st to raw m) = 2 * n + 4 * m + 2"
    "length (tval (tarcs n st to raw m)) = m"
proof -
  from C m have S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    by (auto simp: csr_def)
  have A: "length (arcs n st to raw) = m" by (simp add: length_arcs[OF S(1,2)] S(3,4))
  have E: "tarcs n st to raw m = step (2 * n + 4 * m + 2) (arcs n st to raw)"
    by (rule tarcs_def)
  show "tval (tarcs n st to raw m) = arcs n st to raw"
    "ttime (tarcs n st to raw m) = 2 * n + 4 * m + 2"
    "length (tval (tarcs n st to raw m)) = m"
    by (simp_all only: E tick_simps A)
qed

lemma wpub_arcs_simr:
  assumes C: "csr n st to raw" and m: "m = length to"
    and fit: "n < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)"
  shows "simr (=) Kpub_arcs (tarcs n st to raw m) (wpub_arcs TYPE('l) n m st to raw)"
proof -
  from C m have S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    and len: "length to = m" "length raw = m" by (auto simp: csr_def)
  show ?thesis unfolding simr_def tarcs_csr_exact(1,2)[OF C m] Kpub_arcs_def costmult_assoc
    by (rule spec_moreK[OF wpub_arcs_spec[OF S len fit]]) presburger
qed

lemmas wpub_arcs_llvm =
  llvm_costed_refinement[OF wpub_arcs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_arcs_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  tarcs_csr_exact wpub_arcs_impl.refine
  wpub_arcs_spec wpub_arcs_simr wpub_arcs_llvm

end
