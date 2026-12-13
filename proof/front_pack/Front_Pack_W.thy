section \<open>Stable adjacency rows with original edge indices\<close>
theory Front_Pack_W
  imports "Mikan_Front_Rows.Front_Rows_W"
begin
hide_const (open) Correctness.cost

abbreviation "wcr_size rows i \<equiv> length (concat (take i rows))"
abbreviation "wcr_starts rows i \<equiv> map (wcr_size rows) [0..<i]"

lemma wcr_prefix_len: "length (concat (take i rows)) \<le> length (concat rows)"
proof -
  have "length (concat rows) = length (concat (take i rows)) + length (concat (drop i rows))"
    by (metis append_take_drop_id concat_append length_append)
  then show ?thesis by simp
qed

lemma wcr_table_loop:
  assumes n: "length rows = n" "n+1 < max_snat LENGTH('l::len2)"
    and m: "length (concat rows) = m" "m < max_snat LENGTH('l)"
    and H: "\<And>i v. i < n \<Longrightarrow> v \<in> set (rows ! i) \<Longrightarrow> v < length other"
  shows "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other)
      (map Some rows,0,replicate (n+1) 0,replicate m 0,replicate m 0) \<le> SPECT
    (emb (\<lambda>x. x = (replicate n None,m,cp_segment 0 (wcr_starts rows n) (replicate (n+1) 0),
      map ((!) other) (concat rows),concat rows))
      (lift_acost ((sum_list (map (\<lambda>i. 6 * length (rows ! i) + 4) [0..<n])+1) *m Kcr)))"
proof -
  let ?bk = "map Some rows"
  let ?B = "\<lambda>i. replicate i None @ drop i ?bk"
  let ?z = "replicate m (0::nat)"
  let ?zt = "replicate (n+1) (0::nat)"
  let ?xs = "\<lambda>i. concat (take i rows)"
  let ?p = "\<lambda>i. length (?xs i)"
  let ?st = "\<lambda>i. cp_segment 0 (wcr_starts rows i) ?zt"
  let ?D = "\<lambda>i. cp_segment 0 (map ((!) other) (?xs i)) ?z"
  let ?E = "\<lambda>i. cp_segment 0 (?xs i) ?z"
  let ?I = "\<lambda>i x. x = (?B i,?p i,?st i,?D i,?E i)"
  let ?cost = "\<lambda>i. 6 * length (rows ! i)"
  have n': "n < max_snat LENGTH('l)" using n(2) by linarith
  have L: "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other) (?bk,0,?zt,?z,?z) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>i. ?cost i + 4) [0..<n])+1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le n', where I="?I" and C="\<lambda>i. (?cost i+3) *m Kcr"])
    show "?I 0 (?bk,0,?zt,?z,?z)" by simp
    show "\<And>i. wfR2 ((?cost i+3) *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "(?cost i+3) *m Kcr + for_it_cost \<le> (?cost i+4) *m Kcr" for i
    proof -
      have E: "(?cost i+3)+1 = ?cost i+4" by simp
      show ?thesis by (rule wcr_iter_K[of "?cost i+3", unfolded E])
    qed
  next
    fix i x assume i: "0 \<le> i" "i<n" and x: "?I i x"
    have ix: "i < length ?bk" using n i by simp
    note N = rnone_step[OF ix]
    have a: "i < length (?B i)" "(?B i) ! i \<noteq> None" "rows ! i = the ((?B i) ! i)" using N ix by simp_all
    have lt: "i < length (?zt)" using i by simp
    have lt': "i < length (?st i)" using lt by (simp add: cp_segment_length)
    have T: "?xs (Suc i) = ?xs i @ rows ! i"
      unfolding take_Suc_conv_app_nth[OF ix[unfolded length_map]] by simp
    have s: "?p i + length (rows ! i) \<le> m"
      using wcr_prefix_len[of "Suc i" rows] by (simp add: T m(1))
    have P: "?p i + length (rows ! i) \<le> length (?D i)"
      "?p i + length (rows ! i) \<le> length (?E i)" "?p i + length (rows ! i) < max_snat LENGTH('l)"
      using s le_less_trans[OF s m(2)] by (simp_all add: cp_segment_length)
    have out: "wcr_fill_at TYPE('l) other i (?B i,?p i,?st i,?D i,?E i) \<le> SPECT
       (emb (\<lambda>x. x = ((?B i)[i := None],?p i+length (rows ! i),(?st i)[i := ?p i],
          cp_segment (?p i) (map ((!) other) (rows ! i)) (?D i),cp_segment (?p i) (rows ! i) (?E i)))
         (lift_acost ((?cost i+3) *m Kcr)))"
      by (rule wcr_fill_at_spec[OF a(1,2) lt' a(3) _ P]) (erule H[OF i(2)])
    have ST: "(?st i)[i := ?p i] = ?st (Suc i)"
      using cp_segment_snoc[where b=0 and xs="wcr_starts rows i" and a="?zt" and x="?p i"] lt
      by simp
    have DD: "cp_segment (?p i) (map ((!) other) (rows ! i)) (?D i) = ?D (Suc i)"
      using cp_segment_append[where b=0 and xs="map ((!) other) (?xs i)" and ys="map ((!) other) (rows ! i)" and a="?z"] s
      by (simp add: T)
    have EE: "cp_segment (?p i) (rows ! i) (?E i) = ?E (Suc i)"
      using cp_segment_append[where b=0 and xs="?xs i" and ys="rows ! i" and a="?z"] s
      by (simp add: T)
    show "wcr_fill_at TYPE('l) other i x \<le> SPECT (emb (?I (Suc i)) (lift_acost ((?cost i+3) *m Kcr)))"
      using out unfolding x N(3) ST DD EE by (simp add: T)
  qed
  have P: "?p n = m" using m n by simp
  have D: "?D n = map ((!) other) (concat rows)" using n m by (simp add: cp_segment_def)
  have E: "?E n = concat rows" using n m by (simp add: cp_segment_def)
  show ?thesis using L unfolding P D E by (simp add: n(1))
qed

lemma wcr_edge_rows_props:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "length (edge_rows n keys) = n"
    "length (concat (edge_rows n keys)) = length keys"
    "\<And>j x. j<n \<Longrightarrow> x \<in> set (edge_rows n keys ! j) \<Longrightarrow> x < length keys"
proof -
  let ?F = "\<lambda>u. length (filter (\<lambda>i. keys ! i = u) [0..<length keys])"
  have "length (concat (edge_rows n keys)) = sum_list (map ?F [0..<n])"
    by (simp add: edge_rows_def edge_row_def length_concat comp_def)
  also have "\<dots> = (\<Sum>u<n. ?F u)"
    using sum_list_distinct_conv_sum_set[of "[0..<n]" ?F] by (simp add: lessThan_atLeast0)
  also have "\<dots> = length [0..<length keys]"
    by (rule bucket_count) (use K in auto)
  finally show "length (concat (edge_rows n keys)) = length keys" by simp
  show "length (edge_rows n keys) = n" by (simp add: edge_rows_def)
  show "\<And>j x. j<n \<Longrightarrow> x \<in> set (edge_rows n keys ! j) \<Longrightarrow> x < length keys"
    by (simp add: edge_rows_def edge_row_def)
qed

lemma wcr_rows_time:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "ttime (trows n keys other) = 5*n + 12 * length keys + 8"
proof -
  note S = wcr_edge_rows_props[OF K]
  have B: "bucket ((!) keys) id n [0..<length keys] = edge_rows n keys" by (rule bucket_rows[OF K])
  show ?thesis unfolding trows_def by (simp add: pub_tbucket_time tbucket(1) B S(1,2) algebra_simps)
qed

lemma wcr_fill_charge:
  "sum_list (map (\<lambda>i. 6 * length (rows ! i) + 4) [0..<length rows]) =
     6 * length (concat rows) + 4 * length rows"
proof -
  have Q: "sum_list (map (\<lambda>r. 6 * length r + 4) xs) = 6 * length (concat xs) + 4 * length xs" for xs
    by (induction xs) (simp_all add: algebra_simps)
  have E: "map (\<lambda>i. 6 * length (rows ! i) + 4) [0..<length rows] = map (\<lambda>r. 6 * length r + 4) rows"
    by (rule map_nth_comp[of "\<lambda>r. 6 * length r + 4" rows])
  show ?thesis unfolding E by (rule Q)
qed

lemma wpub_rows_simr:
  assumes n: "n+1 < max_snat LENGTH('l::len2)"
    and m: "length keys = m" "length other = m" "2 * m + 1 < max_snat LENGTH('l)"
    and K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "simr (=) (2 *m Kcr) (trows n keys other) (wpub_rows TYPE('l) n m keys other)"
proof -
  let ?rows = "edge_rows n keys"
  let ?xs = "concat ?rows"
  let ?c = "map ((!) other) ?xs"
  let ?st = "cp_segment 0 (wcr_starts ?rows n) (replicate (n+1) 0)"
  let ?out = "\<lambda>r. r = tval (trows n keys other)"
  let ?g = "(2*n+2)+(m+1)"
  let ?f = "6 * m + 4 * n + 1"
  have S: "length ?rows = n" "length (concat ?rows) = length keys"
    by (rule wcr_edge_rows_props, erule K)+
  have R: "v < length keys" if "i < n" "v \<in> set (?rows ! i)" for i v
    by (rule wcr_edge_rows_props(3)[OF _ that]) (erule K)
  have N: "n < max_snat LENGTH('l)" using n by linarith
  have M: "m < max_snat LENGTH('l)" using m(3) by linarith
  have G0: "wcr_group TYPE('l) n m keys \<le> SPECT
     (emb (\<lambda>r. r = map Some ?rows) (lift_acost (?g *m Kpub_bucket)))"
    by (rule wcr_group_spec[OF N m(1)[symmetric] M m(3)]) (erule K)
  have G: "wcr_group TYPE('l) n m keys \<le> SPECT
    (emb (\<lambda>r. r = map Some ?rows) (lift_acost (?g *m Kcr)))"
    by (rule spec_weaken[OF G0 costmult_mono_right[OF Kcr_parts(1)]])
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 p \<le> SPECT
    (emb (\<lambda>r. r = replicate p 0) (lift_acost ((p+1) *m Kcr)))" for p
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kcr_parts(5)]])
  have O: "v < length other" if "i<n" "v \<in> set (?rows ! i)" for i v
    using R[OF that] m by simp
  have T: "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other)
      (map Some ?rows,0,replicate (n+1) 0,replicate m 0,replicate m 0) \<le> SPECT
      (emb (\<lambda>x. x = (replicate n None,m,?st,?c,?xs)) (lift_acost (?f *m Kcr)))"
  proof -
    have X: "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other)
      (map Some ?rows,0,replicate (n+1) 0,replicate m 0,replicate m 0) \<le> SPECT
      (emb (\<lambda>x. x = (replicate n None,m,?st,?c,?xs))
      (lift_acost ((sum_list (map (\<lambda>i. 6 * length (?rows ! i) + 4) [0..<n])+1) *m Kcr)))"
      by (rule wcr_table_loop[OF S(1) n S(2)[unfolded m(1)] M]) (blast intro: O)
    show ?thesis using X unfolding wcr_fill_charge[of ?rows, unfolded S(1) S(2) m(1)] .
  qed
  have F: "set (replicate n (None :: nat list option)) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have l: "n < length ?st" by (simp add: cp_segment_length)
  have off: "?st[n := m] = offsets ?rows"
  proof -
    have N: "n < length (replicate (n+1) (0::nat))" by simp
    have X: "(cp_segment 0 (wcr_starts ?rows n) (replicate (n+1) 0))[n := m] =
      cp_segment 0 ((wcr_starts ?rows n) @ [m]) (replicate (n+1) 0)"
      using cp_segment_snoc[where b=0 and xs="wcr_starts ?rows n" and a="replicate (n+1) (0::nat)" and x=m] N by simp
    have L: "take n ?rows = ?rows" using S(1) by simp
    have Y: "(wcr_starts ?rows n) @ [m] = offsets ?rows"
      unfolding offsets_def S(1) using S(2) m(1) by (simp add: L)
    have Z: "length (offsets ?rows) = n+1" by (simp add: offsets_def S(1))
    show ?thesis unfolding X Y by (simp add: cp_segment_def Z)
  qed
  have out: "(offsets ?rows,?c,?xs) = tval (trows n keys other)" by (rule trows(1)[symmetric]) (erule K)
  have run: "wpub_rows TYPE('l) n m keys other \<le> SPECT (emb ?out
    (lift_acost ((?g + (1 + (((n+1)+1) + ((m+1) + ((m+1) + (?f + (0 + (1+0)))))))) *m Kcr)))"
    unfolding wpub_rows_def
    apply (rule spec_bindK[OF G], hypsubst)
    apply (rule spec_assertK[OF n])
    apply (rule spec_bindK[OF specc2_K[OF Kcr_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF T], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF oarray_free_K[OF F]])
    apply (rule spec_bindK[OF wcr_set_K[OF l]], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: off out)
  have TT: "ttime (trows n keys other) = 5*n + 12 * length keys + 8"
    by (rule wcr_rows_time) (erule K)
  have p: "?g + (1 + (((n+1)+1) + ((m+1) + ((m+1) + (?f + (0 + (1+0))))))) \<le> ttime (trows n keys other) * 2"
    unfolding TT m(1) by presburger
  show ?thesis unfolding simr_def costmult_assoc by (rule spec_moreK[OF run p])
qed

lemmas wpub_rows_llvm =
  llvm_costed_refinement[OF wpub_rows_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_rows_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  wpub_rows_simr wpub_rows_llvm wfR2_Kcr

definition tpub_rows where
  "tpub_rows cs N = do {
     (ef,et,wl) \<leftarrow> tpub_proj cs;
     fw \<leftarrow> trows N ef et;
     bw \<leftarrow> trows N et ef;
     raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
     tret (fw,bw,raw) }"

lemma tpub_rows_bind:
  fixes F :: "(nat list \<times> nat list \<times> nat list) \<Rightarrow>
    (nat list \<times> nat list \<times> nat list) \<Rightarrow> int list \<Rightarrow> 'a::mag tick"
    and cs :: "arc list" and N :: nat
  defines "x \<equiv> do { p \<leftarrow> tpub_rows cs N; F (fst p) (fst (snd p)) (snd (snd p)) }"
    and "y \<equiv> do {
       ef \<leftarrow> tmap 1 fst cs;
       et \<leftarrow> tmap 1 (fst \<circ> snd) cs;
       wl \<leftarrow> tmap 1 (snd \<circ> snd) cs;
       fw \<leftarrow> trows N ef et;
       bw \<leftarrow> trows N et ef;
       raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
       F fw bw raw }"
  shows "tval x = tval y" "ttime x = ttime y"
  unfolding x_def y_def tpub_rows_def tpub_proj_def by (simp_all add: tick_simps add.assoc)

lemma wcr_rows_eid:
  fixes other :: "nat list"
  assumes K: "\<And>i. i < length keys \<Longrightarrow> keys ! i < N"
  defines "eid \<equiv> snd (snd (tval (trows N keys other)))"
  shows "length eid = length keys" "\<And>i. i < length eid \<Longrightarrow> eid ! i < length keys"
proof -
  have T: "tval (trows N keys other) = (offsets (edge_rows N keys),
    map ((!) other) (concat (edge_rows N keys)),concat (edge_rows N keys))"
    by (rule trows(1)) (erule K)
  have E: "eid = concat (edge_rows N keys)" by (simp only: eid_def T snd_conv)
  have R: "length (edge_rows N keys) = N" "length (concat (edge_rows N keys)) = length keys"
    using wcr_edge_rows_props[OF K] by auto
  have B: "j < N \<Longrightarrow> v \<in> set (edge_rows N keys ! j) \<Longrightarrow> v < length keys" for j v
    by (rule wcr_edge_rows_props(3)[OF K])
  show "length eid = length keys" unfolding E by (rule R(2))
  show "eid ! i < length keys" if "i < length eid" for i
  proof -
    have "eid ! i \<in> set eid" by (rule nth_mem[OF that])
    then obtain row where row: "row \<in> set (edge_rows N keys)" "eid ! i \<in> set row"
      unfolding E by auto
    obtain j where j: "j < length (edge_rows N keys)" "row = edge_rows N keys ! j"
      using row(1) by (auto simp: in_set_conv_nth)
    show ?thesis using B[of j "eid ! i"] j row(2) R(1) by simp
  qed
qed

lemma tpub_proj_exact:
  "tval (tpub_proj cs) = (tails cs, targets cs, weights cs)"
  "ttime (tpub_proj cs) = 6 * length cs + 3"
  by (simp_all add: tpub_proj_def tmap_eq algebra_simps)

lemmas [public_word_checks] =
  tpub_rows_bind wcr_rows_eid tpub_proj_exact

type_synonym wpub_rows_out = "nat list \<times> nat list \<times> int list \<times> wcr_out \<times> wcr_out \<times> int list"

abbreviation "wpub_rows_out_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpint_assn TY
  \<times>\<^sub>a wcr_out_assn TY \<times>\<^sub>a wcr_out_assn TY \<times>\<^sub>a cpint_assn TY"

definition wpub_rows_ready :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wpub_rows_out,ecost) nrest" where
  "wpub_rows_ready TY N m cs = doN {
     (ef,et,wl) \<leftarrow> wpub_proj TY m cs;
     (fs,fd,fi) \<leftarrow> wpub_rows TY N m ef et;
     bw \<leftarrow> wpub_rows TY N m et ef;
     raw \<leftarrow> wpub_raw TY m wl fi;
     RETURN (ef,et,wl,(fs,fd,fi),bw,raw) }"

sepref_register "wpub_rows_ready TYPE('l::len2)"

sepref_def wpub_rows_ready_impl is "uncurry2 (PR_CONST (wpub_rows_ready TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a wpub_rows_out_assn TYPE('l)"
  unfolding PR_CONST_def wpub_rows_ready_def by sepref

definition tpub_rows_full :: "arc list \<Rightarrow> nat \<Rightarrow> wpub_rows_out tick" where
  "tpub_rows_full cs N = do {
     (ef,et,wl) \<leftarrow> tpub_proj cs;
     fw \<leftarrow> trows N ef et;
     bw \<leftarrow> trows N et ef;
     raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
     tret (ef,et,wl,fw,bw,raw) }"

lemma tpub_rows_full_bind:
  fixes F :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> wcr_out \<Rightarrow> wcr_out \<Rightarrow> int list \<Rightarrow> 'a::mag tick"
    and cs :: "arc list" and N :: nat
  defines "x \<equiv> do { (ef,et,wl,fw,bw,raw) \<leftarrow> tpub_rows_full cs N; F ef et wl fw bw raw }"
    and "y \<equiv> do {
       ef \<leftarrow> tmap 1 fst cs;
       et \<leftarrow> tmap 1 (fst \<circ> snd) cs;
       wl \<leftarrow> tmap 1 (snd \<circ> snd) cs;
       fw \<leftarrow> trows N ef et;
       bw \<leftarrow> trows N et ef;
       raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
       F ef et wl fw bw raw }"
  shows "tval x = tval y" "ttime x = ttime y"
  unfolding x_def y_def tpub_rows_full_def tpub_proj_def by (simp_all add: tick_simps add.assoc)

lemma tpub_rows_full_exact:
  fixes cs :: "arc list" and N :: nat
  defines "fw \<equiv> tval (trows N (tails cs) (targets cs))"
    and "bw \<equiv> tval (trows N (targets cs) (tails cs))"
  shows "tval (tpub_rows_full cs N) = (tails cs,targets cs,weights cs,fw,bw,map ((!) (weights cs)) (snd (snd fw)))"
    "ttime (tpub_rows_full cs N) = ttime (tpub_proj cs) +
      (ttime (trows N (tails cs) (targets cs)) +
      (ttime (trows N (targets cs) (tails cs)) +
      ttime (tmap 1 ((!) (weights cs)) (snd (snd fw)))))"
  unfolding fw_def bw_def tpub_rows_full_def by (simp_all only: tick_simps tpub_proj_exact(1) prod.case tmap_eq add_0)

lemma wfR2_Kpub_rows_ready:
  "wfR2 (3 *m Kcr)"
  by (rule wfR2_costmult[OF wfR2_Kcr])

lemma wpub_rows_ready_simr:
  assumes N: "N+1 < max_snat LENGTH('l::len2)"
    and m: "m = length cs" "2 * m + 1 < max_snat LENGTH('l)"
    and ends: "\<And>i. i < length cs \<Longrightarrow> fst (cs ! i) < N"
      "\<And>i. i < length cs \<Longrightarrow> fst (snd (cs ! i)) < N"
  shows "simr (=) (3 *m Kcr) (tpub_rows_full cs N) (wpub_rows_ready TYPE('l) N m cs)"
proof -
  let ?ef = "tails cs" and ?et = "targets cs" and ?wl = "weights cs"
  let ?p = "tpub_proj cs"
  let ?f = "trows N ?ef ?et" and ?b = "trows N ?et ?ef"
  let ?fw = "tval ?f" and ?bw = "tval ?b"
  let ?eid = "snd (snd ?fw)"
  let ?raw = "tmap 1 ((!) ?wl) ?eid"
  let ?out = "\<lambda>r. r = (?ef,?et,?wl,?fw,?bw,map ((!) ?wl) ?eid)"
  let ?K = "3 *m Kcr"
  have len: "length ?ef = m" "length ?et = m" "length ?wl = m" using m(1) by simp_all
  have fit: "m < max_snat LENGTH('l)" using m(2) by arith
  have ef: "i < length ?ef \<Longrightarrow> ?ef ! i < N" for i using ends(1)[of i] by simp
  have et: "i < length ?et \<Longrightarrow> ?et ! i < N" for i using ends(2)[of i] by simp
  have ei: "m = length ?eid" "i < m \<Longrightarrow> ?eid ! i < length ?wl" for i
    using wcr_rows_eid[OF ef, where other="?et"] len by simp_all
  have c: "2 *m Kcr \<le> ?K" by (rule costmult_mono_left) simp
  note P = simr_mono[OF wpub_proj_simr[OF m(1) fit] c, unfolded simr_def tpub_proj_exact(1)]
  have FF: "simr (=) (2 *m Kcr) ?f (wpub_rows TYPE('l) N m ?ef ?et)"
    by (rule wpub_rows_simr[OF N len(1,2) m(2)]) (erule ef)
  have BB: "simr (=) (2 *m Kcr) ?b (wpub_rows TYPE('l) N m ?et ?ef)"
    by (rule wpub_rows_simr[OF N len(2,1) m(2)]) (erule et)
  note F = simr_mono[OF FF c, unfolded simr_def]
  note B = simr_mono[OF BB c, unfolded simr_def]
  have RR: "simr (=) ?K ?raw (wpub_raw TYPE('l) m ?wl ?eid)"
    by (rule wpub_raw_simr[OF ei(1) fit]) (erule ei(2))
  note R = RR[unfolded simr_def]
  have X: "wpub_rows_ready TYPE('l) N m cs \<le> SPECT
     (emb ?out (lift_acost ((ttime ?p + (ttime ?f + (ttime ?b + (ttime ?raw + 0)))) *m ?K)))"
    unfolding wpub_rows_ready_def
    apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF F], hypsubst)
    apply (simp only: case_prod_beta fst_conv snd_conv)
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF R], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: tmap_eq tick_simps prod.collapse)
  show ?thesis unfolding simr_def tpub_rows_full_exact by (rule X[unfolded add_0_right])
qed

lemmas wpub_rows_ready_llvm =
  llvm_costed_refinement[OF wpub_rows_ready_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_rows_ready_simr[unfolded simr_def]]

lemmas [public_word_checks] =
  wpub_rows_ready_llvm wpub_rows_ready_simr
  tpub_rows_full_bind tpub_rows_full_exact wfR2_Kpub_rows_ready

end
