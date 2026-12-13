section \<open>Correctness and time of a recursive division\<close>
theory Walk_Call
  imports Walk_Dispatch
begin

context band_ram
begin

lemma walk_test:
  assumes P: "P \<subseteq> V" and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and ml: "length mass = N"
  shows "wseek_route TYPE('l) (seek_cfg M (2^depth_bits)) (sorted_list_of_set P) e 2 \<le>
     SPECT (emb (\<lambda>r. r = (M < 2^depth_bits * G.vol P,e < d))
       (lift_acost ((2 * G.vol P + 6) *m Kwalk)))"
proof -
  have data: "sorted_wrt (<) (sorted_list_of_set P)" "set (sorted_list_of_set P) = P"
    by (simp_all add: strict_sorted_iff G.finite_sub[OF P])
  have tag: "(child_tag d e 2 0 \<noteq> None) = (e < d)" by (simp add: child_tag_def)
  note test = wroute_volume[where fk=2 and e=e and sc=0, OF P data refl C fit ml, unfolded tag]
  show ?thesis unfolding wseek_route_def prod.case
    by (rule spec_weaken[OF test costmult_mono_right[OF walk_parts(3)]])
qed

lemma walk_memory_mono:
  "walk_memory M depth_bits B p env \<Longrightarrow> p \<le> p' \<Longrightarrow> walk_memory M depth_bits B p' env"
  unfolding walk_memory_def using split_memory_mono by blast

lemma walk_split_call:
  fixes depth_bits :: nat and X B levels P A R f g h vs us q price
  defines "R \<equiv> walk_memory (G.vol X) depth_bits B"
    and "f \<equiv> walk_keys X depth_bits levels"
    and "g \<equiv> walk_sets X depth_bits levels"
    and "h \<equiv> walk_price X depth_bits levels"
    and "vs \<equiv> local_kids P" and "us \<equiv> local_pieces P A"
    and "q \<equiv> sum_list (map h vs)"
    and "price \<equiv> (expand_rate + 80) * G.vol P + q"
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and A: "A \<subseteq> P"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and data: "Tm < length btab" "length mass = N" and b: "6 \<le> b"
    and n: "n < max_snat LENGTH('l)"
    and size: "length ks + length (concat (map f vs)) \<le> n" "length os + length (splice_pieces g vs us) \<le> n"
    and clock: "p + price \<le> B" and mem: "split_memory B p W"
    and call: "\<And>Q e S. Descend Q e S \<in> set (row_order vs us) \<Longrightarrow>
      walk_call (wwalk TYPE('l)) levels n B R Q e S (f (Q,e)) (g (Q,e) S) (h (Q,e))"
  shows "wwalk_split TYPE('l) (sorted_list_of_set P) (sorted_list_of_set A) (Suc levels)
      (output_rows n ks os) (seek_cfg (G.vol X) (2^depth_bits)) W \<le>
    SPECT (emb (walk_result n (ks @ concat (map f vs)) (os @ splice_pieces g vs us) R (p+price))
      (lift_acost ((price - (2 * G.vol P + 11)) *m Kwalk)))"
proof -
  let ?m = "G.vol P" and ?cfg = "seek_cfg (G.vol X) (2^depth_bits)"
  let ?p = "p + expand_rate * ?m"
  have v: "1 \<le> ?m" by (rule G.vol_pos[OF P])
  have len: "Suc (length us) = 2 * length vs" unfolding vs_def us_def by (rule walk_local_tables(3)[OF P(1) A b])
  have cnt: "length us \<le> 7 * ?m" using local_lengths(2)[OF P mem] by (simp add: us_def)
  have room: "?p + q \<le> B" using clock by (simp only: price_def distrib_right; linarith)
  have safe: "length us < max_snat LENGTH('l)" "length vs + length vs < max_snat LENGTH('l)"
    "1 \<le> length vs + length vs" "length vs + length vs - 1 = length us"
    using cube_fit(1)[OF fit(1)] cnt len clock by (simp only: price_def distrib_right; linarith)+
  have ok: "sorted_wrt (<) (sorted_list_of_set P)" "set (sorted_list_of_set P) = P"
      "sorted_wrt (<) (sorted_list_of_set A)" "set (sorted_list_of_set A) \<subseteq> P"
    by (simp_all add: strict_sorted_iff G.finite_sub[OF P(1)] G.finite_sub[OF subset_trans[OF A P(1)]] A)
  have xs: "set (sorted_list_of_set A) = A" by (simp add: G.finite_sub[OF subset_trans[OF A P(1)]])
  have bd: "?p \<le> B" using room by linarith
  note expand = spec_weaken[OF expand_piece[OF P ok mem C fit data b bd, unfolded xs]
      costmult_mono_right[OF walk_parts(1)]]
  have price: "1 + (expand_rate * ?m + (1 + (1 + (q + 7 * length us + 1)))) \<le> price - (2 * ?m + 11)"
    using v cnt by (simp only: price_def distrib_right; linarith)
  have bill: "?p + q \<le> p + price" by (simp add: price_def distrib_right)
  show ?thesis unfolding wwalk_split_def wwalk_expand_def prod.case
    apply (rule spec_moreK[OF _ price])
    apply (rule spec_assertK, simp)
    apply (rule spec_bindK[OF specc2_K[OF walk_parts(6)]], hypsubst)
    apply (rule spec_bindK[OF expand])
    subgoal for unused x
    proof -
      assume x: "expanded B ?p P A x"
      obtain work where eq: "x = expansion P A work" and mem': "split_memory B ?p work"
        using x unfolding expanded_def by blast
      have init: "R ?p (?cfg,work)" unfolding R_def walk_memory_def fst_conv snd_conv by (simp only: mem' simp_thms)
      note run = splice_loop[OF len safe(1) n size room[unfolded q_def] init call]
      have x': "x = (length vs,(map Some (ordered_kids vs),map Some (ordered_outer us)),work)"
        unfolding eq expansion_def vs_def us_def by (rule refl)
      show ?thesis unfolding x' prod.case
        apply (rule spec_assertK[OF safe(2)])
        apply (rule spec_bindK[OF specc2_K[OF walk_parts(5)]], hypsubst)
        apply (rule spec_assertK[OF safe(3)])
        apply (rule spec_bindK[OF specc2_K[OF walk_parts(6)]], hypsubst)
        apply (simp only: safe(4) diff_Suc_1 q_def)
        apply (rule spec_postK[OF run], assumption)
        unfolding walk_result_def R_def
        by (elim conjE, rule conjI, assumption, rule walk_memory_mono[OF _ bill[unfolded q_def]], assumption)
    qed
    done
qed

theorem walk_correct:
  assumes P: "P \<subseteq> V" and A: "A \<subseteq> P" and le: "e \<le> d" and inv: "call_inv E c P e"
    and C: "bconst B" and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and data: "Tm < length btab" "length mass = N" and b: "6 \<le> b"
    and n: "n < max_snat LENGTH('l)"
  shows "walk_call (wwalk TYPE('l)) levels n B (walk_memory (G.vol X) depth_bits B) P e A
    (walk_keys X depth_bits levels (P,e)) (walk_sets X depth_bits levels (P,e) A) (walk_price X depth_bits levels (P,e))"
  using P A le inv
proof (induction levels arbitrary: P A e rule: less_induct)
  case (less levels)
  note P = less.prems(1) and A = less.prems(2) and le = less.prems(3)
  let ?R = "walk_memory (G.vol X) depth_bits B"
  let ?cfg = "seek_cfg (G.vol X) (2^depth_bits)"
  let ?m = "G.vol P"
  let ?f = "walk_keys X depth_bits levels (P,e)" and ?g = "walk_sets X depth_bits levels (P,e) A"
  let ?t = "walk_price X depth_bits levels (P,e)"
  let ?a = "?t - (2 * ?m + 11)"
  have two: "2 < max_snat LENGTH('l)" using cube_fit(1)[OF fit(1)] by simp
  have base: "2 * ?m + 11 \<le> ?t"
  proof (cases "walk_stop X depth_bits levels P e")
    case True then show ?thesis by (simp only: walk_terminal(3)[OF True le]; linarith)
  next
    case False
    obtain j where j: "levels = Suc j" using False by (cases levels) auto
    have v: "1 \<le> ?m" using False by (cases "G.vol P") auto
    show ?thesis unfolding j walk_internal(3)[OF False[unfolded j] P]
      using v by (simp only: distrib_right; linarith)
  qed
  show ?case unfolding walk_call_def
  proof (intro allI impI)
    fix ks :: child_table and os :: outer_table and p env
    assume size: "length ks + length ?f \<le> n" "length os + length ?g \<le> n"
      and clock: "p + ?t \<le> B" and env: "?R p env"
    let ?post = "walk_result n (ks @ ?f) (os @ ?g) ?R (p + ?t)"
    obtain W where wm: "env = (?cfg,W)" "split_memory B p W"
      using env unfolding walk_memory_def by (metis prod.collapse)
    note test = walk_test[where M="G.vol X" and depth_bits=depth_bits and e=e, OF P C fit(1) data(2)]
    show "wwalk TYPE('l) (sorted_list_of_set P,e,sorted_list_of_set A,levels,output_rows n ks os,env) \<le>
        SPECT (emb ?post (lift_acost (?t *m Kwalk)))"
      unfolding wm(1)
      apply (rule spec_moreK)
       apply (rule walk_dispatch[OF two test, where n="?a"])
      subgoal premises small
      proof -
        have stop: "walk_stop X depth_bits levels P e" using small by arith
        note eq = walk_terminal(1)[OF stop le] walk_terminal(2)[OF stop le, where A=A] walk_terminal(3)[OF stop le]
        have room: "length ks < n" "length os < n" using size unfolding eq by simp_all
        have budget: "4 + 0 \<le> ?a" unfolding eq by simp
        have produced: "?R (p+?t) (?cfg,W)" by (rule walk_memory_mono[OF env[unfolded wm(1)]]) simp
        note emit = spec_weaken[OF emit_leaf[OF room n] costmult_mono_right[OF walk_parts(2)]]
        show ?thesis
          apply (rule spec_moreK[OF _ budget])
          apply (rule spec_bindK[OF emit], hypsubst)
          apply (rule spec_retK)
          by (simp only: walk_result_def eq(1,2) fst_conv snd_conv produced simp_thms)
      qed
      subgoal premises large
      proof -
        obtain j where j: "levels = Suc j" using large by (cases levels) auto
        have more: "\<not> walk_stop X depth_bits (Suc j) P e" using large by auto
        have ne: "P \<noteq> {}" using large(1) by (auto simp: G.vol_def)
        have d: "e = d" using le large by simp
        note eq = walk_internal(1)[OF more P] walk_internal(2)[OF more P, where A=A] walk_internal(3)[OF more P]
        show ?thesis unfolding j eq
          apply (rule walk_split_call[OF P ne A C fit data b n size[unfolded j eq] clock[unfolded j eq] wm(2)])
        proof -
          fix Q r S assume hit: "Descend Q r S \<in> set (row_order (local_kids P) (local_pieces P A))"
          note child = walk_local_child[OF P A b less.prems(4)[unfolded d] hit]
          show "walk_call (wwalk TYPE('l)) j n B ?R Q r S (walk_keys X depth_bits j (Q,r))
            (walk_sets X depth_bits j (Q,r) S) (walk_price X depth_bits j (Q,r))"
            by (rule less.IH[OF _ child]) (simp only: j lessI)
        qed
      qed
      using base by arith
  qed
qed

lemmas walk_run = walk_correct[unfolded walk_call_def, rule_format]
lemmas wwalk_llvm = llvm_costed_refinement[OF wwalk_hnr walk_run]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wwalk_llvm wwalk_refine})
  then () else error "Oracle in the recursive residual division"
\<close>

end
end
