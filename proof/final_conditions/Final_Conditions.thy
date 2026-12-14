section \<open>Word bounds for the last nonnegative pass and residue decoding\<close>
theory Final_Conditions
  imports "Mikan_Final_Decode.Final_Decode_W"
          "Mikan_Final_Dijkstra.Final_Dijkstra_W"
          "Mikan_Scale_Step.Scale_Step_W"
begin
hide_const (open) Correctness.cost

lemma csr_flat:
  assumes r: "csr n st to raw"
  shows "concat (map (out_edges st) [0..<n])=[0..<length to]"
proof -
  have "concat (map (out_edges st) [0..<k])=[0..<st!k]" if "k\<le>n" for k
    using that
  proof (induction k)
    case 0 then show ?case using r by (simp add: csr_def)
  next
    case (Suc k)
    have a: "st!k \<le> st!Suc k" by (rule sorted_nth_mono) (use r Suc.prems in \<open>auto simp: csr_def\<close>)
    have "concat (map (out_edges st) [0..<Suc k]) = [0..<st!k] @ [st!k..<st!Suc k]"
      using Suc by (simp add: upt_Suc_append, simp add: out_edges_def)
    then show ?case using upt_add_eq_append[of 0 "st!k" "st!Suc k-st!k"] a by simp
  qed
  then show ?thesis using r by (simp add: csr_def)
qed

lemma tight_key_bound:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr"
    and d: "is_shortest_distance (rarcs n st to sc pr) 0 u k" and u: "u<n"
  shows "mag k \<le> (n+2)*(M+2)"
proof -
  let ?E = "rarcs n st to sc pr"
  note pos = wdpre_facts(1)[OF pre]
  obtain p where p: "is_arc_walk ?E 0 p u" "walk_weight p=k" using d by (auto simp: is_shortest_distance_def)
  have low: "0 \<le> k" using walk_nonneg_unbounded[OF pos p(1)] p(2) by simp
  have n: "0<n" by (rule wdpre_facts(2)[OF pre])
  have heads: "\<forall>(a,b,c) \<in> set ?E. b<n" using rarcs_props_unbounded[OF pos] by auto
  obtain q where q: "is_arc_walk ?E 0 q u" "length q<n"
    using short_walk_le[OF p(1) n heads] walk_nonneg_unbounded[OF pos] by blast
  have "k \<le> walk_weight q" using d q(1) by (auto simp: is_shortest_distance_def)
  also have "\<dots> \<le> int (length q) * (int M + 2) + pr!0 - pr!u"
    by (rule walk_red_weight_gen[OF pos wdpre_sc[OF pre] q(1)])
  also have "\<dots> \<le> int ((n+2)*(M+2))"
  proof -
    have "int (length q) * (int M+2) \<le> int n * (int M+2)"
      by (rule mult_right_mono) (use q in simp_all)
    moreover have "\<bar>pr!0\<bar> \<le> int M" "\<bar>pr!u\<bar> \<le> int M" using wdpre_facts(9)[OF pre] n u by auto
    ultimately show ?thesis by (simp only: abs_le_iff of_nat_add of_nat_mult of_nat_numeral distrib_left distrib_right; linarith)
  qed
  finally have "k \<le> int ((n+2)*(M+2))" .
  then show ?thesis unfolding mag_int_le using low by arith
qed

lemma decode_room:
  fixes d p q t r g :: int
  assumes room: "8*(n+8)*(M+4) < max_snat LENGTH('l::len2)"
    and d: "mag d \<le> (n+2)*(M+2)"
    and m: "mag p \<le> M" "mag q \<le> M" "mag t \<le> M" "mag r \<le> M" "mag g \<le> M" "0<g"
    and shift: "j < LENGTH('l)"
  defines "y \<equiv> scale_div_pow2 (d+p-q) j - (t-r)"
  shows "d+p \<in> sints LENGTH('l)" "d+p-q \<in> sints LENGTH('l)" "t-r \<in> sints LENGTH('l)"
      "y \<in> sints LENGTH('l)" "g*(y div g) \<in> sints LENGTH('l)" "t-r + g*(y div g) \<in> sints LENGTH('l)"
proof -
  let ?L = "(n+2)*(M+2)"
  have a: "mag (d+p) \<le> ?L+M" by (rule order_trans[OF mag_add_le add_mono[OF d m(1)]])
  have b: "mag (d+p-q) \<le> ?L+M+M" by (rule order_trans[OF mag_diff_le add_mono[OF a m(2)]])
  have c: "mag (t-r) \<le> M+M" by (rule order_trans[OF mag_diff_le add_mono[OF m(3,4)]])
  have div: "mag (scale_div_pow2 (d+p-q) j) \<le> ?L+M+M"
    unfolding scale_div_pow2_def by (rule order_trans[OF mag_div_int b]) simp
  have y: "mag y \<le> ?L+M+M+(M+M)" unfolding y_def by (rule order_trans[OF mag_diff_le add_mono[OF div c]])
  have x: "mag (g*(y div g)) \<le> ?L+M+M+(M+M)+M"
    by (rule order_trans[OF mag_mult_div_int[OF m(6)] add_mono[OF y m(5)]])
  have z: "mag (t-r + g*(y div g)) \<le> M+M+(?L+M+M+(M+M)+M)"
    by (rule order_trans[OF mag_add_le add_mono[OF c x]])
  have fit: "?L+7*M < max_snat LENGTH('l)"
    using room unfolding distrib_left distrib_right mult.assoc by linarith
  show "d+p \<in> sints LENGTH('l)" "d+p-q \<in> sints LENGTH('l)" "t-r \<in> sints LENGTH('l)"
      "y \<in> sints LENGTH('l)" "g*(y div g) \<in> sints LENGTH('l)" "t-r + g*(y div g) \<in> sints LENGTH('l)"
    apply (insert a b c y x z)
    by (rule scale_mag_fits[OF _ fit], arith)+
qed

context scale_rows
begin

abbreviation "result_price \<equiv> fst (H.G.result grid_tagged)"
abbreviation "representatives \<equiv> H.price T"
abbreviation "decode_one p lab \<equiv> \<lambda>u. residue_graph.decode T p H.G.a H.G.g 0 u (lab!u)"

lemma raw_length: "length raw = arc_count" using H.rows by (simp add: csr_def rows_full)

lemma direct_test:
  "list_all (\<lambda>z. -2 \<le> z) H.scaled \<longleftrightarrow> (\<forall>(u,v,z)\<in>set H.input. 0 \<le> H.G.a*z + 2)"
proof -
  have raw: "z\<in>set raw \<longleftrightarrow> (\<exists>u v. (u,v,z)\<in>set H.input)" for z
  proof
    assume "z\<in>set raw"
    then obtain i where i: "i<length raw" "z=raw!i" by (auto simp: in_set_conv_nth)
    have "i\<in>set (concat (map (out_edges (st True)) [0..<N]))"
      unfolding csr_flat[OF H.rows] using i(1) H.rows by (simp add: csr_def)
    then obtain u where u: "u<N" "i\<in>set(out_edges (st True) u)" by auto
    show "\<exists>u v. (u,v,z)\<in>set H.input" unfolding in_arcs using u i(2) by blast
  next
    assume "\<exists>u v. (u,v,z)\<in>set H.input"
    then obtain u i where i: "u<N" "i\<in>set(out_edges (st True) u)" "z=raw!i" by (auto simp: in_arcs)
    have "i<length raw" using H.rows out_edges_bound[OF H.rows i(1,2)] by (simp add: csr_def)
    then show "z\<in>set raw" by (simp add: i nth_mem)
  qed
  have shift: "(-2 \<le> (z::int)) = (0\<le>z+2)" for z by arith
  have eq: "list_all (\<lambda>z. -2 \<le> z) H.scaled = (\<forall>z\<in>set raw. 0 \<le> H.G.a*z+2)"
    by (simp add: list_all_iff shift)
  show ?thesis unfolding eq
  proof
    assume a: "\<forall>z\<in>set raw. 0 \<le> H.G.a*z+2"
    show "\<forall>(u,v,z)\<in>set H.input. 0 \<le> H.G.a*z+2"
      by (intro ballI, clarify, rule a[rule_format], subst raw, blast)
  next
    assume a: "\<forall>(u,v,z)\<in>set H.input. 0 \<le> H.G.a*z+2"
    show "\<forall>z\<in>set raw. 0 \<le> H.G.a*z+2"
    proof (intro ballI)
      fix z assume "z\<in>set raw"
      then obtain u v where e: "(u,v,z)\<in>set H.input" unfolding raw by blast
      show "0\<le>H.G.a*z+2" using a[rule_format, OF e] by simp
    qed
  qed
qed

lemma result_by_test:
  "result_price = (if list_all (\<lambda>z. -2 \<le> z) H.scaled then Some (\<lambda>_.0) else scaled_run)"
proof -
  have res: "H.G.result grid_tagged = (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2
               then (Some (\<lambda>_.0),[]) else H.G.scaled_answer grid_tagged)"
    by (rule H.G.result_def, rule grid_sound, assumption, rule grid_complete, assumption+)
  show ?thesis unfolding res direct_test by (simp add: E)
qed

end

context scale_machine
begin

definition prepared_price where
  "prepared_price state \<longleftrightarrow> (case state of (ok,q) \<Rightarrow>
    if ok then (\<exists>p. q=H.price p \<and> result_price=Some p \<and> (\<forall>u<N. mag (p u) \<le> M))
          else length q=N \<and> result_price=None)"

lemma idle_price:
  assumes "list_all (\<lambda>z. -2 \<le> z) H.scaled"
  shows "prepared_price (True,replicate N 0)"
  unfolding prepared_price_def prod.case if_True
  by (rule exI[of _ "\<lambda>_.0"]) (simp add: result_by_test assms map_replicate_const)

lemma loop_price:
  assumes "\<not>list_all (\<lambda>z. -2 \<le> z) H.scaled" "scale_inv round_count state"
  shows "prepared_price state"
proof (cases state)
  case (Pair ok q)
  have res: "result_price = scaled_run" by (simp only: result_by_test if_not_P[OF assms(1)])
  show ?thesis
  proof (cases ok)
    case False then show ?thesis using assms(2) by (simp add: Pair scale_inv_def prepared_price_def res)
  next
    case True
    have a: "ok = True" using True by simp
    have z: "round_count-round_count=0" by simp
    obtain p where p: "q=H.price p" "prices round_count p" "Some p=scaled_run"
      using assms(2) unfolding Pair scale_inv_def prod.case a if_True z S.run_eqs(1) fst_conv
      by blast
    have all: "\<forall>u<N. mag (p u) \<le> M" by (intro allI impI, rule prices_bound[OF order_refl p(2)], assumption)
    show ?thesis unfolding prepared_price_def Pair prod.case a if_True
      by (rule exI[of _ p], intro conjI p(1) all, simp only: res p(3))
  qed
qed

lemma finish_weights:
  assumes "z\<in>set raw" shows "mag (H.G.a*z) \<le> M"
  by (rule scaled_bound(2)[OF order_trans[OF mag_list_elem[OF assms] sizes(2)]])

lemma finish_input:
  assumes got: "result_price=Some p" and small: "\<forall>u<N. mag (p u) \<le> M"
  shows "wdpre TYPE('l) M N (st True) (to True) H.scaled (H.price p)"
proof -
  have nonneg: "0\<le>red (to True) H.scaled (H.price p) u e" if i: "u<N" "e\<in>set(out_edges (st True) u)" for u e
  proof -
    have edge: "(u,to True!e,red (to True) H.scaled (H.price p) u e)\<in>set(rarcs N (st True) (to True) H.scaled (H.price p))"
      unfolding in_rarcs using i by blast
    show ?thesis by (rule H.G.final_lengths[OF grid_sound grid_complete got edge[unfolded H.heap_lengths]])
  qed
  have csr: "csr N (st True) (to True) H.scaled" using H.rows by (simp add: csr_def)
  have pre: "nonnegative_csr N (st True) (to True) H.scaled (H.price p)"
    using nonneg csr npos by (simp add: nonnegative_csr_def)
  have sc: "\<bar>H.scaled!e\<bar> \<le> int M" if i: "e<length (to True)" for e
  proof -
    have e: "e<length raw" using i H.rows by (simp add: csr_def)
    have a: "\<bar>H.G.a * (raw!e)\<bar> \<le> int M" using finish_weights[OF nth_mem[OF e]] unfolding mag_int_le abs_le_iff by arith
    show ?thesis by (simp only: nth_map[OF e] a)
  qed
  have pr: "\<bar>H.price p!u\<bar> \<le> int M" if "u<N" for u
    using small[rule_format, OF that] unfolding mag_int_le
    by (simp only: nth_map length_upt diff_zero that nth_upt zero_less_diff zero_le add_0_left abs_le_iff; arith)
  have size: "(N+4)*(M+2) < max_snat LENGTH('l)"
    using fits(1) unfolding distrib_right distrib_left mult.assoc by linarith
  show ?thesis unfolding wdpre_def using pre size sc pr fits(2) rows_full by simp
qed

end

context scale_machine
begin

lemma finish_keys:
  assumes pre: "wdpre TYPE('l) M N (st True) (to True) H.scaled (H.price p)"
    and run: "drun N (st True) (to True) H.scaled (H.price p)=Some (lab,fin,[])"
  shows "length lab=N" "\<And>u. u<N \<Longrightarrow> mag (lab!u) \<le> (N+2)*(M+2)"
proof -
  note pos = wdpre_facts(1)[OF pre]
  let ?E="rarcs N (st True) (to True) H.scaled (H.price p)"
  obtain a b where d: "drun N (st True) (to True) H.scaled (H.price p)=Some (a,b,[])"
    "dinv N (st True) (to True) H.scaled (H.price p) (a,b,[])" by (rule drun_final_unbounded[OF pos])
  have inv: "dinv N (st True) (to True) H.scaled (H.price p) (lab,fin,[])" using d run by auto
  show "length lab=N" by (rule dinv_facts(1)[OF inv])
  fix u assume u: "u<N"
  interpret R: residue_graph H.input N T p H.G.a H.G.g by (rule H.G.residue_model)
  obtain path where path: "is_arc_walk H.input 0 path u" using H.G.reach[OF u] unfolding reachable_def by blast
  have live: "reachable ?E 0 u" unfolding reachable_def H.heap_lengths by (rule exI, rule R.forward[OF path, THEN conjunct1])
  have flag: "fin!u" using dijkstra_final_unbounded(1)[OF pos inv u] live by blast
  show "mag (lab!u) \<le> (N+2)*(M+2)" by (rule tight_key_bound[OF pre dijkstra_final_unbounded(2)[OF pos inv u flag] u])
qed

lemma finish_decode:
  assumes pre: "wdpre TYPE('l) M N (st True) (to True) H.scaled (H.price p)"
    and run: "drun N (st True) (to True) H.scaled (H.price p)=Some (lab,fin,[])"
    and small: "\<forall>u<N. mag (p u) \<le> M"
  shows "wfinish_decode TYPE('l) N shift_count H.G.saved H.G.g lab (H.price p) representatives \<le>
     SPECT (emb (\<lambda>x. x=(replicate N True,map (decode_one p lab) [0..<N])) (lift_acost ((19*N+4) *m Kpub_finish0)))"
proof -
  note keys = finish_keys[OF pre run]
  let ?d = "(lab,H.price p,representatives)"
  let ?par = "(shift_count,H.G.saved,H.G.g,H.price p!0,representatives!0)"
  have pm: "mag (p u) \<le> M" if "u<N" for u using that small by auto
  have tm: "mag (T u) \<le> M" if "u<N" for u using sizes(4)[OF that] price_base(1)[of N Y] by linarith
  have g: "mag H.G.g \<le> M" "0<H.G.g"
    using nrounds(3) price_base(1)[of N Y] by (simp only: mag_pow2_int, arith)
  have sb: "shift_count < LENGTH('l)" "H.G.saved < LENGTH('l)"
    by (rule shift_fits[OF scale_shifts(5)], rule shift_fits[OF scale_shifts(6)])
  have ok: "wfinish_decode_fit TYPE('l) ?d ?par i" if i: "i<N" for i
  proof -
    note x = decode_room[OF fits(1) keys(2)[OF i] pm[OF i] pm[OF npos] tm[OF i] tm[OF npos] g sb(1)]
    show ?thesis unfolding wfinish_decode_fit_def prod.case Let_def
      by (simp add: npos i keys(1) sb scale_div_pow2_def x[unfolded scale_div_pow2_def])
  qed
  have eq: "map (wfinish_decoded ?d ?par) [0..<N] = map (decode_one p lab) [0..<N]"
  proof -
    interpret R: residue_graph H.input N T p H.G.a H.G.g by (rule H.G.residue_model)
    show ?thesis by (rule map_cong[OF refl]) (simp add: wfinish_decoded_def Let_def scale_div_pow2_def R.decode_def npos)
  qed
  have len: "0<length (H.price p)" "0<length representatives" using npos by simp_all
  show ?thesis by (rule wfinish_decode_K[OF fits(4) len ok, unfolded eq])
qed

end

end
