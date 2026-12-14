section \<open>Linear time for an array of cycle edge indices\<close>
theory Cycle_Find_W
  imports "Mikan_Cycle_Step.Cycle_Step_W" "Mikan_Cycle_Probe.Cycle_Probe_W"
begin
hide_const (open) Correctness.cost

definition wseek_run :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> scan_rows \<Rightarrow> int
     \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_run TY n sent fuel start rows cut = doN {
     xs \<leftarrow> mop_dempty (snat_assn' TY) TY;
     tags \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     cur \<leftarrow> wpad_nat TY start sent sent 0;
     wfor TY 0 fuel (wseek_iteration TY start rows cut sent) (0,0,xs,tags,cur) }"

definition wseek_map :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat list,ecost) nrest" where
  "wseek_map TY ids xs cur b d = nmap TY (snat_assn' TY) 0 d (\<lambda>i. doN {
      ASSERT (b+i<max_snat LENGTH('l));
      j \<leftarrow> SPECc2 ''add'' (+) b i;
      u \<leftarrow> mop_dnth xs j;
      e \<leftarrow> mop_array_nth cur u;
      mop_array_nth ids e })"

definition wseek_emit :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> search_state \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wseek_emit TY ids state = (case state of (j,s,xs,tags,cur) \<Rightarrow> doN {
     ASSERT (1\<le>j);
     b \<leftarrow> SPECc2 ''sub'' (-) j 1;
     t \<leftarrow> mop_dlen xs;
     ASSERT (b\<le>t);
     d \<leftarrow> SPECc2 ''sub'' (-) t b;
     out \<leftarrow> wseek_map TY ids xs cur b d;
     vforget xs;
     mop_free tags;
     mop_free cur;
     RETURN (d,out) })"

definition wseek_find :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> scan_rows \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wseek_find TY n m start rows = doN {
     ASSERT (3<max_snat LENGTH('l) \<and> 3*n+m+1 < max_snat LENGTH('l));
     sent \<leftarrow> SPECc2 ''add'' (+) n 1;
     triple \<leftarrow> SPECc2 ''mul'' (*) 3 n;
     work \<leftarrow> SPECc2 ''add'' (+) triple m;
     fuel \<leftarrow> SPECc2 ''add'' (+) work 1;
     ASSERT (2\<le>triple);
     b \<leftarrow> SPECc2 ''sub'' (-) triple 2;
     cut \<leftarrow> wint b;
     state \<leftarrow> wseek_run TY n sent fuel start rows cut;
     (case rows of (dst,ids,cs) \<Rightarrow> wseek_emit TY ids state) }"

sepref_register "wseek_run TYPE('l::len2)"
   "wseek_map TYPE('l::len2)"
   "wseek_emit TYPE('l::len2)"
   "wseek_find TYPE('l::len2)"

sepref_def wseek_run_impl is "uncurry5 (PR_CONST (wseek_run TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wbcv TYPE('l))\<^sup>k *\<^sub>a (scan_rows_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_run_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_map_impl is "uncurry4 (PR_CONST (wseek_map TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wseek_map_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_emit_impl is "uncurry (PR_CONST (wseek_emit TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (search_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wseek_emit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_find_impl is "uncurry3 (PR_CONST (wseek_find TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a
      (scan_rows_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wseek_find_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kfind :: "(char list,nat) acost" where
  "Kfind = Kseek + map_charge (4 *m Kseek)"

lemma find_parts: "Kseek \<le> Kfind" "map_charge (4 *m Kseek) \<le> Kfind"
  unfolding Kfind_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kfind: "wfR2 Kfind"
  unfolding Kfind_def by (simp add: wfR2_Kseek map_charge_wf wfR2_costmult)

lemmas find_base = costmult_mono_right[OF find_parts(1)]
lemmas find_add = spec_weaken[OF seek_add find_base]
lemmas find_mul = spec_weaken[OF specc2_K[OF seek_parts(5)] find_base]
lemmas find_sub = spec_weaken[OF specc2_K[OF seek_pd[OF Kpd0_parts(4)]] find_base]

lemma seek_dnth: "j<length xs \<Longrightarrow> mop_dnth xs j \<le> seek_cost (\<lambda>v. v=xs!j) 1"
  by (rule spec_oneK[OF _ seek_pd[OF Kpd0_parts(6)]]) (simp add: mop_dnth_def)

context seek_machine
begin

lemma seek_limits:
  "N < max_snat LENGTH('l)" "finished < max_snat LENGTH('l)" "3 < max_snat LENGTH('l)"
  using npos seek_room by linarith+

lemma seek_run:
  "wseek_run TYPE('l) N finished fuel (st True) search_rows cut \<le>
     seek_cost (search_inv fuel) (1 + (N+1 + (2*finished+1 + (24*fuel+1))))"
proof -
  have paid: "23 *m Kseek + for_it_cost \<le> (23+1) *m Kseek"
    unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl seek_pd[OF Kpd0_parts(11)]])
  have lp: "wfor TYPE('l) 0 fuel (wseek_iteration TYPE('l) (st True) search_rows cut finished)
       (0,0,[],replicate N 0,st True) \<le>
    seek_cost (search_inv fuel) (sum_list (map (\<lambda>_. 23+1) [0..<fuel])+1)"
    by (rule wfor_nrule[where I=search_inv and C="\<lambda>_. 23 *m Kseek", OF zero_le seek_room inv_initial])
       (rule wfR2_costmult[OF wfR2_Kseek], rule seek_iteration_bound, assumption, rule paid,
        rule seek_pd[OF Kpd0_parts(12)])
  have sz: "finished+0=finished" by simp
  have copy: "wpad_nat TYPE('l) (st True) finished finished 0 \<le> seek_cost (\<lambda>x. x=st True) (2*finished+1)"
    using spec_weaken[OF pad_nat_bound[OF csr(1)[of True] sz seek_limits(2)] costmult_mono_right[OF seek_parts(2)]]
    by simp
  note dyn = spec_weaken[OF wpd_dempty_K seek_pd_mult]
  note alloc = spec_weaken[OF array_new_spec narray_new_K[OF seek_pd[OF Kpd0_parts(10)]]]
  show ?thesis unfolding wseek_run_def
    apply (rule spec_bindK[OF dyn], hypsubst)
    apply (rule spec_bindK[OF alloc], hypsubst)
    apply (rule spec_bindK[OF copy], hypsubst)
    using lp by (simp add: sum_list_triv mult.commute)
qed

lemma seek_map:
  assumes out: "cycle_output j xs cur"
  shows "wseek_map TYPE('l) (eid True) xs cur (j-1) (length xs-(j-1)) \<le>
    SPECT (emb (\<lambda>ys. id_cycle ys \<and> length ys=length xs-(j-1)) (lift_acost ((2*N+1) *m Kfind)))"
proof -
  note f = output_facts[OF out]
  let ?b = "j-1" and ?len = "length xs-(j-1)"
  let ?id = "\<lambda>u. ident (cur!u)"
  let ?select = "\<lambda>i. ?id (xs!(?b+i))"
  have m: "?len \<le> N" "?len < max_snat LENGTH('l)" using f(3) seek_limits(1) by arith+
  have eq: "map ?select [0..<?len] = map ?id (drop ?b xs)"
  proof -
    have "map ?select [0..<?len] = map (\<lambda>i. ?id (drop ?b xs ! i)) [0..<?len]"
      by (rule map_cong[OF refl]) (auto simp: nth_drop)
    then show ?thesis by (rule trans) (use map_nth_comp[of ?id "drop ?b xs"] in simp)
  qed
  have raw: "wseek_map TYPE('l) (eid True) xs cur ?b ?len \<le>
     SPECT (emb (\<lambda>r. r=map ?select [0..<?len]) (lift_acost ((2*?len+1) *m map_charge (4 *m Kseek))))"
  proof (unfold wseek_map_def, rule map_charge_rule[OF m(2) wfR2_costmult[OF wfR2_Kseek]])
    fix i assume i: "i<?len"
    have k: "?b+i<length xs" "?b+i<max_snat LENGTH('l)" using i f(3) seek_limits(1) by arith+
    have u: "xs!(?b+i) \<in> set (drop ?b xs)" using nth_mem[of i "drop ?b xs"] i by (simp add: nth_drop)
    have l: "xs!(?b+i) < length cur" "cur!(xs!(?b+i)) < length (eid True)"
      using f(4) f(5)[OF u] by auto
    show "doN {ASSERT (?b+i<max_snat LENGTH('l)); x \<leftarrow> SPECc2 ''add'' (+) ?b i;
        v \<leftarrow> mop_dnth xs x; e \<leftarrow> mop_array_nth cur v; mop_array_nth (eid True) e}
      \<le> seek_cost (\<lambda>x. x=?select i) 4"
      apply (rule spec_moreK, rule spec_assertK[OF k(2)])
       apply (rule spec_bindK[OF seek_add], hypsubst)
       apply (rule spec_bindK[OF seek_dnth[OF k(1)]], hypsubst)
       apply (rule spec_bindK[OF seek_nth[OF l(1)]], hypsubst)
       apply (rule seek_nth[OF l(2)])
      by simp
  qed
  show ?thesis
    apply (rule spec_moreK, rule spec_postK[OF spec_weaken[OF raw costmult_mono_right[OF find_parts(2)]]])
     apply (hypsubst, rule conjI, unfold eq, rule f(6), simp)
    using m(1) by arith
qed

lemma seek_emit:
  assumes inv: "search_inv fuel state"
  shows "wseek_emit TYPE('l) (eid True) state \<le>
    SPECT (emb (\<lambda>(d,ys). id_cycle ys \<and> length ys=d) (lift_acost ((1+(1+(2*N+1))) *m Kfind)))"
proof -
  obtain j s xs a cur where eq: "state=(j,s,xs,a,cur)" by (cases state)
  note out = inv_finished[OF inv[unfolded eq]]
  have k: "1\<le>j" "j-1\<le>length xs" using output_facts(1,2)[OF out] by arith+
  show ?thesis unfolding eq wseek_emit_def prod.case mop_dlen_bind wpub_vforget_ret mop_free_def
    nres_bind_left_identity f_nres_bind_right_identity nres_bind_right_identity
    apply (rule spec_assertK[OF k(1)])
    apply (rule spec_bindK[OF find_sub], hypsubst)
    apply (rule spec_assertK[OF k(2)])
    apply (rule spec_bindK[OF find_sub], hypsubst)
    apply (rule spec_bindK[OF seek_map[OF out], where b=0, unfolded add_0_right])
    by (rule spec_retK, simp only: prod.case)
qed

theorem find_bound:
  assumes limit: "cut=3*int N-2"
  shows "wseek_find TYPE('l) N arc_count (st True) search_rows \<le>
    SPECT (emb (\<lambda>(d,ys). id_cycle ys \<and> length ys=d) (lift_acost ((100*(N+arc_count+1)) *m Kfind)))"
proof -
  have a: "3<max_snat LENGTH('l) \<and> fuel < max_snat LENGTH('l)" using seek_limits(3) seek_room by simp
  have b: "2\<le>3*N" using npos by arith
  have c: "int (3*N-2) = cut" using b by (simp add: limit of_nat_diff)
  note run = spec_weaken[OF seek_run find_base]
  have fin: "N+1=finished" by simp
  show ?thesis unfolding wseek_find_def wint_def prod.case nres_bind_left_identity
    apply (rule spec_moreK, rule spec_assertK[OF a])
     apply (rule spec_bindK[OF find_add], hypsubst)
     apply (rule spec_bindK[OF find_mul], hypsubst)
     apply (rule spec_bindK[OF find_add], hypsubst)
     apply (rule spec_bindK[OF find_add], hypsubst)
     apply (rule spec_assertK[OF b])
     apply (rule spec_bindK[OF find_sub], hypsubst)
     apply (simp only: c fin)
     apply (rule spec_bindK[OF run], rule seek_emit, assumption)
    by arith
qed

lemmas find_llvm = llvm_costed_refinement[OF
  wseek_find_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] find_bound]

end

end
