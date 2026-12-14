section \<open>Timed search steps on a dynamic stack and two scratch arrays\<close>
theory Cycle_Step_W
  imports "Mikan_Cycle_Search.Cycle_Search" "Mikan_Front_Prepare.Front_Prepare_W" "Mikan_Pad_Rows.Pad_Rows_W"
begin
hide_const (open) Correctness.cost

type_synonym scan_rows = "nat list \<times> nat list \<times> int list"
abbreviation "scan_rows_assn TY \<equiv> wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a mlab_assn TY"
abbreviation "search_state_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY"

definition wseek_push :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_push TY s v xs tags cur = doN {
     d \<leftarrow> mop_dlen xs;
     ASSERT (d + 1 < max_snat LENGTH('l));
     i \<leftarrow> SPECc2 ''add'' (+) d 1;
     ASSERT (length xs + length xs + 1 < max_snat LENGTH('l));
     xs \<leftarrow> mop_dpush xs v;
     tags \<leftarrow> mop_array_upd tags v i;
     RETURN (0,s,xs,tags,cur) }"

definition wseek_root :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_root TY s xs tags cur = doN {
     z \<leftarrow> mop_array_nth tags s;
     ASSERT (s+1 < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''add'' (+) s 1;
     fresh \<leftarrow> SPECc2 ''icmp_eq'' (=) z 0;
     MIf fresh (wseek_push TY t s xs tags cur) (RETURN (0,t,xs,tags,cur)) }"

definition wseek_next :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_next TY s xs tags cur u e = doN {
     ASSERT (e+1 < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''add'' (+) e 1;
     cur \<leftarrow> mop_array_upd cur u t;
     RETURN (0,s,xs,tags,cur) }"

definition wseek_link :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
     \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_link TY sent s xs tags cur u e v z = doN {
     done \<leftarrow> SPECc2 ''icmp_eq'' (=) z sent;
     MIf done (wseek_next TY s xs tags cur u e) (doN {
       fresh \<leftarrow> SPECc2 ''icmp_eq'' (=) z 0;
       MIf fresh (wseek_push TY s v xs tags cur) (RETURN (z,s,xs,tags,cur)) }) }"

definition wseek_scan :: "'l::len2 itself \<Rightarrow> scan_rows \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
      \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_scan TY rows cut sent s xs tags cur u e = (case rows of (dst,ids,cs) \<Rightarrow> doN {
     id \<leftarrow> mop_array_nth ids e;
     c \<leftarrow> mop_array_nth cs id;
     good \<leftarrow> SPECc2 ''icmp_slt'' (<) c cut;
     MIf good (doN {
       v \<leftarrow> mop_array_nth dst e;
       z \<leftarrow> mop_array_nth tags v;
       wseek_link TY sent s xs tags cur u e v z })
       (wseek_next TY s xs tags cur u e) })"

definition wseek_top :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> scan_rows \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
      \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_top TY start rows cut sent s xs tags cur = doN {
     u \<leftarrow> mop_dlast xs;
     ASSERT (u+1 < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''add'' (+) u 1;
     lim \<leftarrow> mop_array_nth start t;
     e \<leftarrow> mop_array_nth cur u;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) e lim;
     MIf empty (doN {
       xs \<leftarrow> mop_dpop xs;
       tags \<leftarrow> mop_array_upd tags u sent;
       RETURN (0,s,xs,tags,cur) })
       (wseek_scan TY rows cut sent s xs tags cur u e) }"

definition wseek_iteration :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> scan_rows \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat
     \<Rightarrow> search_state \<Rightarrow> (search_state,ecost) nrest" where
  "wseek_iteration TY start rows cut sent i state =
    (case state of (j,s,xs,tags,cur) \<Rightarrow> doN {
      run \<leftarrow> SPECc2 ''icmp_eq'' (=) j 0;
      MIf run (doN {
        d \<leftarrow> mop_dlen xs;
        empty \<leftarrow> SPECc2 ''icmp_eq'' (=) d 0;
        MIf empty (wseek_root TY s xs tags cur) (wseek_top TY start rows cut sent s xs tags cur) })
        (RETURN (j,s,xs,tags,cur)) })"

sepref_register "wseek_push TYPE('l::len2)"
   "wseek_root TYPE('l::len2)"
   "wseek_next TYPE('l::len2)"
   "wseek_link TYPE('l::len2)"
   "wseek_scan TYPE('l::len2)"
   "wseek_top TYPE('l::len2)"
   "wseek_iteration TYPE('l::len2)"

sepref_def wseek_push_impl is "uncurry4 (PR_CONST (wseek_push TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a
      (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_push_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_root_impl is "uncurry3 (PR_CONST (wseek_root TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a
      (wbcv TYPE('l))\<^sup>d \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_root_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_next_impl is "uncurry5 (PR_CONST (wseek_next TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a
      (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_next_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_link_impl is "uncurry8 (PR_CONST (wseek_link TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a
      (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_link_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_scan_impl is "uncurry8 (PR_CONST (wseek_scan TYPE('l::len2)))"
  :: "(scan_rows_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a
      (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_scan_def
  by sepref_solver

sepref_def wseek_top_impl is "uncurry7 (PR_CONST (wseek_top TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (scan_rows_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a
      (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcv TYPE('l))\<^sup>d \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_top_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wseek_iteration_impl is "uncurry5 (PR_CONST (wseek_iteration TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (scan_rows_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (search_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a search_state_assn TYPE('l)"
  unfolding PR_CONST_def wseek_iteration_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kseek :: "(char list,nat) acost" where
  "Kseek = Kpd0 + (Kpad + (cost ''add'' 1 + (cost ''icmp_slt'' 1 + cost ''mul'' 1)))"

lemma seek_parts: "Kpd0 \<le> Kseek" "Kpad \<le> Kseek" "cost ''add'' 1 \<le> Kseek"
    "cost ''icmp_slt'' 1 \<le> Kseek" "cost ''mul'' 1 \<le> Kseek"
  unfolding Kseek_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kseek: "wfR2 Kseek" by (simp add: Kseek_def wfR2_Kpd0 wfR2_Kpad)

lemmas seek_pd = acost_le_trans_nat[OF _ seek_parts(1)]
lemmas seek_pd_mult = costmult_mono_right[OF seek_parts(1)]
lemmas seek_eq = specc2_K[OF seek_pd[OF Kpd0_parts(2)]]
lemmas seek_add = specc2_K[OF seek_parts(3)]
lemmas seek_lt = specc2_K[OF seek_parts(4)]
lemmas seek_if = mif_K[OF _ _ seek_pd[OF Kpd0_parts(3)]]
lemmas seek_nth = nth_K[OF _ seek_pd[OF Kpd0_parts(6)]]
lemmas seek_upd = spec_oneK[OF array_upd_spec seek_pd[OF Kpd0_parts(7)]]
lemmas seek_push = spec_weaken[OF wpd_dpush_K seek_pd_mult]
lemmas seek_last = spec_weaken[OF wpd_dlast_K seek_pd_mult]
lemmas seek_pop = spec_weaken[OF wpd_dpop_K seek_pd_mult]

abbreviation "seek_cost P k \<equiv> SPECT (emb P (lift_acost (k *m Kseek)))"

locale seek_machine = cycle_search N st to eid ef et cs cut R
  for N st to eid ef et cs cut R +
  fixes TY :: "'l::len2 itself"
  assumes seek_room: "3*N+length ef+1 < max_snat LENGTH('l)"
begin

abbreviation "search_rows \<equiv> (to True,eid True,cs)"

lemma seek_push_bound:
  assumes a: "stack_ok xs tags" and v: "v<N"
  shows "wseek_push TYPE('l) s v xs tags cur \<le>
    seek_cost (\<lambda>r. r=(0,s,xs@[v],tags[v:=Suc(length xs)],cur)) 3"
proof -
  have l: "length xs + 1 < max_snat LENGTH('l)" "length xs + length xs + 1 < max_snat LENGTH('l)"
    using stack_facts(4)[OF a] seek_room by linarith+
  have m: "v<length tags" using stack_facts(1)[OF a] v by simp
  show ?thesis unfolding wseek_push_def mop_dlen_bind
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF l(1)])
     apply (rule spec_bindK[OF seek_add], hypsubst)
     apply (rule spec_assertK[OF l(2)])
     apply (rule spec_bindK[OF seek_push], hypsubst)
     apply (rule spec_bindK[OF seek_upd[OF m]], hypsubst)
     apply (rule spec_retK[where n=0], simp)
    by simp
qed

lemma seek_root_bound:
  assumes a: "search_ok s [] tags cur" and b: "i+left s [] tags cur < fuel"
  shows "wseek_root TYPE('l) s [] tags cur \<le> seek_cost (search_inv (Suc i)) 7"
proof -
  have q: "stack_ok [] tags" using a by (simp add: search_ok_def)
  note s = next_root[OF a]
  have l: "s<length tags" "s+1 < max_snat LENGTH('l)" using s stack_facts(1)[OF q] seek_room by arith+
  show ?thesis unfolding wseek_root_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF seek_nth[OF l(1)]], hypsubst)
     apply (rule spec_assertK[OF l(2)])
     apply (rule spec_bindK[OF seek_add], hypsubst)
     apply (rule spec_bindK[OF seek_eq], hypsubst)
     apply (rule seek_if[where n=3])
      subgoal premises fresh
        by (rule spec_postK[OF seek_push_bound[OF q s]], hypsubst)
           (use inv_root[OF a b fresh] in simp)
     subgoal premises old
       by (rule spec_retK) (use inv_skip[OF a b old] in simp)
    by simp
qed

lemma seek_next_bound:
  assumes a: "search_ok s xs tags cur" and b: "i+left s xs tags cur < fuel"
    and ne: "xs\<noteq>[]" "u=last xs" and u: "u<N" "e=cur!u" "e<row_start (Suc u)"
    and pass: "(u,dest e)\<notin>R \<or> tags!(dest e)=finished"
  shows "wseek_next TYPE('l) s xs tags cur u e \<le> seek_cost (search_inv (Suc i)) 2"
proof -
  have c: "u<length cur" using a u(1) by (simp add: search_ok_def scans_def)
  have e: "e+1 < max_snat LENGTH('l)" using u row_bounds(2)[OF u(1)] seek_room by arith
  note p = inv_pass[OF a b ne u(3)[unfolded u(2)] pass[unfolded u(2)]]
  show ?thesis unfolding wseek_next_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF e])
     apply (rule spec_bindK[OF seek_add], hypsubst)
     apply (rule spec_bindK[OF seek_upd[OF c]], hypsubst)
     apply (rule spec_retK[where n=0], use p in \<open>simp add: u(2)\<close>)
    by simp
qed

lemma seek_link_bound:
  assumes a: "search_ok s xs tags cur" and b: "i+left s xs tags cur < fuel"
    and ne: "xs\<noteq>[]" "u=last xs" and u: "u<N" "e=cur!u" "e<row_start (Suc u)"
    and v: "v=dest e" "v<N" "(u,v)\<in>R"
  shows "wseek_link TYPE('l) finished s xs tags cur u e v (tags!v) \<le> seek_cost (search_inv (Suc i)) 7"
proof -
  have q: "stack_ok xs tags" and g: "scans cur" using a unfolding search_ok_def by auto
  have c: "e\<in>adj u" using g u by (auto simp: scans_def out_edges_def)
  have ch: "(last xs,v)\<in>chosen cur"
    using c v u ne(2) by (auto simp: chosen_def)
  show ?thesis unfolding wseek_link_def
    apply (rule spec_moreK, rule spec_bindK[OF seek_eq], hypsubst)
     apply (rule seek_if[where n=5])
      subgoal premises old
        by (rule spec_moreK[OF seek_next_bound[OF a b ne u]]) (use old v(1) in auto)
     subgoal premises live
       apply (rule spec_moreK, rule spec_bindK[OF seek_eq], hypsubst)
        apply (rule seek_if[where n=3])
         subgoal premises new
           by (rule spec_postK[OF seek_push_bound[OF q v(2)]], hypsubst, rule inv_push[OF a b v(2) new ch])
        subgoal premises active
          by (rule spec_retK, rule inv_hit[OF a ne(1) ch active live])
       by simp
    by simp
qed

lemma seek_scan_bound:
  assumes a: "search_ok s xs tags cur" and b: "i+left s xs tags cur < fuel"
    and ne: "xs\<noteq>[]" "u=last xs" and u: "u<N" "e=cur!u" "e<row_start (Suc u)"
  shows "wseek_scan TYPE('l) search_rows cut finished s xs tags cur u e \<le> seek_cost (search_inv (Suc i)) 13"
proof -
  have q: "stack_ok xs tags" and g: "scans cur" using a unfolding search_ok_def by auto
  have c: "e\<in>adj u" using g u by (auto simp: scans_def out_edges_def)
  note h = adj_limits[OF u(1) c]
  have l: "ident e < length cs" "dest e < length tags" using h(3,4) table stack_facts(1)[OF q] by simp_all
  note test = flag[OF u(1) c]
  show ?thesis unfolding wseek_scan_def prod.case
    apply (rule spec_moreK, rule spec_bindK[OF seek_nth[OF h(2)]], hypsubst)
     apply (rule spec_bindK[OF seek_nth[OF l(1)]], hypsubst)
     apply (rule spec_bindK[OF seek_lt], hypsubst)
     apply (rule seek_if[where n="1+(1+7)"])
      subgoal premises good
        apply (rule spec_bindK[OF seek_nth[OF h(1)]], hypsubst)
        apply (rule spec_bindK[OF seek_nth[OF l(2)]], hypsubst)
        by (rule seek_link_bound[OF a b ne u refl h(3)]) (use test good in simp)
     subgoal premises bad
       by (rule spec_moreK[OF seek_next_bound[OF a b ne u]]) (use bad test in auto)
    by simp
qed

lemma seek_top_bound:
  assumes a: "search_ok s xs tags cur" and b: "i+left s xs tags cur < fuel" and ne: "xs\<noteq>[]"
  shows "wseek_top TYPE('l) (st True) search_rows cut finished s xs tags cur \<le> seek_cost (search_inv (Suc i)) 19"
proof -
  let ?u = "last xs"
  have q: "stack_ok xs tags" and g: "scans cur" using a unfolding search_ok_def by auto
  have u: "?u<N" by (rule stack_position[OF q last_in_set[OF ne]])
  have l: "?u<length tags" "?u<length cur" "?u+1<length (st True)"
      "?u+1<max_snat LENGTH('l)" using u stack_facts(1)[OF q] g csr(1)[of True] seek_room
      unfolding scans_def by arith+
  have z: "cur!?u\<le>row_start (Suc ?u)" using g u unfolding scans_def by auto
  show ?thesis unfolding wseek_top_def
    apply (rule spec_moreK, rule spec_bindK[OF seek_last[OF ne]], hypsubst)
     apply (rule spec_assertK[OF l(4)])
     apply (rule spec_bindK[OF seek_add], hypsubst)
     apply (rule spec_bindK[OF seek_nth[OF l(3)]], hypsubst)
     apply (rule spec_bindK[OF seek_nth[OF l(2)]], hypsubst)
     apply (rule spec_bindK[OF seek_eq], hypsubst)
     apply (rule seek_if[where n=13])
      subgoal premises exhausted
        apply (rule spec_moreK, rule spec_bindK[OF seek_pop[OF ne]], hypsubst)
         apply (rule spec_bindK[OF seek_upd[OF l(1)]], hypsubst)
         apply (rule spec_retK[where n=0], rule inv_leave[OF a b ne])
         using exhausted by simp_all
     subgoal premises open_row
       by (rule seek_scan_bound[OF a b ne refl u refl]) (use open_row z in auto)
    by simp
qed

lemma seek_iteration_bound:
  assumes iv: "search_inv i state"
  shows "wseek_iteration TYPE('l) (st True) search_rows cut finished i state \<le> seek_cost (search_inv (Suc i)) 23"
proof -
  obtain j s xs tags cur where eq: "state=(j,s,xs,tags,cur)" by (cases state)
  show ?thesis unfolding eq wseek_iteration_def prod.case mop_dlen_bind
    apply (rule spec_moreK, rule spec_bindK[OF seek_eq], hypsubst)
     apply (rule seek_if[where n="1+(19+1)"])
      subgoal premises zero
      proof -
        have a: "search_ok s xs tags cur" and b: "i+left s xs tags cur < fuel"
          using iv eq zero by (simp_all add: search_inv_def)
        show ?thesis
          apply (rule spec_bindK[OF seek_eq], hypsubst)
          apply (rule seek_if[where n=19])
           subgoal premises empty
           proof -
             have x: "xs=[]" using empty by simp
             show ?thesis unfolding x by (rule spec_moreK[OF seek_root_bound[OF a[unfolded x] b[unfolded x]]]) simp
           qed
          by (rule seek_top_bound[OF a b]) simp
      qed
     by (rule spec_retK, use iv eq in \<open>simp add: search_inv_def\<close>) simp
qed

end

end
