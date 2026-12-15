section \<open>A budgeted queue scan in front of the solver\<close>
theory Public_Precheck_W
  imports Queue_Certificate "Mikan_Scaling.Compact_Solver_W" "Mikan_Input.Front_Volume_W"
begin
hide_const (open) Correctness.cost

text \<open>Before the solver runs, a first-in first-out label-correcting scan from the source
  tries to settle the input cheaply. It is the queue probe of the reference solver, with the
  same budget: it may examine at most 4m arcs in total, and it gives up as soon as the next
  row would exceed what is left. When the queue drains, the labels certify themselves
  (\<open>scan_certificate\<close>) and the program returns them; otherwise it frees its arrays and
  the solver starts. On many ordinary inputs, random graphs among them, the queue drains
  well inside the budget.

  The queue is an array of 4m + 1 slots without wrap-around: the source takes the first
  slot, and every later push follows an improvement found by an examined arc. Every label
  is the weight of a walk of at most 4m arcs, so its absolute value stays below 4m times
  the largest absolute weight (\<open>public_max\<close> reserves this room).\<close>

type_synonym wqc_in = "nat \<times> bool list \<times> int list \<times> bool list \<times> nat list"
type_synonym wqc_rows = "(nat \<times> int) list option list"
type_synonym wqc_st = "nat \<times> nat \<times> bool \<times> wqc_in \<times> wqc_rows"

abbreviation "wqc_in_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a mlab_assn TY
  \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a cpnat_assn TY"
abbreviation "wqc_rows_assn TY \<equiv> eoarray_assn (darc_assn TY)"
abbreviation "wqc_st_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a bool1_assn
  \<times>\<^sub>a wqc_in_assn TY \<times>\<^sub>a wqc_rows_assn TY"

subsection \<open>The program\<close>

text \<open>The state of a row scan is the queue tail, the marks, the labels, the queued flags and
  the queue. \<open>wqc_push\<close> lowers the label of \<open>v\<close> to \<open>d\<close> and queues \<open>v\<close> unless it waits
  already.\<close>

definition wqc_push :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> wqc_in \<Rightarrow> (wqc_in,ecost) nrest" where
  "wqc_push TY v d st = (case st of (qt,mk,lab,qd,que) \<Rightarrow> doN {
     mk \<leftarrow> mop_array_upd mk v True;
     lab \<leftarrow> mop_array_upd lab v d;
     inq \<leftarrow> mop_array_nth qd v;
     MIf inq (RETURN (qt,mk,lab,qd,que)) (doN {
       qd \<leftarrow> mop_array_upd qd v True;
       que \<leftarrow> mop_array_upd que qt v;
       ASSERT (qt + 1 < max_snat LENGTH('l));
       qt \<leftarrow> SPECc2 ''add'' (+) qt 1;
       RETURN (qt,mk,lab,qd,que) }) })"

definition wqc_arc :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> (nat \<times> int) list \<Rightarrow> nat \<Rightarrow> wqc_in
    \<Rightarrow> (wqc_in,ecost) nrest" where
  "wqc_arc TY du row j st = (case st of (qt,mk,lab,qd,que) \<Rightarrow> doN {
     (v,z) \<leftarrow> mop_dnth row j;
     ASSERT (du + z \<in> sints LENGTH('l));
     d \<leftarrow> SPECc2 ''add'' (+) du z;
     seen \<leftarrow> mop_array_nth mk v;
     MIf seen
       (doN {
          lv \<leftarrow> mop_array_nth lab v;
          better \<leftarrow> SPECc2 ''icmp_slt'' (<) d lv;
          MIf better (wqc_push TY v d (qt,mk,lab,qd,que)) (RETURN (qt,mk,lab,qd,que)) })
       (wqc_push TY v d (qt,mk,lab,qd,que)) })"

text \<open>One step of the outer loop takes the head of the queue. If its row is longer than the
  budget left, the scan stops unsuccessfully; otherwise it pays for the row and relaxes every
  arc of it. The rows are borrowed from the array of rows and put back.\<close>

definition wqc_step :: "'l::len2 itself \<Rightarrow> wqc_st \<Rightarrow> (wqc_st,ecost) nrest" where
  "wqc_step TY q = (case q of (qh,r,ok,(qt,mk,lab,qd,que),adj) \<Rightarrow> doN {
     u \<leftarrow> mop_array_nth que qh;
     (row,adj) \<leftarrow> mop_oarray_extract adj u;
     len \<leftarrow> mop_dlen row;
     big \<leftarrow> SPECc2 ''icmp_slt'' (<) r len;
     MIf big
       (doN {
          adj \<leftarrow> mop_oarray_upd adj u row;
          RETURN (qh,r,False,(qt,mk,lab,qd,que),adj) })
       (doN {
          qd \<leftarrow> mop_array_upd qd u False;
          ASSERT (qh + 1 < max_snat LENGTH('l));
          qh \<leftarrow> SPECc2 ''add'' (+) qh 1;
          ASSERT (len \<le> r);
          r \<leftarrow> SPECc2 ''sub'' (-) r len;
          du \<leftarrow> mop_array_nth lab u;
          st \<leftarrow> wfor TY 0 len (wqc_arc TY du row) (qt,mk,lab,qd,que);
          adj \<leftarrow> mop_oarray_upd adj u row;
          RETURN (qh,r,ok,st,adj) }) })"

definition wqc_go :: "wqc_st \<Rightarrow> (bool,ecost) nrest" where
  "wqc_go q = (case q of (qh,r,ok,(qt,mk,lab,qd,que),adj) \<Rightarrow> doN {
     more \<leftarrow> SPECc2 ''icmp_slt'' (<) qh qt;
     SPECc2 ''and'' (\<and>) more ok })"

definition wpub_precheck :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (bool \<times> bool list \<times> int list,ecost) nrest" where
  "wpub_precheck TY n m s A = doN {
     adj \<leftarrow> wpub_bucket_w TY n m A;
     mk \<leftarrow> mop_array_new bool1_assn False n;
     mk \<leftarrow> mop_array_upd mk s True;
     lab \<leftarrow> wmsetup_labels TY n;
     qd \<leftarrow> mop_array_new bool1_assn False n;
     qd \<leftarrow> mop_array_upd qd s True;
     ASSERT (m + m < max_snat LENGTH('l));
     h \<leftarrow> SPECc2 ''add'' (+) m m;
     ASSERT (h + h < max_snat LENGTH('l));
     b \<leftarrow> SPECc2 ''add'' (+) h h;
     ASSERT (b + 1 < max_snat LENGTH('l));
     c \<leftarrow> SPECc2 ''add'' (+) b 1;
     que \<leftarrow> mop_array_new (snat_assn' TY) 0 c;
     que \<leftarrow> mop_array_upd que 0 s;
     (qh,r,ok,(qt,mk,lab,qd,que),adj) \<leftarrow>
       monadic_WHILEIT (\<lambda>_. True) wqc_go (wqc_step TY) (0,b,True,(1,mk,lab,qd,que),adj);
     wdown_free TY n adj;
     mop_free qd;
     mop_free que;
     RETURN (ok,mk,lab) }"

sepref_register "wqc_push TYPE('l::len2)" "wqc_arc TYPE('l::len2)" "wqc_step TYPE('l::len2)"
  wqc_go "wpub_precheck TYPE('l::len2)"

sepref_def wqc_push_impl is "uncurry2 (PR_CONST (wqc_push TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wqc_in_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wqc_in_assn TYPE('l)"
  unfolding PR_CONST_def wqc_push_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wqc_arc_impl is "uncurry3 (PR_CONST (wqc_arc TYPE('l::len2)))"
  :: "(sint_assn' TYPE('l))\<^sup>k *\<^sub>a (darc_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wqc_in_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wqc_in_assn TYPE('l)"
  unfolding PR_CONST_def wqc_arc_def
  by sepref

sepref_def wqc_go_impl is "wqc_go"
  :: "(wqc_st_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wqc_go_def
  by sepref

sepref_def wqc_step_impl is "PR_CONST (wqc_step TYPE('l::len2))"
  :: "(wqc_st_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wqc_st_assn TYPE('l)"
  unfolding PR_CONST_def wqc_step_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_precheck_impl is "uncurry3 (PR_CONST (wpub_precheck TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wpub_precheck_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>The scan as a function on lists\<close>

definition qc_rows :: "nat \<Rightarrow> arc list \<Rightarrow> (nat \<times> int) list list" where
  "qc_rows n A = bucket fst (\<lambda>(_,v,z). (v,z)) n A"

definition qc_win :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "qc_win que qh qt = map ((!) que) [qh..<qt]"

definition qc_push_m :: "nat \<Rightarrow> int \<Rightarrow> wqc_in \<Rightarrow> wqc_in" where
  "qc_push_m v d st = (case st of (qt,mk,lab,qd,que) \<Rightarrow>
     if qd ! v then (qt, mk[v:=True], lab[v:=d], qd, que)
     else (Suc qt, mk[v:=True], lab[v:=d], qd[v:=True], que[qt:=v]))"

definition qc_arc_m :: "int \<Rightarrow> nat \<times> int \<Rightarrow> wqc_in \<Rightarrow> wqc_in" where
  "qc_arc_m du p st = (case (p,st) of ((v,z),(qt,mk,lab,qd,que)) \<Rightarrow>
     if mk ! v \<and> \<not> du + z < lab ! v then (qt,mk,lab,qd,que)
     else qc_push_m v (du + z) (qt,mk,lab,qd,que))"

definition qc_more :: "wqc_st \<Rightarrow> bool" where
  "qc_more q = (case q of (qh,r,ok,(qt,mk,lab,qd,que),adj) \<Rightarrow> qh < qt \<and> ok)"

definition qc_len :: "nat \<Rightarrow> arc list \<Rightarrow> wqc_st \<Rightarrow> nat" where
  "qc_len n A q = (case q of (qh,r,ok,(qt,mk,lab,qd,que),adj) \<Rightarrow> length (qc_rows n A ! (que ! qh)))"

text \<open>The potential pays for the rest of the scan: three times the budget left (one for the
  arcs of a row, two for the pushes they may cause), the waiting vertices, and the one
  unsuccessful step that may end the scan.\<close>

definition qc_pot :: "nat \<Rightarrow> wqc_st \<Rightarrow> nat" where
  "qc_pot m q = (case q of (qh,r,ok,(qt,mk,lab,qd,que),adj) \<Rightarrow>
     15 * (3 * r + (qt - qh)) + (if ok then 15 * m + 14 else 0))"

definition qc_post :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool \<times> bool list \<times> int list \<Rightarrow> bool" where
  "qc_post n A s x = (case x of (hit,mk,lab) \<Rightarrow> length mk = n \<and> length lab = n \<and>
     (hit \<longrightarrow> correct_shortest_paths n A s (Distances (scan_labels mk lab))))"

definition precheck_time :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "precheck_time n m = 6 * n + 210 * m + 64"

lemma qc_sum_const: "sum_list (map (\<lambda>_. c) xs) = length xs * (c::nat)"
  by (induction xs) simp_all

lemma qc_sints: "\<bar>x\<bar> < int (max_snat LENGTH('l::len2)) \<Longrightarrow> x \<in> sints LENGTH('l)"
  by (simp add: min_sint_def max_sint_def max_snat_def abs_less_iff)

lemma qc_rows:
  assumes V: "valid_input n A s"
  shows "length (qc_rows n A) = n"
    "u < n \<Longrightarrow> qc_rows n A ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
proof -
  have E: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n" using V by (auto simp: valid_input_def list_all_iff)
  show "length (qc_rows n A) = n" unfolding qc_rows_def by (rule bucket_length)
  show "u < n \<Longrightarrow> qc_rows n A ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    unfolding qc_rows_def by (rule bucket_nth[OF E])
qed

lemma qc_row_arc:
  assumes V: "valid_input n A s" and u: "u < n" and p: "(v,z) \<in> set (qc_rows n A ! u)"
  shows "(u,v,z) \<in> set A"
  using p unfolding qc_rows(2)[OF V u] by auto

lemma qc_row_complete:
  assumes V: "valid_input n A s" and a: "(u,v,z) \<in> set A"
  shows "(v,z) \<in> set (qc_rows n A ! u)"
proof -
  have u: "u < n" using V a by (auto simp: valid_input_def list_all_iff)
  show ?thesis unfolding qc_rows(2)[OF V u] using a by force
qed

lemma qc_row_len:
  assumes V: "valid_input n A s" and u: "u < n"
  shows "length (qc_rows n A ! u) \<le> length A"
  unfolding qc_rows(2)[OF V u] by simp

lemma qc_row_head:
  assumes V: "valid_input n A s" and u: "u < n" and k: "k < length (qc_rows n A ! u)"
  shows "fst (qc_rows n A ! u ! k) < n"
proof -
  obtain v z where vz: "qc_rows n A ! u ! k = (v,z)" by (cases "qc_rows n A ! u ! k") blast
  have "(u,v,z) \<in> set A" using nth_mem[OF k] unfolding vz by (rule qc_row_arc[OF V u])
  then show ?thesis using V unfolding vz by (auto simp: valid_input_def list_all_iff)
qed

lemma qc_weight:
  assumes a: "(u,v,z) \<in> set A"
  shows "\<bar>z\<bar> \<le> int (mag A)"
proof -
  have "mag (u,v,z) \<le> mag A" by (rule mag_list_elem[OF a])
  then show ?thesis by (simp add: mag_prod_def nat_le_iff)
qed

lemma qc_win_pop: "qh < qt \<Longrightarrow> qc_win que qh qt = que ! qh # qc_win que (Suc qh) qt"
  unfolding qc_win_def by (simp add: upt_conv_Cons)

lemma qc_win_push:
  assumes "qh \<le> qt" "qt < length que"
  shows "qc_win (que[qt:=v]) qh (Suc qt) = qc_win que qh qt @ [v]"
proof -
  have "map ((!) (que[qt:=v])) [qh..<qt] = map ((!) que) [qh..<qt]"
    by (rule map_cong[OF refl]) (auto intro: nth_list_update_neq)
  then show ?thesis unfolding qc_win_def using assms by (simp add: upt_Suc_append)
qed

lemma qc_put_back:
  assumes "u < length R"
  shows "((map Some R)[u := None])[u := Some (R ! u)] = map Some R"
  by (rule nth_equalityI) (use assms in \<open>auto simp: nth_list_update\<close>)

subsection \<open>Invariants\<close>

text \<open>Between steps: the rows sit in their array; every marked label is the weight of a
  walk from the source; the waiting vertices are exactly the window of the queue, each
  once; a marked vertex that does not wait satisfies all its arcs; and every label is at
  most the number of arcs paid for so far times the largest weight.\<close>

definition qc_outer :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> wqc_st \<Rightarrow> bool" where
  "qc_outer n A s q \<longleftrightarrow> (case q of (qh,r,ok,(qt,mk,lab,qd,que),adj) \<Rightarrow>
     adj = map Some (qc_rows n A) \<and>
     length mk = n \<and> length lab = n \<and> length qd = n \<and> length que = 4 * length A + 1 \<and>
     qh \<le> qt \<and> r \<le> 4 * length A \<and> qt \<le> 1 + (4 * length A - r) \<and>
     (\<forall>i<length que. que ! i < n) \<and>
     distinct (qc_win que qh qt) \<and> (\<forall>v<n. qd ! v \<longleftrightarrow> v \<in> set (qc_win que qh qt)) \<and>
     (\<forall>v<n. qd ! v \<longrightarrow> mk ! v) \<and>
     attained A s mk lab \<and> mk ! s \<and> lab ! s \<le> 0 \<and>
     (\<forall>(w,v,z)\<in>set A. mk ! w \<and> \<not> qd ! w \<longrightarrow> mk ! v \<and> lab ! v \<le> lab ! w + z) \<and>
     (\<forall>v<n. mk ! v \<longrightarrow> \<bar>lab ! v\<bar> \<le> int ((4 * length A - r) * mag A)))"

text \<open>Inside the row of \<open>u\<close>, after \<open>j\<close> of its arcs: the arcs examined so far are satisfied
  against the label \<open>du\<close> that \<open>u\<close> had when it left the queue, and \<open>u\<close> keeps that label
  unless it waits again.\<close>

definition qc_inner :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wqc_in \<Rightarrow> bool" where
  "qc_inner n A s u du c qh qt0 j st \<longleftrightarrow> (case st of (qt,mk,lab,qd,que) \<Rightarrow>
     length mk = n \<and> length lab = n \<and> length qd = n \<and> length que = 4 * length A + 1 \<and>
     qh \<le> qt \<and> qt0 \<le> qt \<and> qt \<le> qt0 + j \<and>
     (\<forall>i<length que. que ! i < n) \<and>
     distinct (qc_win que qh qt) \<and> (\<forall>v<n. qd ! v \<longleftrightarrow> v \<in> set (qc_win que qh qt)) \<and>
     (\<forall>v<n. qd ! v \<longrightarrow> mk ! v) \<and>
     attained A s mk lab \<and> mk ! s \<and> lab ! s \<le> 0 \<and>
     (\<forall>(w,v,z)\<in>set A. w \<noteq> u \<and> mk ! w \<and> \<not> qd ! w \<longrightarrow> mk ! v \<and> lab ! v \<le> lab ! w + z) \<and>
     (\<forall>k<j. mk ! fst (qc_rows n A ! u ! k) \<and>
        lab ! fst (qc_rows n A ! u ! k) \<le> du + snd (qc_rows n A ! u ! k)) \<and>
     (\<not> qd ! u \<longrightarrow> lab ! u = du) \<and> mk ! u \<and>
     (\<forall>v<n. mk ! v \<longrightarrow> \<bar>lab ! v\<bar> \<le> int ((c + j) * mag A)))"

lemma qc_init:
  assumes V: "valid_input n A s"
  shows "qc_outer n A s (0, 4 * length A, True, (1, (replicate n False)[s:=True], replicate n 0,
     (replicate n False)[s:=True], (replicate (4 * length A + 1) 0)[0:=s]), map Some (qc_rows n A))"
proof -
  have s: "s < n" using V by (simp add: valid_input_def)
  let ?mk = "(replicate n False)[s:=True]" and ?que = "(replicate (4 * length A + 1) 0)[0:=s]"
  have w: "qc_win ?que 0 1 = [s]" by (simp add: qc_win_def)
  have mk: "\<And>v. v < n \<Longrightarrow> ?mk ! v \<longleftrightarrow> v = s" using s by (auto simp: nth_list_update)
  have att: "attained A s ?mk (replicate n 0)"
    unfolding attained_def
  proof (intro allI impI)
    fix v assume v: "v < length ?mk" "?mk ! v"
    then have "v = s" using mk by simp
    then show "\<exists>ws. is_arc_walk A s ws v \<and> walk_weight ws = replicate n 0 ! v"
      using v by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
  qed
  have q: "\<forall>i<length ?que. ?que ! i < n"
  proof (intro allI impI)
    fix i assume i: "i < length ?que"
    show "?que ! i < n" using s i by (cases "i = 0") (simp_all add: nth_list_update_neq)
  qed
  have c1: "length ?mk = n" "length (replicate n (0::int)) = n" "length ?que = 4 * length A + 1"
    by simp_all
  have c2: "(0::nat) \<le> 1" "4 * length A \<le> 4 * length A" "(1::nat) \<le> 1 + (4 * length A - 4 * length A)"
    by simp_all
  have c3: "distinct [s]" "\<forall>v<n. ?mk ! v \<longleftrightarrow> v \<in> set [s]" "\<forall>v<n. ?mk ! v \<longrightarrow> ?mk ! v"
    using mk by simp_all
  have c4: "?mk ! s" "replicate n (0::int) ! s \<le> 0" using s by simp_all
  have c5: "\<forall>(w,v,z)\<in>set A. ?mk ! w \<and> \<not> ?mk ! w \<longrightarrow>
      ?mk ! v \<and> replicate n (0::int) ! v \<le> replicate n 0 ! w + z" by blast
  have c6: "\<forall>v<n. ?mk ! v \<longrightarrow> \<bar>replicate n (0::int) ! v\<bar> \<le> int ((4 * length A - 4 * length A) * mag A)"
    by simp
  show ?thesis unfolding qc_outer_def prod.case w using c1 c2 c3 c4 c5 c6 att q by blast
qed

lemma qc_pop:
  assumes V: "valid_input n A s"
    and O: "qc_outer n A s (qh,r,ok,(qt,mk,lab,qd,que),adj)" and g: "qh < qt"
  defines "u \<equiv> que ! qh"
  assumes len: "length (qc_rows n A ! u) \<le> r"
  shows "u < n" "qh < length que" "u < length qd" "u < length lab"
    "adj = map Some (qc_rows n A)"
    "\<exists>ws. is_arc_walk A s ws u \<and> walk_weight ws = lab ! u"
    "\<bar>lab ! u\<bar> \<le> int ((4 * length A - r) * mag A)"
    "(4 * length A - r) + length (qc_rows n A ! u) \<le> 4 * length A"
    "qt + length (qc_rows n A ! u) \<le> 4 * length A + 1"
    "qc_inner n A s u (lab ! u) (4 * length A - r) (Suc qh) qt 0 (qt, mk, lab, qd[u:=False], que)"
proof -
  let ?B = "4 * length A"
  have I: "adj = map Some (qc_rows n A)" "length mk = n" "length lab = n" "length qd = n"
    "length que = ?B + 1" "qh \<le> qt" "r \<le> ?B" "qt \<le> 1 + (?B - r)"
    "\<forall>i<length que. que ! i < n" "distinct (qc_win que qh qt)"
    "\<forall>v<n. qd ! v \<longleftrightarrow> v \<in> set (qc_win que qh qt)" "\<forall>v<n. qd ! v \<longrightarrow> mk ! v"
    "attained A s mk lab" "mk ! s" "lab ! s \<le> 0"
    "\<forall>(w,v,z)\<in>set A. mk ! w \<and> \<not> qd ! w \<longrightarrow> mk ! v \<and> lab ! v \<le> lab ! w + z"
    "\<forall>v<n. mk ! v \<longrightarrow> \<bar>lab ! v\<bar> \<le> int ((?B - r) * mag A)"
    using O unfolding qc_outer_def prod.case by blast+
  show hq: "qh < length que" using g I(5,8) by linarith
  show u: "u < n" unfolding u_def using I(9) hq by blast
  show "u < length qd" "u < length lab" using u I(3,4) by simp_all
  show "adj = map Some (qc_rows n A)" by (rule I(1))
  have win: "qc_win que qh qt = u # qc_win que (Suc qh) qt" unfolding u_def by (rule qc_win_pop[OF g])
  have d: "distinct (qc_win que (Suc qh) qt)" "u \<notin> set (qc_win que (Suc qh) qt)"
    using I(10) unfolding win by simp_all
  have qu: "qd ! u" using I(11) u unfolding win by simp
  have mu: "mk ! u" using I(12) u qu by blast
  show "\<exists>ws. is_arc_walk A s ws u \<and> walk_weight ws = lab ! u"
    using I(13) mu u I(2) unfolding attained_def by blast
  show "\<bar>lab ! u\<bar> \<le> int ((?B - r) * mag A)" using I(17) u mu by blast
  show "(?B - r) + length (qc_rows n A ! u) \<le> ?B" using len I(7) by linarith
  show "qt + length (qc_rows n A ! u) \<le> ?B + 1" using len I(7,8) by linarith
  have qd': "\<forall>v<n. qd[u:=False] ! v \<longleftrightarrow> v \<in> set (qc_win que (Suc qh) qt)"
  proof (intro allI impI)
    fix v assume v: "v < n"
    show "qd[u:=False] ! v \<longleftrightarrow> v \<in> set (qc_win que (Suc qh) qt)"
    proof (cases "v = u")
      case True then show ?thesis using d(2) u I(4) by simp
    next
      case False then show ?thesis using I(11) v unfolding win by simp
    qed
  qed
  have qm: "\<forall>v<n. qd[u:=False] ! v \<longrightarrow> mk ! v"
  proof (intro allI impI)
    fix v assume v: "v < n" "qd[u:=False] ! v"
    then have "qd ! v" using I(4) u by (cases "v = u") (simp_all add: nth_list_update_neq)
    then show "mk ! v" using I(12) v(1) by blast
  qed
  have sat: "\<forall>(w,v,z)\<in>set A. w \<noteq> u \<and> mk ! w \<and> \<not> qd[u:=False] ! w \<longrightarrow> mk ! v \<and> lab ! v \<le> lab ! w + z"
    using I(16) by auto
  show "qc_inner n A s u (lab ! u) (?B - r) (Suc qh) qt 0 (qt, mk, lab, qd[u:=False], que)"
    unfolding qc_inner_def prod.case
    using I(2,3,4,5,9,13,14,15,17) d(1) qd' qm sat mu g by simp
qed

lemma qc_inner_step:
  assumes V: "valid_input n A s" and u: "u < n"
    and J: "qc_inner n A s u du c qh qt0 j (qt,mk,lab,qd,que)"
    and j: "j < length (qc_rows n A ! u)" and vz: "qc_rows n A ! u ! j = (v,z)"
    and walk: "\<exists>ws. is_arc_walk A s ws u \<and> walk_weight ws = du"
    and du: "\<bar>du\<bar> \<le> int (c * mag A)"
    and lim: "c + length (qc_rows n A ! u) \<le> 4 * length A"
      "qt0 + length (qc_rows n A ! u) \<le> 4 * length A + 1"
  shows "v < n" "length mk = n" "length lab = n" "length qd = n"
    "\<bar>du + z\<bar> \<le> int (4 * length A * mag A)"
    "qt < length que" "qt \<le> 4 * length A"
    "qc_inner n A s u du c qh qt0 (Suc j) (qc_arc_m du (v,z) (qt,mk,lab,qd,que))"
proof -
  let ?row = "qc_rows n A ! u" and ?Y = "mag A" and ?B = "4 * length A"
  have I: "length mk = n" "length lab = n" "length qd = n" "length que = ?B + 1"
    "qh \<le> qt" "qt0 \<le> qt" "qt \<le> qt0 + j" "\<forall>i<length que. que ! i < n"
    "distinct (qc_win que qh qt)" "\<forall>w<n. qd ! w \<longleftrightarrow> w \<in> set (qc_win que qh qt)"
    "\<forall>w<n. qd ! w \<longrightarrow> mk ! w" "attained A s mk lab" "mk ! s" "lab ! s \<le> 0"
    "\<forall>(w,x,y)\<in>set A. w \<noteq> u \<and> mk ! w \<and> \<not> qd ! w \<longrightarrow> mk ! x \<and> lab ! x \<le> lab ! w + y"
    "\<forall>k<j. mk ! fst (?row ! k) \<and> lab ! fst (?row ! k) \<le> du + snd (?row ! k)"
    "\<not> qd ! u \<longrightarrow> lab ! u = du" "mk ! u"
    "\<forall>w<n. mk ! w \<longrightarrow> \<bar>lab ! w\<bar> \<le> int ((c + j) * ?Y)"
    using J unfolding qc_inner_def prod.case by blast+
  have a: "(u,v,z) \<in> set A" using nth_mem[OF j] unfolding vz by (rule qc_row_arc[OF V u])
  show v: "v < n" using V a by (auto simp: valid_input_def list_all_iff)
  show "length mk = n" "length lab = n" "length qd = n" using I by simp_all
  have zY: "\<bar>z\<bar> \<le> int ?Y" by (rule qc_weight[OF a])
  have e1: "int ((c + 1) * ?Y) = int (c * ?Y) + int ?Y" by (simp add: algebra_simps)
  have dz: "\<bar>du + z\<bar> \<le> int ((c + 1) * ?Y)" using abs_triangle_ineq[of du z] du zY e1 by linarith
  have c1: "c + 1 \<le> ?B" using lim(1) j by linarith
  have cB: "int ((c + 1) * ?Y) \<le> int (?B * ?Y)" by (rule of_nat_mono, rule mult_le_mono1[OF c1])
  show "\<bar>du + z\<bar> \<le> int (?B * ?Y)" by (rule order_trans[OF dz cB])
  show tB: "qt \<le> ?B" using I(7) j lim(2) by linarith
  show "qt < length que" using tB I(4) by linarith
  have cj: "int ((c + 1) * ?Y) \<le> int ((c + Suc j) * ?Y)" by (rule of_nat_mono, rule mult_le_mono1) simp
  have cj': "int ((c + j) * ?Y) \<le> int ((c + Suc j) * ?Y)" by (rule of_nat_mono, rule mult_le_mono1) simp
  have hk: "\<And>k. k < length ?row \<Longrightarrow> fst (?row ! k) < n" by (rule qc_row_head[OF V u])
  show "qc_inner n A s u du c qh qt0 (Suc j) (qc_arc_m du (v,z) (qt,mk,lab,qd,que))"
  proof (cases "mk ! v \<and> \<not> du + z < lab ! v")
    case True
    have eq: "qc_arc_m du (v,z) (qt,mk,lab,qd,que) = (qt,mk,lab,qd,que)"
      using True by (simp add: qc_arc_m_def)
    have row: "\<forall>k<Suc j. mk ! fst (?row ! k) \<and> lab ! fst (?row ! k) \<le> du + snd (?row ! k)"
    proof (intro allI impI)
      fix k assume "k < Suc j"
      then consider "k < j" | "k = j" by linarith
      then show "mk ! fst (?row ! k) \<and> lab ! fst (?row ! k) \<le> du + snd (?row ! k)"
      proof cases
        case 1 then show ?thesis using I(16) by blast
      next
        case 2 then show ?thesis using True vz by simp
      qed
    qed
    have bd: "\<forall>w<n. mk ! w \<longrightarrow> \<bar>lab ! w\<bar> \<le> int ((c + Suc j) * ?Y)"
      using I(19) cj' by (meson order_trans)
    have t: "qt \<le> qt0 + Suc j" using I(7) by linarith
    show ?thesis unfolding eq qc_inner_def prod.case
      using I(1-15) I(17,18) row bd t by blast
  next
    case False
    then have imp: "\<not> mk ! v \<or> du + z < lab ! v" by blast
    have cnd: "\<not> (mk ! v \<and> \<not> du + z < lab ! v)" using imp by blast
    let ?d = "du + z"
    let ?mk = "mk[v:=True]" and ?lab = "lab[v:=?d]"
    have mk': "\<And>w. ?mk ! w \<longleftrightarrow> (w = v \<or> mk ! w)" using I(1) v by (auto simp: nth_list_update)
    have lab': "\<And>w. ?lab ! w = (if w = v then ?d else lab ! w)" using I(2) v by (simp add: nth_list_update)
    have mono: "\<And>w. mk ! w \<Longrightarrow> ?lab ! w \<le> lab ! w"
    proof -
      fix w assume "mk ! w"
      then show "?lab ! w \<le> lab ! w" using imp by (cases "w = v") (simp_all add: lab')
    qed
    obtain ws where ws: "is_arc_walk A s ws u" "walk_weight ws = du" using walk by blast
    have att: "attained A s ?mk ?lab"
      unfolding attained_def
    proof (intro allI impI)
      fix w assume w: "w < length ?mk" "?mk ! w"
      show "\<exists>ws. is_arc_walk A s ws w \<and> walk_weight ws = ?lab ! w"
      proof (cases "w = v")
        case True
        have "is_arc_walk A s (ws @ [(u,v,z)]) v" by (rule qc_walk_snoc[OF ws(1) a])
        moreover have "walk_weight (ws @ [(u,v,z)]) = ?d" by (simp only: qc_weight_snoc ws(2))
        ultimately show ?thesis using True lab' by auto
      next
        case False
        then have "mk ! w" "w < length mk" using w mk' by simp_all
        then show ?thesis using I(12) False lab' unfolding attained_def by simp
      qed
    qed
    have src: "?mk ! s" "?lab ! s \<le> 0"
    proof -
      show "?mk ! s" using mk' I(13) by simp
      show "?lab ! s \<le> 0"
      proof (cases "s = v")
        case True then show ?thesis using imp I(13,14) lab' by auto
      next
        case False then show ?thesis using I(14) lab' by simp
      qed
    qed
    have row: "\<forall>k<Suc j. ?mk ! fst (?row ! k) \<and> ?lab ! fst (?row ! k) \<le> du + snd (?row ! k)"
    proof (intro allI impI)
      fix k assume "k < Suc j"
      then consider "k < j" | "k = j" by linarith
      then show "?mk ! fst (?row ! k) \<and> ?lab ! fst (?row ! k) \<le> du + snd (?row ! k)"
      proof cases
        case 1
        then have "mk ! fst (?row ! k)" "lab ! fst (?row ! k) \<le> du + snd (?row ! k)" using I(16) by blast+
        then show ?thesis using mk' mono[of "fst (?row ! k)"] by fastforce
      next
        case 2 then show ?thesis using vz mk' lab' by simp
      qed
    qed
    have bd: "\<forall>w<n. ?mk ! w \<longrightarrow> \<bar>?lab ! w\<bar> \<le> int ((c + Suc j) * ?Y)"
    proof (intro allI impI)
      fix w assume w: "w < n" "?mk ! w"
      show "\<bar>?lab ! w\<bar> \<le> int ((c + Suc j) * ?Y)"
      proof (cases "w = v")
        case True
        then have e: "?lab ! w = du + z" using lab' by simp
        show ?thesis unfolding e by (rule order_trans[OF dz cj])
      next
        case False
        then have e: "?lab ! w = lab ! w" using lab' by simp
        have "mk ! w" using w mk' False by simp
        then have "\<bar>lab ! w\<bar> \<le> int ((c + j) * ?Y)" using I(19) w(1) by blast
        then show ?thesis unfolding e using cj' by (rule order_trans)
      qed
    qed
    have common: "(\<forall>w<n. qd' ! w \<longrightarrow> ?mk ! w) \<and>
        (\<forall>(w,x,y)\<in>set A. w \<noteq> u \<and> ?mk ! w \<and> \<not> qd' ! w \<longrightarrow> ?mk ! x \<and> ?lab ! x \<le> ?lab ! w + y) \<and>
        (\<not> qd' ! u \<longrightarrow> ?lab ! u = du) \<and> ?mk ! u"
      if G: "\<forall>w<n. qd' ! w \<longleftrightarrow> (w = v \<or> qd ! w)" for qd'
    proof (intro conjI)
      show "\<forall>w<n. qd' ! w \<longrightarrow> ?mk ! w" using G I(11) mk' by blast
      show "\<forall>(w,x,y)\<in>set A. w \<noteq> u \<and> ?mk ! w \<and> \<not> qd' ! w \<longrightarrow> ?mk ! x \<and> ?lab ! x \<le> ?lab ! w + y"
      proof (intro ballI, clarify)
        fix w x y assume a': "(w,x,y) \<in> set A" and wu: "w \<noteq> u" and mw: "?mk ! w" and nq: "\<not> qd' ! w"
        have wn: "w < n" "x < n" using V a' by (auto simp: valid_input_def list_all_iff)
        have wv: "w \<noteq> v" "\<not> qd ! w" using G nq wn(1) by auto
        have mw': "mk ! w" using mw mk' wv(1) by simp
        have old: "mk ! x" "lab ! x \<le> lab ! w + y" using I(15) a' wu mw' wv(2) by blast+
        show "?mk ! x \<and> ?lab ! x \<le> ?lab ! w + y"
          using old mono[OF old(1)] mk' lab' wv(1) by auto
      qed
      show "\<not> qd' ! u \<longrightarrow> ?lab ! u = du" using G I(17) u lab' by auto
      show "?mk ! u" using mk' I(18) by simp
    qed
    show ?thesis
    proof (cases "qd ! v")
      case True
      have eq: "qc_arc_m du (v,z) (qt,mk,lab,qd,que) = (qt, ?mk, ?lab, qd, que)"
        by (simp only: qc_arc_m_def qc_push_m_def prod.case if_not_P[OF cnd] if_P[OF True])
      have G: "\<forall>w<n. qd ! w \<longleftrightarrow> (w = v \<or> qd ! w)" using True by blast
      have t: "qt \<le> qt0 + Suc j" using I(7) by linarith
      show ?thesis unfolding eq qc_inner_def prod.case
        using I(1-10) att src row bd common[OF G] t by simp
    next
      case nq: False
      let ?qd = "qd[v:=True]" and ?que = "que[qt:=v]"
      have eq: "qc_arc_m du (v,z) (qt,mk,lab,qd,que) = (Suc qt, ?mk, ?lab, ?qd, ?que)"
        by (simp only: qc_arc_m_def qc_push_m_def prod.case if_not_P[OF cnd] if_not_P[OF nq])
      have tq: "qt < length que" using tB I(4) by linarith
      have win: "qc_win ?que qh (Suc qt) = qc_win que qh qt @ [v]" by (rule qc_win_push[OF I(5) tq])
      have vn: "v \<notin> set (qc_win que qh qt)" using I(10) v nq by blast
      have dist: "distinct (qc_win ?que qh (Suc qt))" using I(9) vn unfolding win by simp
      have G: "\<forall>w<n. ?qd ! w \<longleftrightarrow> (w = v \<or> qd ! w)" using I(3) v by (auto simp: nth_list_update)
      have wq: "\<forall>w<n. ?qd ! w \<longleftrightarrow> w \<in> set (qc_win ?que qh (Suc qt))"
        using G I(10) unfolding win by auto
      have qn: "\<forall>i<length ?que. ?que ! i < n"
      proof (intro allI impI)
        fix i assume "i < length ?que"
        then show "?que ! i < n" using I(8) v by (cases "i = qt") (simp_all add: nth_list_update_neq)
      qed
      have t: "qh \<le> Suc qt" "qt0 \<le> Suc qt" "Suc qt \<le> qt0 + Suc j" using I(5,6,7) by linarith+
      show ?thesis unfolding eq qc_inner_def prod.case
        using I(1-4) att src row bd common[OF G] t dist wq qn by simp
    qed
  qed
qed

lemma qc_finish:
  assumes V: "valid_input n A s" and u: "u < n"
    and J: "qc_inner n A s u du c qh' qt0 (length (qc_rows n A ! u)) (qt,mk,lab,qd,que)"
    and c: "c = 4 * length A - r" "r \<le> 4 * length A" "length (qc_rows n A ! u) \<le> r"
    and t0: "qt0 \<le> 1 + (4 * length A - r)"
  shows "qc_outer n A s (qh', r - length (qc_rows n A ! u), ok, (qt,mk,lab,qd,que), map Some (qc_rows n A))"
    "qt \<le> qt0 + length (qc_rows n A ! u)"
proof -
  let ?row = "qc_rows n A ! u" and ?B = "4 * length A"
  let ?len = "length ?row"
  have I: "length mk = n" "length lab = n" "length qd = n" "length que = ?B + 1"
    "qh' \<le> qt" "qt0 \<le> qt" "qt \<le> qt0 + ?len" "\<forall>i<length que. que ! i < n"
    "distinct (qc_win que qh' qt)" "\<forall>w<n. qd ! w \<longleftrightarrow> w \<in> set (qc_win que qh' qt)"
    "\<forall>w<n. qd ! w \<longrightarrow> mk ! w" "attained A s mk lab" "mk ! s" "lab ! s \<le> 0"
    "\<forall>(w,x,y)\<in>set A. w \<noteq> u \<and> mk ! w \<and> \<not> qd ! w \<longrightarrow> mk ! x \<and> lab ! x \<le> lab ! w + y"
    "\<forall>k<?len. mk ! fst (?row ! k) \<and> lab ! fst (?row ! k) \<le> du + snd (?row ! k)"
    "\<not> qd ! u \<longrightarrow> lab ! u = du" "mk ! u"
    "\<forall>w<n. mk ! w \<longrightarrow> \<bar>lab ! w\<bar> \<le> int ((c + ?len) * mag A)"
    using J unfolding qc_inner_def prod.case by blast+
  show "qt \<le> qt0 + ?len" by (rule I(7))
  have e: "c + ?len = ?B - (r - ?len)" using c by linarith
  have t: "qt \<le> 1 + (?B - (r - ?len))" "r - ?len \<le> ?B" using I(7) t0 c by linarith+
  have sat: "\<forall>(w,x,y)\<in>set A. mk ! w \<and> \<not> qd ! w \<longrightarrow> mk ! x \<and> lab ! x \<le> lab ! w + y"
  proof (intro ballI, clarify)
    fix w x y assume a: "(w,x,y) \<in> set A" and mw: "mk ! w" and nq: "\<not> qd ! w"
    show "mk ! x \<and> lab ! x \<le> lab ! w + y"
    proof (cases "w = u")
      case True
      have "(x,y) \<in> set ?row" using qc_row_complete[OF V a] True by simp
      then obtain k where k: "k < ?len" "?row ! k = (x,y)" by (auto simp: in_set_conv_nth)
      have "mk ! x" "lab ! x \<le> du + y" using I(16) k by (metis fst_conv snd_conv)+
      then show ?thesis using I(17) nq True by simp
    next
      case False then show ?thesis using I(15) a mw nq by blast
    qed
  qed
  show "qc_outer n A s (qh', r - ?len, ok, (qt,mk,lab,qd,que), map Some (qc_rows n A))"
    unfolding qc_outer_def prod.case
    using I(1-5,8-14,19) t sat unfolding e by simp
qed

lemma qc_exit:
  assumes V: "valid_input n A s"
    and O: "qc_outer n A s (qh,r,ok,(qt,mk,lab,qd,que),adj)" and stop: "\<not> (qh < qt \<and> ok)"
  shows "qc_post n A s (ok, mk, lab)"
proof -
  have I: "length mk = n" "length lab = n" "qh \<le> qt"
    "\<forall>v<n. qd ! v \<longleftrightarrow> v \<in> set (qc_win que qh qt)"
    "attained A s mk lab" "mk ! s" "lab ! s \<le> 0"
    "\<forall>(w,v,z)\<in>set A. mk ! w \<and> \<not> qd ! w \<longrightarrow> mk ! v \<and> lab ! v \<le> lab ! w + z"
    using O unfolding qc_outer_def prod.case by blast+
  have "correct_shortest_paths n A s (Distances (scan_labels mk lab))" if ok: ok
  proof -
    have "qt \<le> qh" using stop ok by simp
    then have "qc_win que qh qt = []" by (simp add: qc_win_def)
    then have nq: "\<forall>v<n. \<not> qd ! v" using I(4) by simp
    have sat: "satisfied A mk lab"
      unfolding satisfied_def
    proof (intro ballI, clarify)
      fix w v z assume a: "(w,v,z) \<in> set A" and mw: "mk ! w"
      have "w < n" using V a by (auto simp: valid_input_def list_all_iff)
      then show "mk ! v \<and> lab ! v \<le> lab ! w + z" using I(8) a mw nq by blast
    qed
    show ?thesis by (rule scan_certificate[OF I(1,2,6,7,5) sat])
  qed
  then show ?thesis unfolding qc_post_def prod.case using I(1,2) by blast
qed

subsection \<open>Cost\<close>

text \<open>The costs are counted in copies of one vector \<open>K\<close> that dominates every operation
  of the scan. The entry point instantiates \<open>K\<close> with its own vector, so the pre-check
  adds no new instruction kind to the count.\<close>

locale qc_cost =
  fixes K :: "(char list, nat) acost"
  assumes wfK: "wfR2 K"
    and k_nth: "mop_array_nth_cost \<le> K" and k_upd: "mop_array_upd_cost \<le> K"
    and k_slt: "cost ''icmp_slt'' 1 \<le> K" and k_add: "cost ''add'' 1 \<le> K"
    and k_sub: "cost ''sub'' 1 \<le> K" and k_and: "cost ''and'' 1 \<le> K"
    and k_if: "cost ''if'' 1 \<le> K" and k_call: "cost ''call'' 1 \<le> K"
    and k_fit: "for_it_cost \<le> K" and k_fex: "for_exit_cost \<le> K"
    and k_new: "cost'_narray_new 1 \<le> K"
    and k_bk: "2 *m Kpub_bucket \<le> K" and k_dfree: "Kdown_free \<le> K"
begin

lemma upd1: "i < length xs \<Longrightarrow> mop_array_upd xs i x \<le>
    SPECT (emb (\<lambda>r. r = xs[i := x]) (lift_acost (1 *m K)))"
  by (rule spec_oneK[OF array_upd_spec k_upd])

lemma nth1: "i < length xs \<Longrightarrow> mop_array_nth xs i \<le>
    SPECT (emb (\<lambda>r. r = xs ! i) (lift_acost (1 *m K)))"
  by (rule nth_K[OF _ k_nth])

lemma dnth1: "i < length xs \<Longrightarrow> mop_dnth xs i \<le>
    SPECT (emb (\<lambda>r. r = xs ! i) (lift_acost (1 *m K)))"
  unfolding mop_dnth_def by (rule spec_assertK, assumption, rule spec_oneK[OF order_refl k_nth])

lemma new1: "mop_array_new R x k \<le> SPECT (emb (\<lambda>r. r = replicate k x) (lift_acost ((k + 1) *m K)))"
  by (rule spec_weaken[OF array_new_spec narray_new_K[OF k_new]])

lemma push_spec:
  assumes v: "v < length mk" "v < length lab" "v < length qd"
    and q: "qd ! v \<or> qt < length que \<and> qt + 1 < max_snat LENGTH('l::len2)"
  shows "wqc_push TYPE('l) v d (qt,mk,lab,qd,que) \<le>
    SPECT (emb (\<lambda>r. r = qc_push_m v d (qt,mk,lab,qd,que)) (lift_acost (7 *m K)))"
  unfolding wqc_push_def prod.case
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF upd1[OF v(1)]], hypsubst)
   apply (rule spec_bindK[OF upd1[OF v(2)]], hypsubst)
   apply (rule spec_bindK[OF nth1[OF v(3)]], hypsubst)
   apply (rule mif_K[where n=3, OF _ _ k_if])
    apply (rule spec_retK, simp add: qc_push_m_def)
   subgoal premises nq
   proof -
     have q': "qt < length que" "qt + 1 < max_snat LENGTH('l)" using q nq by blast+
     show ?thesis
       apply (rule spec_moreK)
        apply (rule spec_bindK[OF upd1[OF v(3)]], hypsubst)
        apply (rule spec_bindK[OF upd1[OF q'(1)]], hypsubst)
        apply (rule spec_assertK[OF q'(2)])
        apply (rule spec_bindK[OF specc2_K[OF k_add]], hypsubst)
        apply (rule spec_retK[where n=0], simp add: qc_push_m_def nq)
       by simp
   qed
  by simp

lemma arc_spec:
  assumes j: "j < length row" "row ! j = (v,z)"
    and v: "v < length mk" "v < length lab" "v < length qd"
    and r: "du + z \<in> sints LENGTH('l::len2)"
    and q: "qd ! v \<or> qt < length que \<and> qt + 1 < max_snat LENGTH('l)"
  shows "wqc_arc TYPE('l) du row j (qt,mk,lab,qd,que) \<le>
    SPECT (emb (\<lambda>r. r = qc_arc_m du (v,z) (qt,mk,lab,qd,que)) (lift_acost (14 *m K)))"
proof -
  note P = push_spec[OF v q, where d="du + z"]
  show ?thesis unfolding wqc_arc_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF dnth1[OF j(1)]], hypsubst)
     apply (simp only: j(2) prod.case)
     apply (rule spec_assertK[OF r])
     apply (rule spec_bindK[OF specc2_K[OF k_add]], hypsubst)
     apply (rule spec_bindK[OF nth1[OF v(1)]], hypsubst)
     apply (rule mif_K[where n=10, OF _ _ k_if])
     subgoal premises seen
       apply (rule spec_moreK)
        apply (rule spec_bindK[OF nth1[OF v(2)]], hypsubst)
        apply (rule spec_bindK[OF specc2_K[OF k_slt]], hypsubst)
        apply (rule mif_K[where n=7, OF _ _ k_if])
         apply (rule spec_postK[OF P], simp add: qc_arc_m_def)
        apply (rule spec_retK, simp add: qc_arc_m_def seen)
       by simp
     subgoal premises unseen
       by (rule spec_moreK[OF spec_postK[OF P]]) (simp_all add: qc_arc_m_def unseen)
    by simp
qed

lemma row_spec:
  assumes V: "valid_input n A s" and u: "u < n"
    and room: "4 * length A + 1 < max_snat LENGTH('l::len2)"
      "4 * length A * mag A < max_snat LENGTH('l)"
    and J0: "qc_inner n A s u du c qh qt0 0 st0"
    and walk: "\<exists>ws. is_arc_walk A s ws u \<and> walk_weight ws = du"
    and du: "\<bar>du\<bar> \<le> int (c * mag A)"
    and lim: "c + length (qc_rows n A ! u) \<le> 4 * length A"
      "qt0 + length (qc_rows n A ! u) \<le> 4 * length A + 1"
  shows "wfor TYPE('l) 0 (length (qc_rows n A ! u)) (wqc_arc TYPE('l) du (qc_rows n A ! u)) st0 \<le>
    SPECT (emb (qc_inner n A s u du c qh qt0 (length (qc_rows n A ! u)))
      (lift_acost ((15 * length (qc_rows n A ! u) + 1) *m K)))"
proof -
  let ?row = "qc_rows n A ! u"
  have b: "length ?row < max_snat LENGTH('l)" using lim(1) room(1) by linarith
  have step: "wqc_arc TYPE('l) du ?row i st \<le>
      SPECT (emb (qc_inner n A s u du c qh qt0 (Suc i)) (lift_acost (14 *m K)))"
    if i: "0 \<le> i" "i < length ?row" and J: "qc_inner n A s u du c qh qt0 i st" for i st
  proof -
    obtain qt mk lab qd que where st: "st = (qt,mk,lab,qd,que)" by (cases st rule: prod_cases5) blast
    obtain v z where vz: "?row ! i = (v,z)" by (cases "?row ! i") blast
    note F = qc_inner_step[OF V u J[unfolded st] i(2) vz walk du lim]
    have r: "du + z \<in> sints LENGTH('l)"
      by (rule qc_sints, rule le_less_trans[OF F(5)], simp only: of_nat_less_iff, rule room(2))
    have q: "qd ! v \<or> qt < length que \<and> qt + 1 < max_snat LENGTH('l)"
      using F(6,7) room(1) by simp
    have v: "v < length mk" "v < length lab" "v < length qd" using F(1-4) by simp_all
    show ?thesis unfolding st
      by (rule spec_postK[OF arc_spec[OF i(2) vz v r q]]) (use F(8) in simp)
  qed
  have C: "(\<lambda>_. 14 *m K) i + for_it_cost \<le> (\<lambda>_. 15::nat) i *m K" for i
  proof -
    have "14 *m K + for_it_cost \<le> 14 *m K + 1 *m K"
      unfolding costmult_one by (rule acost_add_mono_nat[OF acost_le_refl k_fit])
    also have "\<dots> = (14 + 1) *m K" by (rule costmult_add_left[symmetric])
    finally show ?thesis by simp
  qed
  have W: "wfor TYPE('l) 0 (length ?row) (wqc_arc TYPE('l) du ?row) st0 \<le>
      SPECT (emb (qc_inner n A s u du c qh qt0 (length ?row))
        (lift_acost ((sum_list (map (\<lambda>_. 15) [0..<length ?row]) + 1) *m K)))"
    apply (rule wfor_nrule[where I="qc_inner n A s u du c qh qt0" and C="\<lambda>_. 14 *m K" and n="\<lambda>_. 15"])
          apply simp
         apply (rule b)
        apply (rule J0)
       apply (rule wfR2_costmult[OF wfK])
      apply (rule step; assumption)
     apply (rule C)
    by (rule k_fex)
  have e: "sum_list (map (\<lambda>_. 15) [0..<length ?row]) + 1 = 15 * length ?row + 1"
    by (simp add: qc_sum_const)
  show ?thesis using W unfolding e .
qed

lemma go_spec: "wqc_go q \<le> SPECT [qc_more q \<mapsto> lift_acost (2 *m K)]"
proof -
  obtain qh r ok st adj where q: "q = (qh,r,ok,st,adj)" by (cases q rule: prod_cases5) blast
  obtain qt mk lab qd que where st: "st = (qt,mk,lab,qd,que)" by (cases st rule: prod_cases5) blast
  have R: "wqc_go q \<le> SPECT (emb (\<lambda>x. x = (qh < qt \<and> ok)) (lift_acost ((1+1) *m K)))"
    unfolding q st wqc_go_def prod.case
    apply (rule spec_bindK[OF specc2_K[OF k_slt]], hypsubst)
    by (rule specc2_K[OF k_and])
  have E: "1+1 = (2::nat)" by simp
  show ?thesis unfolding q st qc_more_def prod.case SPECT_single_emb'
    by (rule R[unfolded E q st])
qed

lemma pot_step:
  assumes "p' + (L + 14) \<le> p"
  shows "p' *m K + (2 *m K + (L + 10) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> p *m K"
proof -
  have "p' *m K + (2 *m K + (L + 10) *m K + cost ''if'' 1 + cost ''call'' 1) \<le>
      p' *m K + (2 *m K + (L + 10) *m K + 1 *m K + 1 *m K)"
    unfolding costmult_one
    by (rule acost_add_mono_nat[OF acost_le_refl acost_add_mono_nat[OF
          acost_add_mono_nat[OF acost_le_refl k_if] k_call]])
  also have "\<dots> = (p' + (2 + (L + 10) + 1 + 1)) *m K" by (simp only: costmult_add_left)
  also have "\<dots> \<le> p *m K" by (rule costmult_mono_left) (use assms in simp)
  finally show ?thesis .
qed

lemma step_spec:
  assumes V: "valid_input n A s" and m: "m = length A"
    and room: "4 * length A + 1 < max_snat LENGTH('l::len2)"
      "4 * length A * mag A < max_snat LENGTH('l)"
    and O: "qc_outer n A s q" and g: "qc_more q"
  shows "wqc_step TYPE('l) q \<le> SPECT (emb (\<lambda>q'. qc_outer n A s q' \<and>
      qc_pot m q' + (15 * qc_len n A q + 14) \<le> qc_pot m q)
    (lift_acost ((15 * qc_len n A q + 10) *m K)))"
proof -
  obtain qh r ok st adj where q: "q = (qh,r,ok,st,adj)" by (cases q rule: prod_cases5) blast
  obtain qt mk lab qd que where st: "st = (qt,mk,lab,qd,que)" by (cases st rule: prod_cases5) blast
  let ?R = "qc_rows n A" and ?B = "4 * length A"
  let ?u = "que ! qh"
  let ?len = "length (?R ! ?u)"
  note O' = O[unfolded q st]
  have g': "qh < qt" "ok" using g unfolding q st qc_more_def by simp_all
  have I: "length que = ?B + 1" "qt \<le> 1 + (?B - r)" "\<forall>i<length que. que ! i < n"
    "length qd = n" "length lab = n" "r \<le> ?B" "adj = map Some ?R"
    using O' unfolding qc_outer_def prod.case by blast+
  have hq: "qh < length que" using g' I(1,2) by linarith
  have u: "?u < n" using I(3) hq by blast
  have lR: "length ?R = n" by (rule qc_rows(1)[OF V])
  have un: "?u < length adj" "adj ! ?u \<noteq> None" using I(7) u lR by simp_all
  have un0: "?u < length (adj[?u := None])" "(adj[?u := None]) ! ?u = None" using un by simp_all
  have ex: "the (adj ! ?u) = ?R ! ?u" using I(7) u lR by simp
  have putback: "(adj[?u := None])[?u := Some (?R ! ?u)] = map Some ?R"
    unfolding I(7) by (rule qc_put_back) (simp add: lR u)
  have len_m: "?len \<le> m" using qc_row_len[OF V u] m by simp
  have ql: "qc_len n A (qh,r,ok,(qt,mk,lab,qd,que),adj) = ?len" by (simp add: qc_len_def)
  have post_big: "qc_outer n A s (qh,r,False,(qt,mk,lab,qd,que),map Some ?R) \<and>
      qc_pot m (qh,r,False,(qt,mk,lab,qd,que),map Some ?R) + (15 * ?len + 14) \<le>
      qc_pot m (qh,r,ok,(qt,mk,lab,qd,que),adj)"
  proof
    show "qc_outer n A s (qh,r,False,(qt,mk,lab,qd,que),map Some ?R)"
      using O'[unfolded I(7) qc_outer_def prod.case] unfolding qc_outer_def prod.case .
    show "qc_pot m (qh,r,False,(qt,mk,lab,qd,que),map Some ?R) + (15 * ?len + 14) \<le>
        qc_pot m (qh,r,ok,(qt,mk,lab,qd,que),adj)"
      using g'(2) len_m by (simp add: qc_pot_def)
  qed
  have post_small: "qc_outer n A s (qh + 1, r - ?len, ok, x, map Some ?R) \<and>
      qc_pot m (qh + 1, r - ?len, ok, x, map Some ?R) + (15 * ?len + 14) \<le>
      qc_pot m (qh,r,ok,(qt,mk,lab,qd,que),adj)"
    if J: "qc_inner n A s ?u (lab ! ?u) (?B - r) (Suc qh) qt ?len x" and lr: "?len \<le> r" for x
  proof -
    obtain qt' mk' lab' qd' que' where x: "x = (qt',mk',lab',qd',que')" by (cases x rule: prod_cases5) blast
    note F = qc_finish(1)[OF V u J[unfolded x] refl I(6) lr I(2), where ok=ok]
      qc_finish(2)[OF V u J[unfolded x] refl I(6) lr I(2)]
    have h: "Suc qh \<le> qt'" using J unfolding x qc_inner_def prod.case by blast
    have p: "15 * (3 * (r - ?len) + (qt' - (qh + 1))) + (15 * m + 14) + (15 * ?len + 14) \<le>
        15 * (3 * r + (qt - qh)) + (15 * m + 14)"
    proof -
      obtain a b c where abc: "a = r - ?len" "b = qt' - (qh + 1)" "c = qt - qh" by blast
      have e: "a + ?len = r" "b + (qh + 1) = qt'" "c + qh = qt" using lr h g'(1) abc by simp_all
      have "15 * (3 * a + b) + (15 * m + 14) + (15 * ?len + 14) \<le> 15 * (3 * r + c) + (15 * m + 14)"
        using F(2) e unfolding distrib_left by linarith
      then show ?thesis unfolding abc .
    qed
    show ?thesis unfolding x using F(1) p g'(2) by (simp add: qc_pot_def)
  qed
  show ?thesis unfolding q st wqc_step_def prod.case ql
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth1[OF hq]], hypsubst)
     apply (rule spec_bindK[OF extract_K[OF un k_nth]], hypsubst)
     apply (simp only: prod.case ex)
     apply (rule spec_bindK[OF dlen_K], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF k_slt]], hypsubst)
     apply (rule mif_K[where n="15 * ?len + 6", OF _ _ k_if])
     subgoal premises big
       apply (rule spec_moreK)
        apply (rule spec_bindK[OF upd_K[OF un0 k_upd]], hypsubst)
        apply (rule spec_retK[where n=0])
        apply (unfold putback)
        apply (rule post_big)
       by simp
     subgoal premises small
     proof -
       have lr: "?len \<le> r" using small by simp
       note P = qc_pop[OF V O'[unfolded I(7)] g'(1) lr]
       have qh1: "qh + 1 < max_snat LENGTH('l)" using P(2) I(1) room(1) by linarith
       note Row = row_spec[OF V u room P(10) P(6) P(7) P(8) P(9)]
       show ?thesis
         apply (rule spec_moreK)
          apply (rule spec_bindK[OF upd1[OF P(3)]], hypsubst)
          apply (rule spec_assertK[OF qh1])
          apply (rule spec_bindK[OF specc2_K[OF k_add]], hypsubst)
          apply (rule spec_assertK[OF lr])
          apply (rule spec_bindK[OF specc2_K[OF k_sub]], hypsubst)
          apply (rule spec_bindK[OF nth1[OF P(4)]], hypsubst)
          apply (rule spec_bindK[OF Row])
          apply (rule spec_bindK[OF upd_K[OF un0 k_upd]], hypsubst)
          apply (rule spec_retK[where n=0])
          apply (unfold putback)
          apply (rule post_small[OF _ lr], assumption)
         by simp
     qed
    by simp
qed

lemma loop_spec:
  assumes V: "valid_input n A s" and m: "m = length A"
    and room: "4 * length A + 1 < max_snat LENGTH('l::len2)"
      "4 * length A * mag A < max_snat LENGTH('l)"
    and O: "qc_outer n A s q0"
  shows "monadic_WHILEIT (\<lambda>_. True) wqc_go (wqc_step TYPE('l)) q0 \<le>
    SPECT (emb (\<lambda>q. qc_outer n A s q \<and> \<not> qc_more q) (lift_acost ((qc_pot m q0 + 4) *m K)))"
proof -
  have W: "monadic_WHILEIT (\<lambda>_. True) wqc_go (wqc_step TYPE('l)) q0 \<le>
      SPECT (emb (\<lambda>q. qc_outer n A s q \<and> \<not> qc_more q)
        (lift_acost (qc_pot m q0 *m K + (2 *m K + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule while_rule[where I="qc_outer n A s" and g=qc_more and E="\<lambda>q. qc_pot m q *m K"
        and B="\<lambda>q. (15 * qc_len n A q + 10) *m K" and Cc="2 *m K"])
    show "qc_outer n A s q0" by (rule O)
    show "wfR2 (qc_pot m q *m K)" for q by (rule wfR2_costmult[OF wfK])
    show "wqc_go q \<le> SPECT [qc_more q \<mapsto> lift_acost (2 *m K)]" for q by (rule go_spec)
    fix q assume I: "qc_outer n A s q" and g: "qc_more q"
    show "wqc_step TYPE('l) q \<le> SPECT (emb (\<lambda>q'. qc_outer n A s q' \<and>
        qc_pot m q' *m K + (2 *m K + (15 * qc_len n A q + 10) *m K + cost ''if'' 1 + cost ''call'' 1)
          \<le> qc_pot m q *m K) (lift_acost ((15 * qc_len n A q + 10) *m K)))"
      by (rule spec_postK[OF step_spec[OF V m room I g]]) (use pot_step in blast)
  qed
  have c: "qc_pot m q0 *m K + (2 *m K + cost ''if'' 1 + cost ''call'' 1) \<le> (qc_pot m q0 + 4) *m K"
  proof -
    have "qc_pot m q0 *m K + (2 *m K + cost ''if'' 1 + cost ''call'' 1) \<le>
        qc_pot m q0 *m K + (2 *m K + 1 *m K + 1 *m K)"
      unfolding costmult_one
      by (rule acost_add_mono_nat[OF acost_le_refl acost_add_mono_nat[OF
            acost_add_mono_nat[OF acost_le_refl k_if] k_call]])
    also have "\<dots> = (qc_pot m q0 + (2 + 1 + 1)) *m K" by (simp only: costmult_add_left)
    finally show ?thesis by simp
  qed
  show ?thesis by (rule spec_weaken[OF W c])
qed

theorem precheck_spec:
  assumes V: "valid_input n A s" and m: "m = length A"
    and n: "n < max_snat LENGTH('l::len2)"
    and room: "4 * ((length A + 1) * (mag A + 1)) < max_snat LENGTH('l)"
  shows "wpub_precheck TYPE('l) n m s A \<le>
    SPECT (emb (qc_post n A s) (lift_acost (precheck_time n m *m K)))"
proof -
  let ?R = "qc_rows n A"
  have s: "s < n" and E: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
    using V by (auto simp: valid_input_def list_all_iff)
  have r0: "length A + 1 \<le> (length A + 1) * (mag A + 1)" by simp
  have r1: "4 * length A + 1 < max_snat LENGTH('l)" using room r0 by linarith
  have r2: "4 * length A * mag A < max_snat LENGTH('l)"
  proof -
    have "4 * length A * mag A \<le> 4 * ((length A + 1) * (mag A + 1))"
      unfolding mult.assoc by (intro mult_le_mono2 mult_le_mono) simp_all
    then show ?thesis using room by linarith
  qed
  have mm: "m + m < max_snat LENGTH('l)" "(m + m) + (m + m) < max_snat LENGTH('l)"
    "(m + m) + (m + m) + 1 < max_snat LENGTH('l)" "m < max_snat LENGTH('l)"
    "2 * m + 1 < max_snat LENGTH('l)"
    using r1 m by linarith+
  have q4: "(m + m) + (m + m) = 4 * length A" using m by simp
  have lR: "n = length ?R" by (rule qc_rows(1)[OF V, symmetric])
  have Bk: "wpub_bucket_w TYPE('l) n m A \<le>
      SPECT (emb (\<lambda>r. r = map Some ?R) (lift_acost ((n + 7 * length A + 3) *m K)))"
  proof -
    have X: "simr (\<lambda>r p. r = map Some p) (2 *m Kpub_bucket) (tbucket fst (\<lambda>(_,v,z). (v,z)) n A)
        (wpub_bucket_w TYPE('l) n m A)" by (rule wpub_bucket_w_simr[OF n m mm(4,5) E])
    show ?thesis using X unfolding simr_def tbucket(1) pub_tbucket_time qc_rows_def
      by (rule spec_weaken) (rule costmult_mono_right[OF k_bk])
  qed
  note Lab = spec_weaken[OF wmsetup_labels_spec narray_new_K[OF k_new]]
  have s1: "s < length (replicate n False)" using s by simp
  have q0: "0 < length (replicate ((m + m) + (m + m) + 1) (0::nat))" by simp
  have Loop: "monadic_WHILEIT (\<lambda>_. True) wqc_go (wqc_step TYPE('l))
      (0, (m + m) + (m + m), True, (1, (replicate n False)[s:=True], replicate n 0,
        (replicate n False)[s:=True], (replicate ((m + m) + (m + m) + 1) 0)[0:=s]), map Some ?R) \<le>
      SPECT (emb (\<lambda>q. qc_outer n A s q \<and> \<not> qc_more q) (lift_acost ((195 * m + 33) *m K)))"
    unfolding q4
    by (rule spec_moreK[OF loop_spec[OF V m r1 r2 qc_init[OF V]]]) (simp add: qc_pot_def m)
  have tail: "(\<lambda>(qh,r,ok,(qt,mk,lab,qd,que),adj). doN {
        wdown_free TYPE('l) n adj; mop_free qd; mop_free que; RETURN (ok,mk,lab) }) x \<le>
      SPECT (emb (qc_post n A s) (lift_acost ((n + 1) *m K)))"
    if P: "qc_outer n A s x \<and> \<not> qc_more x" for x
  proof -
    obtain qh r ok st adj where x: "x = (qh,r,ok,st,adj)" by (cases x rule: prod_cases5) blast
    obtain qt mk lab qd que where st: "st = (qt,mk,lab,qd,que)" by (cases st rule: prod_cases5) blast
    have O: "qc_outer n A s (qh,r,ok,(qt,mk,lab,qd,que),adj)" and stop: "\<not> (qh < qt \<and> ok)"
      using P unfolding x st qc_more_def by simp_all
    have adj: "adj = map Some ?R" using O unfolding qc_outer_def prod.case by blast
    note D = spec_weaken[OF wdown_free_spec[OF lR n] costmult_mono_right[OF k_dfree]]
    show ?thesis unfolding x st prod.case adj mop_free_def nres_bind_left_identity
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF D])
       apply (rule spec_retK[where n=0])
       apply (rule qc_exit[OF V O stop])
      by simp
  qed
  show ?thesis unfolding wpub_precheck_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF Bk], hypsubst)
     apply (rule spec_bindK[OF new1], hypsubst)
     apply (rule spec_bindK[OF upd1[OF s1]], hypsubst)
     apply (rule spec_bindK[OF Lab], hypsubst)
     apply (rule spec_bindK[OF new1], hypsubst)
     apply (rule spec_bindK[OF upd1[OF s1]], hypsubst)
     apply (rule spec_assertK[OF mm(1)])
     apply (rule spec_bindK[OF specc2_K[OF k_add]], hypsubst)
     apply (rule spec_assertK[OF mm(2)])
     apply (rule spec_bindK[OF specc2_K[OF k_add]], hypsubst)
     apply (rule spec_assertK[OF mm(3)])
     apply (rule spec_bindK[OF specc2_K[OF k_add]], hypsubst)
     apply (rule spec_bindK[OF new1], hypsubst)
     apply (rule spec_bindK[OF upd1[OF q0]], hypsubst)
     apply (rule spec_bindK[where b="n + 1", OF Loop])
     apply (rule tail, assumption)
    by (unfold precheck_time_def, use m in linarith)
qed

end

end
