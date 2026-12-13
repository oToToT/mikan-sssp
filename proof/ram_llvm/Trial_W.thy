section \<open>Choosing an answer from the two directed searches\<close>
theory Trial_W
  imports Array_Costs
begin

type_synonym wtr = "bool \<times> bool \<times> bool \<times> (nat \<times> nat) list \<times> nat \<times> nat \<times> nat \<times> nat"

definition wearly :: "wrs \<Rightarrow> (nat \<times> nat) list \<Rightarrow> wrs \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (wtr, ecost) nrest" where
  "wearly z1 p1 z2 p2 = (case z1 of (l1, h1, a1, b1, c1, d1) \<Rightarrow> case z2 of (l2, h2, a2, b2, c2, d2) \<Rightarrow>
     MIf l1 (RETURN (True, False, True, p1, a1, b1, c1, d1))
       (MIf h1 (MIf l2 (RETURN (True, False, False, p2, a2, b2, c2, d2))
                  (MIf h2 (RETURN (True, True, False, p1, 0, 0, 0, 0)) (RETURN (False, False, False, p1, 0, 0, 0, 0))))
         (MIf l2 (RETURN (True, False, False, p2, a2, b2, c2, d2)) (RETURN (False, False, False, p1, 0, 0, 0, 0)))))"

abbreviation wtr_assn :: "'l::len2 itself \<Rightarrow> wtr \<Rightarrow> _ \<Rightarrow> assn" where
  "wtr_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY
     \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

sepref_register wearly

sepref_def wearly_impl is "uncurry3 wearly"
  :: "(wrs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (wrs_assn TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wtr_assn TYPE('l)"
  supply dyn_free[OF is_init_snat2, sepref_frame_free_rules]
  unfolding wearly_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

subsection \<open>Specifications of the pieces\<close>

definition wtab :: "wtr \<Rightarrow> rtrial option" where
  "wtab x = (case x of (f, h, out, pts, a, b, c1, c2) \<Rightarrow>
     if f then Some (if h then RTHeavy else RTCut out (map hrec pts) a b c1 c2) else None)"

method early_case = (rule emb_leI, simp add: wtab_def zab_def rearly_def,
  (unfold lift_acost_propagate lift_acost_cost)?, sc_solve, simp add: sym_cost_simps lift_acost_zero)

lemma wearly_spec:
  "wearly z1 p1 z2 p2 \<le> SPECT (emb (\<lambda>x. wtab x = rearly (map hrec p1) (zab z1) (map hrec p2) (zab z2))
     (lift_acost (cost ''if'' 4)))"
proof -
  obtain l1 h1 a1 b1 c1 d1 where z1: "z1 = (l1, h1, a1, b1, c1, d1)" by (cases z1) auto
  obtain l2 h2 a2 b2 c2 d2 where z2: "z2 = (l2, h2, a2, b2, c2, d2)" by (cases z2) auto
  show ?thesis unfolding z1 z2 wearly_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    by early_case+
qed

lemma split6: obtains x1 x2 x3 x4 x5 x6 where "x = (x1, x2, x3, x4, x5, x6)"
  by (rule that[of "fst x" "fst (snd x)" "fst (snd (snd x))" "fst (snd (snd (snd x)))" "fst (snd (snd (snd (snd x))))"
      "snd (snd (snd (snd (snd x))))"]) simp

subsection \<open>Unmarking vertices and storing a list of cuts\<close>

subsection \<open>Unmarking\<close>

text \<open>Unmark the vertices of the first \<open>a\<close> records and take their mass off the volume.\<close>

definition wumbody :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool list \<times> nat
    \<Rightarrow> (bool list \<times> nat, ecost) nrest" where
  "wumbody TY n mass pts k x = (case x of (ua, v) \<Rightarrow> doN {
     p \<leftarrow> mop_dnth pts k;
     (case p of (d, u) \<Rightarrow> doN {
       c \<leftarrow> SPECc2 ''icmp_slt'' (<) u n;
       MIf c (doN {
         m \<leftarrow> mop_array_nth ua u;
         MIf m (doN {
           ua \<leftarrow> mop_array_upd ua u False;
           mu \<leftarrow> mop_array_nth mass u;
           v \<leftarrow> wsubz v mu;
           RETURN (ua, v) }) (RETURN (ua, v)) }) (RETURN (ua, v)) }) })"

definition wunmark :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat
    \<Rightarrow> (bool list \<times> nat, ecost) nrest" where
  "wunmark TY n mass pts a ua v = doN {
     l \<leftarrow> mop_dlen pts;
     c \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) a l;
     m \<leftarrow> MIf c (RETURN a) (RETURN l);
     wfor TY 0 m (\<lambda>k x. wumbody TY n mass pts k x) (ua, v) }"

sepref_register "wumbody TYPE('l::len2)" "wunmark TYPE('l::len2)"

sepref_def wumbody_impl is "uncurry4 (PR_CONST (wumbody TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a array_assn bool1_assn \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wumbody_def
  by sepref

sepref_def wunmark_impl is "uncurry5 (PR_CONST (wunmark TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a array_assn bool1_assn \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wunmark_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

type_synonym wcut = "bool \<times> (nat \<times> nat) list \<times> nat \<times> nat \<times> nat \<times> nat"

abbreviation wcut_assn :: "'l::len2 itself \<Rightarrow> wcut \<Rightarrow> _ \<Rightarrow> assn" where
  "wcut_assn TY \<equiv> bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

fun rj :: "rtrial \<Rightarrow> rcover \<Rightarrow> rcover" where
  "rj (RTCut out ps a b c1 c2) c = rjoin out (RTCut out ps a b c1 c2) c"
| "rj RTHeavy c = c"

subsection \<open>Unmarking as a counted fold\<close>

lemma tfold0_map: "tfold0 f (map h xs) s = tfold0 (\<lambda>x. f (h x)) xs s"
  by (induction xs arbitrary: s) simp_all

lemma tfold0_nth: "tfold0 f xs s = tfold0 (\<lambda>k. f (xs ! k)) [0..<length xs] s"
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have u: "[0..<length (x # xs)] = 0 # map Suc [0..<length xs]" by (simp add: upt_conv_Cons map_Suc_upt)
  show ?case unfolding u by (simp add: tfold0_map Cons.IH)
qed

definition blk_um :: "(char list, nat) acost" where
  "blk_um = mop_array_nth_cost + cost ''icmp_slt'' 1 + cost ''if'' 1 + mop_array_nth_cost + cost ''if'' 1
     + mop_array_upd_cost + mop_array_nth_cost + blk_sz"

definition Ku :: "(char list, nat) acost" where
  "Ku = blk_um + (for_it_cost + (for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1))"

lemma wfR2_blk_um: "wfR2 blk_um" unfolding blk_um_def blk_sz_def by simp

context band_ram
begin

definition umg :: "helem \<Rightarrow> bool list \<times> nat \<Rightarrow> (bool list \<times> nat) tick" where
  "umg p x = (case x of (ua, v) \<Rightarrow> do {
     g \<leftarrow> step 4 (snd p < N \<and> ua ! snd p);
     if g then do { ub \<leftarrow> step 3 (ua[snd p := False]); u \<leftarrow> step 3 (v - mass ! snd p); tret (ub, u) }
     else tret (ua, v) })"

lemma unmark_fold: "tval (unmark ua v a ps) = tval (tfold0 umg (take a ps) (ua, v)) \<and>
    ttime (unmark ua v a ps) = ttime (tfold0 umg (take a ps) (ua, v)) + 1"
proof (induction ps arbitrary: a ua v)
  case Nil then show ?case by (cases a) simp_all
next
  case (Cons p ps) then show ?case by (cases a) (auto simp: umg_def)
qed

lemma umg_time: "4 \<le> ttime (umg p x)" by (cases x) (simp add: umg_def)

lemma wumbody_spec:
  assumes j: "j < length pts" and n: "n = N" and ml: "length mass = N" and l: "length ua = N"
  shows "wumbody TYPE('l::len2) n mass pts j (ua, v) \<le> SPECT (emb (\<lambda>x. x = tval (umg (hrec (pts ! j)) (ua, v)))
    (lift_acost blk_um))"
  unfolding wumbody_def prod.case mop_dnth_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def
    mop_list_set_def wsubz_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto simp: umg_def hrec_def n; fail),
      (unfold blk_um_def blk_sz_def lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
    | (simp add: n ml l j; fail))+
  done

lemma umg_len: "length (fst (tval (umg p x))) = length (fst x)" by (cases x) (simp add: umg_def)

lemma Ku_it: "blk_um + for_it_cost \<le> Ku"
  unfolding Ku_def by (intro acost_add_mono_nat acost_le_refl acost_le_add_right_trans)

lemma Ku_ex: "for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1 \<le> Ku"
  unfolding Ku_def by (rule acost_le_add_left_trans, rule acost_le_add_left_trans, rule acost_le_refl)

lemma wunmark_spec:
  assumes n: "n = N" and ml: "length mass = N" and l: "length ua = N" and am: "min a (length pts) < max_snat LENGTH('l::len2)"
  shows "wunmark TYPE('l) n mass pts a ua v \<le> SPECT (emb (\<lambda>x. x = tval (unmark ua v a (map hrec pts)))
    (lift_acost (ttime (unmark ua v a (map hrec pts)) *m Ku)))"
proof -
  let ?ps = "take a (map hrec pts)"
  let ?m = "min a (length pts)"
  let ?f = "\<lambda>k. umg (?ps ! k)"
  let ?R = "\<lambda>k t s. t = s \<and> length (fst s) = N"
  have lm: "length ?ps = ?m" by simp
  have F: "tfold0 umg ?ps (ua, v) = tfold0 ?f [0..<?m] (ua, v)" using tfold0_nth[of umg ?ps] lm by simp
  have U: "tval (unmark ua v a (map hrec pts)) = tval (tfold0 ?f [0..<?m] (ua, v))"
    "ttime (unmark ua v a (map hrec pts)) = ttime (tfold0 ?f [0..<?m] (ua, v)) + 1"
    using unmark_fold[of ua v a "map hrec pts"] F by simp_all
  have W: "wfor TYPE('l) 0 ?m (\<lambda>k x. wumbody TYPE('l) n mass pts k x) (ua, v)
      \<le> SPECT (emb (\<lambda>t. ?R (?m - 0) t (tval (tfold0 ?f [0..<?m] (ua, v))))
        (lift_acost (ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + for_exit_cost)))"
  proof (rule wfor_tfold0[where R = ?R])
    show "0 \<le> ?m" by simp
    show "?m < max_snat LENGTH('l)" by (rule am)
    show "?R 0 (ua, v) (ua, v)" using l by simp
    show "wfR2 blk_um" by (rule wfR2_blk_um)
    show "blk_um + for_it_cost \<le> blk_um + for_it_cost" by (rule acost_le_refl)
  next
    fix q assume "q < ?m - 0"
    show "0 < ttime (?f (0 + q) (fstate ?f [0..<?m] (ua, v) q))" using umg_time by (simp add: less_le_trans[OF _ umg_time])
  next
    fix q t assume q: "q < ?m - 0" and R: "?R q t (fstate ?f [0..<?m] (ua, v) q)"
    obtain ua1 v1 where s1: "fstate ?f [0..<?m] (ua, v) q = (ua1, v1)" by (cases "fstate ?f [0..<?m] (ua, v) q")
    have t: "t = (ua1, v1)" "length ua1 = N" using R s1 by simp_all
    have kp: "q < length pts" "?ps ! q = hrec (pts ! q)" using q by simp_all
    note S = wumbody_spec[OF kp(1) n ml t(2), of v1]
    have tl: "1 \<le> ttime (umg (hrec (pts ! q)) (ua1, v1))" using umg_time[of "hrec (pts ! q)" "(ua1, v1)"] by linarith
    have C: "blk_um \<le> ttime (umg (hrec (pts ! q)) (ua1, v1)) *m blk_um" by (rule le_nK[OF acost_le_refl tl])
    show "simr (?R (Suc q)) blk_um (?f (0 + q) (fstate ?f [0..<?m] (ua, v) q)) (wumbody TYPE('l) n mass pts (0 + q) t)"
    proof -
      have S': "wumbody TYPE('l) n mass pts q (ua1, v1) \<le> SPECT (emb (\<lambda>x. x = tval (umg (hrec (pts ! q)) (ua1, v1)))
          (lift_acost (ttime (umg (hrec (pts ! q)) (ua1, v1)) *m blk_um)))" by (rule spec_weaken[OF S C])
      have L: "length (fst (tval (umg (hrec (pts ! q)) (ua1, v1)))) = N" using umg_len[of "hrec (pts ! q)" "(ua1, v1)"] t(2)
        by simp
      show ?thesis unfolding simr_def s1 t(1) kp(2) add_0 using S' L
        by (elim order_trans) (auto simp: le_fun_def emb'_def)
    qed
  qed
  have hn: "ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + (for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1)
      \<le> ttime (unmark ua v a (map hrec pts)) *m Ku"
  proof -
    have "ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + (for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1)
        \<le> ttime (tfold0 ?f [0..<?m] (ua, v)) *m Ku + 1 *m Ku"
      by (intro acost_add_mono_nat costmult_mono_right[OF Ku_it] le_nK[OF Ku_ex]) simp
    also have "\<dots> = ttime (unmark ua v a (map hrec pts)) *m Ku" unfolding U(2) by (simp only: costmult_add_left)
    finally show ?thesis .
  qed
  have fin: "Some (cost ''if'' 1 + (0 + lift_acost 0 + cost ''icmp_sle'' 1) +
      lift_acost (ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + for_exit_cost))
    \<le> emb (\<lambda>x. x = tval (unmark ua v a (map hrec pts))) (lift_acost (ttime (unmark ua v a (map hrec pts)) *m Ku)) t"
    if "?R (?m - 0) t (tval (tfold0 ?f [0..<?m] (ua, v)))" for t
    apply (rule emb_leI)
    subgoal using that U(1) by simp
    apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
    unfolding lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  show ?thesis unfolding wunmark_def mop_dlen_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises pb for x
    proof -
      have mm: "min a (length pts) = a" using pb by simp
      show ?thesis by (rule gwp_use_spec[OF W[unfolded mm]]) (rule fin[unfolded mm])
    qed
    subgoal premises pb for x
    proof -
      have mm: "min a (length pts) = length pts" using pb by simp
      show ?thesis unfolding pb(1) by (rule gwp_use_spec[OF W[unfolded mm]]) (rule fin[unfolded mm])
    qed
    done
qed

end

definition cutab :: "wcut \<Rightarrow> rtrial" where
  "cutab c = (case c of (out, pts, a, b, c1, c2) \<Rightarrow> RTCut out (map hrec pts) a b c1 c2)"

definition fkab :: "nat \<Rightarrow> nat \<Rightarrow> rcover option option" where
  "fkab fk sc = (if fk = 0 then None else Some (if fk = 2 then Some (RCenter sc)
     else if fk = 3 then Some (RSide True []) else if fk = 4 then Some (RSide False []) else None))"

definition cuts_ok :: "nat \<Rightarrow> wcut option list \<Rightarrow> rtrial list \<Rightarrow> bool" where
  "cuts_ok nc cuts zs \<longleftrightarrow> nc \<le> length cuts \<and> (\<forall>j<nc. cuts ! j \<noteq> None) \<and> (\<forall>j<length cuts. nc \<le> j \<longrightarrow> cuts ! j = None)
     \<and> zs = rev (map (cutab \<circ> the) (take nc cuts))"

lemma cuts_ok_add:
  assumes "cuts_ok nc cuts zs" "nc < length cuts"
  shows "cuts ! nc = None" "cuts_ok (Suc nc) (cuts[nc := Some c]) (cutab c # zs)"
proof -
  show "cuts ! nc = None" using assms unfolding cuts_ok_def by blast
  have t: "take (Suc nc) (cuts[nc := Some c]) = take nc cuts @ [Some c]"
    using assms(2) by (simp add: take_Suc_conv_app_nth take_update_swap list_update_append)
  show "cuts_ok (Suc nc) (cuts[nc := Some c]) (cutab c # zs)"
    using assms unfolding cuts_ok_def t by (auto simp: nth_list_update simp del: not_None_eq)
qed

definition blk_kb :: "(char list, nat) acost" where
  "blk_kb = cost ''load'' 1 + cost ''ofs_ptr'' 2 + cost ''if'' 2 + cost ''add'' 2 + cost ''and'' 1 + cost ''store'' 1"

lemma wfR2_blk_kb: "wfR2 blk_kb" unfolding blk_kb_def by simp

definition con :: "bool \<Rightarrow> rtrial \<Rightarrow> bool" where
  "con sd z = (case z of RTCut out ps a b c1 c2 \<Rightarrow> out = sd | RTHeavy \<Rightarrow> False)"

lemma fold_rj_center: "fold rj zs (RCenter s) = RCenter s"
proof (induction zs)
  case (Cons z zs) then show ?case by (cases z) simp_all
qed simp

lemma fold_rj_side: "fold rj zs (RSide sd xs) = RSide sd (filter (con sd) (rev zs) @ xs)"
proof (induction zs arbitrary: xs)
  case (Cons z zs) then show ?case by (cases z) (simp_all add: con_def)
qed simp

end
