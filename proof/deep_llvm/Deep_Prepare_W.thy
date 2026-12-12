section \<open>From the marked parent to the sorted wide lists\<close>
theory Deep_Prepare_W
  imports Deep_Wide_Lists_W
begin

type_synonym prepared = "bool \<times> wnode \<times> nat \<times> nat \<times> nat \<times> nat list option list \<times> nat list option list
    \<times> nat list \<times> bool list \<times> seek_ws"

abbreviation "prepared_assn TY \<equiv> bool1_assn \<times>\<^sub>a wnode_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY
    \<times>\<^sub>a bk_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a seek_ws_assn TY"

text \<open>On a heavy ending the node is already complete, so release
  the final pass. On a successful division reuse the empty buckets
  of the search workspace to prepare the wide lists. The two groups
  return these same buckets, empty again.\<close>

definition wclassify_rows :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wwide_output \<Rightarrow>
    nat list option list \<Rightarrow> (wwide_arrays,ecost) nrest" where
  "wclassify_rows TY seen Ps np num rows bk = MIf seen
    (doN {
       wclear_pass TY num rows;
       ls \<leftarrow> mop_oarray_new 0;
       rs \<leftarrow> mop_oarray_new 0;
       RETURN (0,0,ls,rs,bk) })
    (wgroup_lists TY Ps np num rows bk)"

sepref_register "wclassify_rows TYPE('l::len2)"

sepref_def wclassify_rows_impl is "uncurry5 (PR_CONST (wclassify_rows TYPE('l::len2)))"
  :: "(bool1_assn)\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wwide_output_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wwide_arrays_assn TYPE('l)"
  unfolding PR_CONST_def wclassify_rows_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wclassify :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> drive_out \<Rightarrow> (prepared,ecost) nrest" where
  "wclassify TY np x = (case x of (seen,nd,num,rows,ps,a,cfg,u,v,p,q,bk,wm) \<Rightarrow> doN {
     (nl,nr,ls,rs,bk) \<leftarrow> wclassify_rows TY seen ps np num rows bk;
     RETURN (seen,nd,num,nl,nr,ls,rs,ps,a,cfg,u,v,p,q,bk,wm) })"

definition wprepare :: "'l::len2 itself \<Rightarrow> wide_sizes \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    bool list \<Rightarrow> seek_ws \<Rightarrow> (prepared,ecost) nrest" where
  "wprepare TY sizes Ps np a m = doN {
     x \<leftarrow> wlaunch TY sizes Ps np a m;
     wclassify TY np x }"

sepref_register "wclassify TYPE('l::len2)" "wprepare TYPE('l::len2)"

sepref_def wclassify_impl is "uncurry (PR_CONST (wclassify TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (drive_out_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a prepared_assn TYPE('l)"
  unfolding PR_CONST_def wclassify_def
  by sepref_solver

sepref_def wprepare_impl is "uncurry4 (PR_CONST (wprepare TYPE('l::len2)))"
  :: "(wide_sizes_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (seek_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a prepared_assn TYPE('l)"
  unfolding PR_CONST_def wprepare_def
  by sepref_solver

lemma classify_costs:
  "Kwide_replay \<le> Klaunch" "Kouter_drop \<le> Klaunch"
  "cost ''if'' 1 \<le> Klaunch" "cost'_narray_new 0 \<le> Klaunch"
  unfolding Klaunch_def Kdrive_def Kturn_def Klocate_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans
      retry_costs(1) judge_costs(3))+

context candidate_attempt
begin

definition prepared_answer where
  "prepared_answer sol Ps a B epoch_max y \<longleftrightarrow>
    (case y of (seen,nd,num,nl,nr,ls,rs,ps,marks,m) \<Rightarrow>
      ps = Ps \<and> marks = a \<and>
      (\<exists>Y. locate_state m Y \<and> rws_ok Y \<and> wmag B (xws Y) \<and> ep (xws Y) \<le> epoch_max) \<and>
      num < 2^(2^e) \<and>
      (if seen then nl = 0 \<and> nr = 0 \<and> ls = [] \<and> rs = [] \<and>
          wnode_full nd \<and> nsorted (wnab Ps nd) \<and> sol = Some (Inl (nabs (wnab Ps nd)))
       else nd = vacant_node \<and> (\<exists>bk::nat list list. list_result sol num bk (nl,nr,ls,rs,map Some bk))))"

lemma drive_size:
  assumes run: "drive_answer sol Ps a B epoch_max (seen,nd,num,rows,ps,marks,m)"
  shows "num < 2^(2^e) \<and> (\<exists>rs. rows = map Some rs \<and> num = length rs)"
proof -
  obtain cs xs rs where good: "attempt_centers_ok cs" "list_all2 saved_ok cs (map wsaved_abs xs)"
    "num = length xs" "length rs = num" "rows = map Some rs"
    using run unfolding drive_answer_def prod.case
    apply (elim conjE exE)
    by (rule that, assumption+)
  have count: "num = length cs" using list_all2_lengthD[OF good(2)] good(3) by simp
  show ?thesis by (rule conjI[OF saved_strict[OF good(1), folded count]],
     rule exI[of _ rs], rule conjI[OF good(5) good(4)[symmetric]])
qed

lemma drive_workspace:
  assumes run: "drive_answer sol Ps a B epoch_max (seen,nd,num,rows,ps,marks,m)"
  obtains u v p q bk wm Y where
    "ps = Ps" "marks = a" "m = (locate_cfg,u,v,p,q,map Some bk,wm)" "emptied N bk"
    "locate_state m Y" "rws_ok Y" "wmag B (xws Y)" "ep (xws Y) \<le> epoch_max"
proof -
  obtain Y where equal: "ps = Ps" "marks = a" and R: "locate_state m Y"
    and W: "rws_ok Y" "wmag B (xws Y)" "ep (xws Y) \<le> epoch_max"
    using run unfolding drive_answer_def prod.case
    apply (elim exE conjE)
    subgoal for Y cs xs rs result by (rule that[of Y], assumption+)
    done
  obtain u v p q bk ws where y: "Y = (u,v,p,q,bk,ws)" by (cases Y) auto
  have init: "emptied N bk" using W(1) unfolding y rws_ok_def prod.case by blast
  obtain wm where h: "fst m = locate_cfg" "snd m = (u,v,p,q,map Some bk,wm)"
    using R unfolding y seek_state_def prod.case
    apply (elim conjE exE)
    subgoal for wm by (rule that[of wm], assumption+)
    done
  show thesis by (rule that[of u v p q bk wm Y, OF equal _ init R W]) (simp only: h(1,2)[symmetric] prod.collapse)
qed

definition class_rows where
  "class_rows sol seen num bk y \<longleftrightarrow>
    (if seen then y = (0,0,[],[],map Some bk) else list_result sol num bk y)"

lemma wclassify_rows_bound:
  assumes run: "drive_answer sol Ps a B epoch_max (seen,nd,num,rows,ps,marks,m)"
    and a: "length a = N" "marked a = P" and C: "bconst B"
    and large: "6 \<le> b" "e = deep_exponent b"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and ps: "sorted_wrt (<) Ps" "set Ps = P" and init: "emptied N bk"
  shows "wclassify_rows TYPE('l) seen Ps (length Ps) num rows (map Some bk) \<le> SPECT
     (emb (class_rows sol seen num bk) (lift_acost ((group_list_ticks (card P) num + 1) *m Klaunch)))"
proof (unfold wclassify_rows_def, rule mif_K[OF _ _ classify_costs(3)])
  assume s: "seen"
  obtain rs where n: "num < 2^(2^e)" "rows = map Some rs" "num = length rs"
    using drive_size[OF run]
    apply (elim conjE exE)
    subgoal for rs by (rule that[of rs], assumption+)
    done
  note cap = less_trans[OF n(1) retry_table_fits[OF large C fit]]
  note clear = spec_weaken[OF wclear_pass_spec[OF n(3) cap] costmult_mono_right[OF classify_costs(2)]]
  note alloc = spec_oneK[OF oarray_new_spec classify_costs(4)]
  show "(doN {
       wclear_pass TYPE('l) num rows;
       ls \<leftarrow> mop_oarray_new 0;
       rs \<leftarrow> mop_oarray_new 0;
       RETURN (0,0,ls,rs,map Some bk) }) \<le> SPECT
    (emb (class_rows sol seen num bk) (lift_acost (group_list_ticks (card P) num *m Klaunch)))"
    unfolding n(2)
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF clear], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: class_rows_def if_P[OF s] replicate_0)
    unfolding group_list_ticks_def by linarith
next
  assume s: "\<not>seen"
  have f: "seen = False" using s by simp
  note two = wgroup_lists_bound[OF run[unfolded f] a C large fit ps init]
  show "wgroup_lists TYPE('l) Ps (length Ps) num rows (map Some bk) \<le> SPECT
    (emb (class_rows sol seen num bk) (lift_acost (group_list_ticks (card P) num *m Klaunch)))"
    by (rule spec_postK[OF spec_weaken[OF two costmult_mono_right[OF classify_costs(1)]]])
       (simp only: class_rows_def if_not_P[OF s])
qed

lemma class_rows_unpack:
  assumes out: "class_rows sol seen num bk (nl,nr,ls,rs,bs)"
  shows "bs = map Some bk"
    "if seen then nl = 0 \<and> nr = 0 \<and> ls = [] \<and> rs = []
     else list_result sol num bk (nl,nr,ls,rs,map Some bk)"
proof -
  show eq: "bs = map Some bk" using out
    unfolding class_rows_def list_result_def Let_def prod.inject by (cases seen; auto)
  show "if seen then nl = 0 \<and> nr = 0 \<and> ls = [] \<and> rs = []
     else list_result sol num bk (nl,nr,ls,rs,map Some bk)"
    using out unfolding class_rows_def eq by (cases seen; simp)
qed

lemma drive_case:
  assumes run: "drive_answer sol Ps a B epoch_max (seen,nd,num,rows,ps,marks,m)"
  shows "if seen then wnode_full nd \<and> nsorted (wnab Ps nd) \<and> sol = Some (Inl (nabs (wnab Ps nd)))
         else nd = vacant_node"
  using run unfolding drive_answer_def prod.case
  apply (cases seen; simp only: if_True if_False; elim exE conjE)
   apply (intro conjI, assumption, assumption, erule trans, erule arg_cong)
  by assumption

theorem wclassify_bound:
  assumes run: "drive_answer sol Ps a B epoch_max x"
    and a: "length a = N" "marked a = P" and C: "bconst B"
    and large: "6 \<le> b" "e = deep_exponent b"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and ps: "sorted_wrt (<) Ps" "set Ps = P"
    and pay: "\<And>num. num < 2^(2^e) \<Longrightarrow> group_list_ticks (card P) num + 1 \<le> fee"
  shows "wclassify TYPE('l) (length Ps) x \<le> SPECT
     (emb (prepared_answer sol Ps a B epoch_max) (lift_acost (fee *m Klaunch)))"
proof -
  obtain seen nd num rows vs marks m where x: "x = (seen,nd,num,rows,vs,marks,m)" by (cases x) auto
  note step = run[unfolded x]
  obtain u v pa qa bk wm Y where eq: "vs = Ps" "marks = a" "m = (locate_cfg,u,v,pa,qa,map Some bk,wm)"
    and init: "emptied N bk" and W: "locate_state m Y" "rws_ok Y" "wmag B (xws Y)" "ep (xws Y) \<le> epoch_max"
    by (rule drive_workspace[OF step])
  note small = conjunct1[OF drive_size[OF step]]
  note sort = spec_moreK[OF wclassify_rows_bound[OF step a C large fit ps init] pay[OF small]]
  show ?thesis unfolding wclassify_def x eq prod.case
    apply (rule spec_bindK[where b=0, OF sort, unfolded add_0_right])
    subgoal premises rows for z
    proof -
      obtain nl nr ls rs bs where z: "z = (nl,nr,ls,rs,bs)" by (cases z) auto
      note out = class_rows_unpack[OF rows[unfolded z]]
      have result: "if seen then nl = 0 \<and> nr = 0 \<and> ls = [] \<and> rs = [] \<and>
          wnode_full nd \<and> nsorted (wnab Ps nd) \<and> sol = Some (Inl (nabs (wnab Ps nd)))
        else nd = vacant_node \<and> (\<exists>bk::nat list list. list_result sol num bk (nl,nr,ls,rs,map Some bk))"
        using drive_case[OF step] out(2) by (cases seen; simp; blast)
      show ?thesis unfolding z prod.case out(1)
        apply (rule spec_retK)
        unfolding prepared_answer_def prod.case
        apply (intro conjI refl small result)
        by (rule exI[of _ Y], intro conjI W[unfolded eq(3)])
    qed
    done
qed

end

context deep_word_call
begin

lemma list_ticks_fit:
  assumes num: "num < 2^(2^deep_exponent bb)"
  shows "group_list_ticks (card X) num + 1 \<le> loop_limit Q X"
proof -
  let ?t = "(2::nat)^deep_exponent bb" and ?n = "group_list_ticks (card X) num"
  have one: "1 \<le> ?n" unfolding group_list_ticks_def by simp
  have t: "?t \<le> ?t^2" by (simp add: power2_eq_square)
  have L: "((2::nat)^bb)^2 \<le> bL" unfolding A.L_band by (rule power_increasing) simp_all
  have F: "2*35 \<le> loop_factor Q" by (simp add: loop_factor_def)
  have "(?n+1) * (bb*?t) \<le> (2*?n) * (bb*?t^2)"
    by (rule mult_le_mono[OF _ mult_le_mono2[OF t]]) (use one in arith)
  also have "\<dots> = 2 * (?n * (bb*?t^2))" by (simp only: mult.assoc)
  also have "\<dots> \<le> 2 * (35 * A.G.vol X * ((2::nat)^bb)^2)"
    by (rule mult_le_mono2[OF A.group_list_rate[OF enabled(1) refl num]])
  also have "\<dots> \<le> loop_factor Q * A.G.vol X * bL"
    by (simp only: mult.assoc[symmetric], rule mult_le_mono[OF mult_le_mono1[OF F] L])
  finally have step: "((?n+1) * (bb*?t)) div (bb*?t) \<le>
      (loop_factor Q * A.G.vol X * bL) div (bb*?t)" by (rule div_le_mono)
  have pos: "0 < bb" using enabled(1) by simp
  have cancel: "(u * (bb*?t)) div (bb*?t) = u" for u by (simp add: pos)
  show ?thesis using step[unfolded cancel] unfolding loop_limit_def pf A.G.vol_def by simp
qed

theorem wprepare_bound:
  assumes SQ: "SHw \<le> Q * Suc (floor_sqrt bandL)"
    and ps: "sorted_wrt (<) Ps" "set Ps = X" and a: "length a = N" "A.marked a = X"
    and ml: "length ms = N" and C: "BC B" and bt: "Tm < length btab"
    and fit: "(4*B+8)*(4*B+8)*(4*B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and W: "A.rws_ok W" "A.wmag (4*B) (A.xws W)" and R: "A.locate_state (A.locate_cfg,wm) W"
    and bud: "A.ep (A.xws W) + loop_limit Q X \<le> 4*B"
  shows "wprepare TYPE('l) A.locate_sizes Ps (length Ps) a (A.locate_cfg,wm) \<le>
    SPECT (emb (A.prepared_answer A.launch_result Ps a (4*B) (A.ep (A.xws W) + A.launch_ticks))
       (lift_acost ((2*loop_limit Q X) *m Klaunch)))"
proof -
  note start = wloop_bound[OF SQ ps a ml C bt fit W R bud]
  note const = candidate_constants(1)[OF diam(1) dmax C]
  have twice: "2 * loop_limit Q X = loop_limit Q X + loop_limit Q X" by arith
  show ?thesis unfolding wprepare_def twice
    apply (rule spec_bindK[OF start])
    by (rule A.wclassify_bound[OF _ a const enabled(1) refl fit(1) ps list_ticks_fit], assumption)
qed

lemmas wprepare_llvm =
  llvm_costed_refinement[OF wprepare_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wprepare_bound]

end

text \<open>The preparation uses twice the loop allowance at each internal
  call. Keep the multiplier explicit so other stages can charge the
  same tree without repeating the conservation argument.\<close>

context word_rows
begin

definition local_scale_credits where
  "local_scale_credits u Q c = (if 6 \<le> bandb then
      tsum (\<lambda>s. if children s = [] then 0 else
        real (Sum_any (the_acost ((u * loop_limit Q (piece s)) *m Klaunch))))
        (deep_calls c (Suc (volume+4*N)) V (4*N)) else 0)"

lemma local_scale_multiple:
  "local_scale_credits u Q c = real u * loop_scale_credits Q c"
proof -
  have eq: "(\<lambda>s. if children s = [] then 0 else
        real (Sum_any (the_acost ((u * loop_limit Q (piece s)) *m Klaunch)))) =
      (\<lambda>s. real u * loop_call_credits Q s)"
    by (rule ext) (simp only: loop_call_credits_def sum_credits_mult of_nat_mult mult.assoc
        mult_zero_right split: if_splits; blast)
  show ?thesis
    by (simp only: local_scale_credits_def loop_scale_credits_def eq tsum_cmult mult_zero_right split: if_splits; blast)
qed

end

context unbounded_compaction
begin

interpretation Loop: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

theorem local_input_credits:
  "sum_list (map (Loop.local_scale_credits u 1270) Loop.deep_scales) \<le>
     real u * (loop_vector_size * ((log 2 (real n * real (weight_bound A)) + 3) *
       (72 * real (loop_factor 1270) * real (3 * min (length A) (n*n) + 1) * (input_ratio n)^2)))"
proof -
  have eq: "Loop.local_scale_credits u 1270 = (\<lambda>c. real u * Loop.loop_scale_credits 1270 c)"
    by (rule ext, rule Loop.local_scale_multiple)
  show ?thesis unfolding eq sum_list_const_mult
    by (rule mult_left_mono[OF loop_input_credits], simp)
qed

lemmas prepare_input_credits = local_input_credits[where u=2]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms deep_word_call.wprepare_llvm unbounded_compaction.prepare_input_credits})
  then () else error "Unexpected oracle in the timed preparation of wide lists"
\<close>

end
