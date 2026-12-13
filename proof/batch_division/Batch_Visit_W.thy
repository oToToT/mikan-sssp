section \<open>A complete visit to one compact target\<close>
theory Batch_Visit_W
  imports Batch_Intersect_W
begin

type_synonym wvisit = "bool \<times> wseed_view \<times> nat list \<times> wseed_rows \<times> wws"
abbreviation "wvisit_assn TY \<equiv> bool1_assn \<times>\<^sub>a wseed_view_assn TY \<times>\<^sub>a cpnat_assn TY
    \<times>\<^sub>a wseed_rows_assn TY \<times>\<^sub>a wws_assn TY"

definition wvisit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> seed_params \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wseed_rows \<Rightarrow> wws
    \<Rightarrow> (wvisit,ecost) nrest" where
  "wvisit TY r lt eid1 eid2 cst read_mass bt params N T g ua vs z buf rows ws = doN {
    (go,a,j,bf) \<leftarrow> wtarget_scan TY read_mass ua vs z buf;
    MIf go (doN {
      (view,rs,wm) \<leftarrow> wsearch_seeds TY r lt eid1 eid2 cst read_mass bt params N T a g ua bf j rows ws;
      RETURN (True,view,bf,rs,wm) })
      (doN {
        u \<leftarrow> mop_dempty (wpair_assn TY) TY;
        v \<leftarrow> mop_dempty (wpair_assn TY) TY;
        RETURN (False,(False,False,u,v,(False,True,0,0,0,0)),bf,rows,ws) }) }"

sepref_register "wvisit TYPE('l::len2)"

sepref_def wvisit_impl is "uncurry16 (PR_CONST (wvisit TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (seed_params_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpnat_assn TYPE('l))\<^sup>d *\<^sub>a (wseed_rows_assn TYPE('l))\<^sup>d *\<^sub>a (wws_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a wseed_view_assn TYPE('l) \<times>\<^sub>a cpnat_assn TYPE('l) \<times>\<^sub>a wseed_rows_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wvisit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Kvisit :: "(char list,nat) acost" where
  "Kvisit = Ktarget + Ksearch_seeds"

lemma wfR2_Kvisit: "wfR2 Kvisit"
  unfolding Kvisit_def by (simp add: wfR2_Ksearch_seeds wfR2_Ktarget)

lemma visit_parts: "Ktarget \<le> Kvisit" "Ksearch_seeds \<le> Kvisit"
  unfolding Kvisit_def by (rule acost_le_add_nat, rule acost_le_add_left)

lemma visit_view: "Kseed_view \<le> Kvisit"
  by (rule acost_le_trans_nat[OF search_parts(2) visit_parts(2)])

context band_ram
begin

definition ready_wide :: "wstate \<Rightarrow> bool" where
  "ready_wide ws = (case ws of (lab,seen,q,t) \<Rightarrow> length lab = Suc (Suc N) \<and> length seen = Suc (Suc N) \<and>
    (\<forall>v<Suc (Suc N). seen!v < t) \<and> RK.rq_inv q \<and> RK.recs (fst (snd q)) = {#} \<and> fst q = 0)"

definition trace_on where
  "trace_on U ps \<longleftrightarrow> distinct (map snd ps) \<and> sorted (map fst ps) \<and> set (map snd ps) \<subseteq> U"

definition heavy_on where
  "heavy_on U S out ps \<longleftrightarrow> trace_on U ps \<and>
    (\<forall>i\<le>2*D. prefix_ball ps i = seeded_balls.ball E c U S out i)"

definition visit_view_ok :: "nat set \<Rightarrow> nat set \<Rightarrow> nat wide_cut option \<Rightarrow> wseed_view \<Rightarrow> bool" where
  "visit_view_ok U S ans view \<longleftrightarrow> (case view of (is_light_cut,out,ps,qs,v) \<Rightarrow>
    if is_light_cut then trace_on U (map hrec ps) \<and> qs = [] \<and>
      (\<exists>z. ans = Some z \<and> fst (snd (snd z)) = out \<and>
        length ps \<le> 16 * G.vol (U - after_wide_cut U (Some z)) \<and> rabs (map hrec ps) (zab v) =
        Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U (batch_w (batch_exponent b)) z))
    else ans = None \<and> heavy_on U S True (map hrec ps) \<and> heavy_on U S False (map hrec qs))"

end

context batch_instance
begin

lemma ready_iff: "ready_wide ws = P.pair_ok ws" unfolding ready_wide_def P.pair_ok_def by (rule refl)

lemma pair_trace_on:
  assumes ok: "P.pair_ok ws"
  shows "trace_on U (P.visible out ws)"
  using P.saved_trace[OF ok, of out] unfolding seed_trace_def trace_on_def by blast

lemma pair_heavy_on:
  assumes ok: "P.pair_ok ws" and win: "P.win = None"
  shows "heavy_on U seed_ids out (P.visible out ws)"
  unfolding heavy_on_def by (intro conjI pair_trace_on[OF ok] allI impI P.heavy_radii[OF ok win], assumption)

lemma view_direction:
  assumes ok: "P.pair_ok ws" and win: "P.win = Some out" and cut: "P.full = Some z"
  shows "fst (snd (snd z)) = out"
proof -
  obtain l i where ch: "P.choice_of out = Light_Cut l i"
    using P.light_report(2)[OF ok win] by (cases "P.choice_of out") auto
  note eq = P.light_cut[OF win ch]
  have z: "z = seeded_balls.as_cut E c U seed_ids out D (P.O.radius i) (P.O.radius (Suc i))"
    using trans[OF cut[symmetric] eq] by (simp only: option.inject)
  show ?thesis unfolding z seeded_balls.as_cut_def by simp
qed

end

context batch_instance
begin

lemma visible_limit:
  assumes ok: "P.pair_ok ws" and cut: "P.full = Some z" and p: "map hrec ps = P.visible out ws"
  shows "length ps \<le> 16 * G.vol (U - after_wide_cut U (Some z))"
proof -
  have le: "length ps \<le> length (snd (P.kept out ws))"
    using length_filter_le[of "\<lambda>p. ua ! snd p" "snd (P.kept out ws)"] p
    unfolding live_records_def by (metis length_map)
  have len: "length (snd (P.kept out ws)) \<le> aug_mass!N + P.retry_mass ws"
    using P.saved_trace[OF ok, where out=out] unfolding seed_trace_def by blast
  note paid = replay_paid[OF ok, unfolded search_eq[symmetric] cut option.case]
  show ?thesis using le len paid P.debit[OF P.retry_limits(1)[OF ok]] by arith
qed

lemma visit_result:
  assumes ok: "P.pair_ok ws" and v: "P.view_ok ws view"
  shows "visit_view_ok U seed_ids search_outcome view"
proof -
  obtain is_light_cut out ps qs u where view: "view = (is_light_cut,out,ps,qs,u)" by (cases view)
  note h = v[unfolded view P.view_ok_def prod.case]
  show ?thesis
  proof (cases is_light_cut rule: bool.exhaust)
    case True
    have win: "P.win = Some out" and p: "map hrec ps = P.visible out ws" and q: "qs = []"
      using h[unfolded True if_True] by blast+
    obtain z where cut: "P.full = Some z" and sets: "rabs (map hrec ps) (zab u) =
        Side_Light (U - after_wide_cut U (Some z)) (batch_pad U z) (batch_band U P.peel_width z)"
      using h[unfolded True if_True] by blast
    show ?thesis unfolding visit_view_ok_def view prod.case search_eq[symmetric] True if_True by (intro conjI exI[of _ z] cut view_direction[OF ok win cut] visible_limit[OF ok cut p] q sets)
      (unfold p, rule pair_trace_on[OF ok])
  next
    case False
    have win: "P.win = None" and f: "P.full = None" and p: "map hrec ps = P.visible True ws"
      and q: "map hrec qs = P.visible False ws" using h[unfolded False if_False] by (simp_all only: if_False)
    show ?thesis unfolding visit_view_ok_def view prod.case search_eq[symmetric] False if_False p q by (intro conjI f pair_heavy_on[OF ok win, of False, unfolded if_False] pair_heavy_on[OF ok win])
  qed
qed

end


context band_ram
begin

abbreviation "target_search X Z U \<equiv> batch_search X (batch_exponent b) (Z \<inter> U) U"
abbreviation "take_target Z U \<equiv> G.vol Z < 2*G.vol (Z \<inter> U)"

definition visit_debit where
  "visit_debit U ans = (case ans of None \<Rightarrow> G.vol U
    | Some z \<Rightarrow> 2 * G.vol (U - after_wide_cut U (Some z)))"

abbreviation "branch_debit X Z U \<equiv> if take_target Z U then visit_debit U (target_search X Z U) else 0"
abbreviation "branch_price X Z U \<equiv> if take_target Z U then seed_rate * visit_debit U (target_search X Z U) + 38 else 2"
abbreviation "visit_price X Z U \<equiv> 4*G.vol Z + ((branch_price X Z U + 0)+1)"

definition usable_rows where
  "usable_rows rows \<longleftrightarrow> (\<exists>a h. rows = installed_rows a h \<and> length a = N \<and> h \<le> N \<and> (\<forall>v\<in>set a. v<N))"

definition visit_ok :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> wstate \<Rightarrow> wvisit \<Rightarrow> bool" where
  "visit_ok X Z U ws x \<longleftrightarrow> (case x of (go,v,bf,rs,wm) \<Rightarrow>
    go = take_target Z U \<and> (if go then visit_view_ok U (Z \<inter> U) (target_search X Z U) v
       else v = (False,False,[],[],(False,True,0,0,0,0))) \<and> length bf = N \<and> usable_rows rs \<and>
    (\<exists>w'. wsr RK.K wm w' \<and> ready_wide w' \<and> ep w' \<le> ep ws + 8 * branch_debit X Z U + 2))"

end

context batch_instance
begin

lemma visit_keep:
  assumes ok: "P.pair_ok ws" and go: "take_target Z U" and s: "seed_ids = Z \<inter> U"
    and len: "length bf = N"
    and post: "P.view_ok ws (fst x) \<and> fst (snd x) = installed_rows extra j \<and>
      wsr RK.K (snd (snd x)) (snd (snd (tval (P.saved ws))))"
  shows "visit_ok X Z U ws (True,fst x,bf,fst (snd x),snd (snd x))"
proof -
  let ?w = "snd (snd (tval (P.saved ws)))"
  note a = P.recover_spec[OF ok]
  have w: "ready_wide ?w" using a(2) unfolding a(1) snd_conv ready_iff .
  have lim: "ep ?w \<le> ep ws + 8*search_payment + 2"
    by (rule order_trans[OF a(3)[unfolded a(1) snd_conv]], intro add_le_mono mult_le_mono2 order_refl payment_limit)
  have rows: "usable_rows (fst (snd x))"
    unfolding conjunct1[OF conjunct2[OF post]] usable_rows_def
    by (intro exI[of _ extra] exI[of _ j] conjI refl lengths ballI spare, assumption)
  have ans: "visit_view_ok U seed_ids search_outcome (fst x)" by (rule visit_result[OF ok conjunct1[OF post]])
  show ?thesis unfolding visit_ok_def prod.case if_True s[symmetric] visit_debit_def if_P[OF go[unfolded s[symmetric]]]
    by (intro conjI ans len rows exI[of _ ?w] conjunct2[OF conjunct2[OF post]] w lim) (simp only: go[unfolded s[symmetric]])
qed

end

context band_ram
begin

abbreviation "visit_params X \<equiv> (D,G.vol X,L,B.bG,batch_count (batch_exponent b),4*B.bG*batch_count (batch_exponent b))"
abbreviation "eid_ext out \<equiv> eid out @ replicate N (length cst)"

lemma visit_scan:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and A: "A \<subseteq> X" and U: "U \<subseteq> A"
    and M: "0 < G.vol X" and b: "6 \<le> b"
    and Z: "Z \<in> set (targets X (2^batch_exponent b) A)"
    and data: "length mass = N" "length buf = N" "distinct vs" "set vs = Z"
    and ua: "U = {v. v < Suc (Suc N) \<and> ua!v}" "length ua = Suc (Suc N)" "Tm < length btab"
    and C: "bconst B" and t: "ep ws \<le> B" and state: "ready_wide ws" "wsr RK.K wsm ws" "usable_rows rows"
    and fit: "(2*B+10)*(2*B+10)*(2*B+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
  shows "wvisit TYPE('l) r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
    (visit_params X) N (G.vol U) (batch_w (batch_exponent b)) ua vs (length vs) buf rows wsm \<le>
    SPECT (emb (visit_ok X Z U ws) (lift_acost (visit_price X Z U *m Kvisit)))"
proof -
  let ?ys = "marked_part ua vs"
  let ?j = "length ?ys" and ?bf = "target_copy ?ys buf"
  have ZA: "Z \<subseteq> A" and big: "G.vol X < 2^(2^batch_exponent b+1) * G.vol Z"
    using target_compact[OF X inv A Z] by blast+
  have ZV: "Z \<subseteq> V" using ZA A X by blast
  have pos: "0 < G.vol Z" by (rule ccontr) (use big in auto)
  have f: "2*B+2+8 < max_snat LENGTH('l)" by (rule cube_fit(1)) (use fit(1) in \<open>simp add: add_ac\<close>)
  have f': "2*B+4 < max_snat LENGTH('l)" using f by arith
  note scan = target_bound[where extra_mass="[0,0]", OF data(3,4) ZV pos ua(1) data(1) ua(2) data(2) C f']
  have j: "?j \<le> N" by (rule order_trans[OF length_filter_le target_capacity(1)[OF data(3,4) ZV]])
  have len: "length ?bf = N" using j by (simp add: target_copy_def data(2))
  have take: "take ?j ?bf = ?ys" unfolding target_copy_def by simp
  have bound: "?j \<le> length ?bf" using len j by simp
  have d: "distinct (take ?j ?bf)" unfolding take by (rule distinct_filter[OF data(3)])
  have ids: "set (take ?j ?bf) = Z \<inter> U" unfolding take by (rule marked_vertices[OF data(4) ZV ua(1)])
  note empty = spec_weaken[OF view_empty[where 'l='l] costmult_mono_right[OF visit_view]]
  show ?thesis unfolding wvisit_def
    apply (rule spec_bindK[OF spec_weaken[OF scan costmult_mono_right[OF visit_parts(1)]]], hypsubst)
    apply (simp only: prod.case)
    apply (rule mif_K[OF _ _ acost_le_trans_nat[OF view_parts(3) visit_view]])
  proof -
    assume go: "take_target Z U"
    obtain a h where old: "rows = installed_rows a h" "length a = N" "h \<le> N" "\<And>v. v \<in> set a \<Longrightarrow> v<N"
      using state(3) unfolding usable_rows_def by blast
    interpret J: batch_instance V mass L N st to eid cst E c D d arrange b r k w ltb btab Tm X U "seed_patch ?bf ?j a" "?j" ua
      by (rule live_target[OF X inv A U M b Z go data(1) old(2,4) ua bound d ids])
    have s: "J.seed_ids = Z \<inter> U" using bound ids by (simp add: seed_patch_def take_append)
    have ok: "J.P.pair_ok ws" using state(1) unfolding J.ready_iff .
    note call = J.search_seeds_time[OF C t ok state(2) old(2-4) bound refl fit]
    show "bindT (wsearch_seeds TYPE('l) r ltb (eid_ext True) (eid_ext False) (cst@[0]) (mass@[0,0]) btab
      (visit_params X) N (G.vol U) (G.vol (Z \<inter> U)) (batch_w (batch_exponent b)) ua ?bf ?j rows wsm)
      (\<lambda>(view,rs,wm). RETURN (True,view,?bf,rs,wm)) \<le>
      SPECT (emb (visit_ok X Z U ws) (lift_acost ((branch_price X Z U+0) *m Kvisit)))"
      unfolding old(1) if_P[OF go[unfolded s[symmetric]]] visit_debit_def s[symmetric] case_prod_unfold
      apply (rule spec_bindK[OF spec_weaken[OF call costmult_mono_right[OF visit_parts(2)]]], assumption)
      by (rule spec_retK, rule J.visit_keep[OF ok go s len], assumption)
  next
    assume skip: "\<not> take_target Z U"
    have show_sum_two: "(2::nat)+0 = 1+(1+0)" by simp
    show "doN {
        u \<leftarrow> mop_dempty (wpair_assn TYPE('l)) TYPE('l);
        v \<leftarrow> mop_dempty (wpair_assn TYPE('l)) TYPE('l);
        RETURN (False,(False,False,u,v,(False,True,0,0,0,0)),?bf,rows,wsm) } \<le>
      SPECT (emb (visit_ok X Z U ws) (lift_acost ((branch_price X Z U+0) *m Kvisit)))"
      unfolding if_not_P[OF skip]
      apply (subst show_sum_two)
      apply (rule spec_bindK[OF empty], hypsubst)
      apply (rule spec_bindK[OF empty], hypsubst)
      apply (rule spec_retK)
      unfolding visit_ok_def prod.case if_False
      by (intro conjI len state exI[of _ ws] refl) (simp_all add: skip)
  qed
qed

lemmas wvisit_llvm =
  llvm_costed_refinement[OF wvisit_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] visit_scan]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wvisit_llvm wfR2_Kvisit})
  then () else error "Unexpected oracle in a compact target visit"
\<close>
end
