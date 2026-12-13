section \<open>Producing recursive shapes\<close>
theory Split_Node_W
  imports "Mikan_Solve_Shape.Solve_Shape_W"
begin
hide_const (open) Correctness.cost

section \<open>Opening and clearing a batch\<close>

definition wclone_nat :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wclone_nat TY vs n = nmap TY (snat_assn' TY) 0 n (mop_array_nth vs)"

sepref_register "wclone_nat TYPE('l::len2)"

sepref_def wclone_nat_impl is "uncurry (PR_CONST (wclone_nat TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcv TYPE('l)"
  unfolding PR_CONST_def wclone_nat_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemma clone_nat_bound:
  assumes n: "length vs < max_snat LENGTH('l::len2)"
  shows "wclone_nat TYPE('l) vs (length vs) \<le> SPECT
    (emb (\<lambda>r. r = vs) (lift_acost ((2*length vs+1) *m Kflat_copy)))"
proof -
  have M: "simr (=) Kflat_copy (tmap 1 id vs) (wclone_nat TYPE('l) vs (length vs))"
  proof (unfold wclone_nat_def, rule tmap_sim[OF refl n, where B=mop_array_nth_cost])
    show "mop_array_nth vs i \<le> SPECT (emb (\<lambda>r. r = id (vs ! i)) (lift_acost mop_array_nth_cost))"
      if "i < length vs" for i using nth_K[OF that acost_le_refl] by (simp only: id_apply costmult_one)
    show "wfR2 mop_array_nth_cost" by simp
    show "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy" by (rule Kflat_copy_loop)
    show "cost'_narray_new (length vs) + for_exit_cost \<le> (length vs + 1) *m Kflat_copy" by (rule Kflat_copy_alloc)
  qed
  show ?thesis using M unfolding simr_def tmap_eq tick_simps by (simp add: mult_2)
qed

type_synonym wwide_ws = "bool list \<times> nat list \<times> nat list \<times> wauxiliary \<times> nat list option list"
abbreviation "wide_ws_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a
   wauxiliary_assn TY \<times>\<^sub>a bk_assn TY"

type_synonym wwide_open = "nat \<times> (wresolved \<times> wbatch_env) \<times> nat list option list"
abbreviation "wide_open_assn TY \<equiv> wbcw TY \<times>\<^sub>a (wresolved_assn TY \<times>\<^sub>a wbatch_env_assn TY) \<times>\<^sub>a bk_assn TY"

definition wopen_wide :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wwide_ws \<Rightarrow>
    (wwide_open,ecost) nrest" where
  "wopen_wide TY Ps np M s = (case s of (ua,pa,qa,aux,bk) \<Rightarrow> doN {
      ASSERT (4 < max_snat LENGTH('l));
      ASSERT (4*M < max_snat LENGTH('l));
      n \<leftarrow> SPECc2 ''mul'' (*) 4 M;
      ua \<leftarrow> wmark TY Ps np True ua;
      ys \<leftarrow> wclone_nat TY Ps np;
      empty \<leftarrow> wenode TY;
      extra \<leftarrow> wenode TY;
      ls \<leftarrow> mop_oarray_new n;
      rs \<leftarrow> mop_oarray_new n;
      RETURN (n,(((np,ys),True,((0,0,empty),(0,0,extra)),pa,qa),
      ((ua,M,(0,ls),(0,rs)),aux)),bk) })"

sepref_register "wopen_wide TYPE('l::len2)"

sepref_def wopen_wide_impl is "uncurry3 (PR_CONST (wopen_wide TYPE('l::len2)))"
  :: "(wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a
    (wide_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wide_open_assn TYPE('l)"
  unfolding PR_CONST_def wopen_wide_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition Ksplit_start :: "(char list, nat) acost" where
  "Ksplit_start = Kflat_copy + (Kpiece + (Kbatch_setup + cost'_narray_new 1))"

lemma split_start_parts:
  "Kflat_copy \<le> Ksplit_start" "Kpiece \<le> Ksplit_start" "Kbatch_setup \<le> Ksplit_start"
  "cost'_narray_new 1 \<le> Ksplit_start" "cost ''mul'' 1 \<le> Ksplit_start"
  unfolding Ksplit_start_def by (fast intro: setup_parts acost_le_add_left_trans acost_le_add_right_trans acost_le_refl)+

lemma wfR2_Ksplit_start: "wfR2 Ksplit_start"
  by (simp add: Ksplit_start_def wfR2_Kpiece wfR2_Kflat_copy wfR2_Kbatch_setup)

context nested_word_ram
begin

abbreviation "batch_free p s \<equiv> (case s of (ua,pa,qa,aux,bk) \<Rightarrow>
    wide_mask {} ua \<and> zeroed pa \<and> zeroed qa \<and> auxiliary_ok p aux \<and>
      (\<exists>bs. bk=map Some bs \<and> emptied N bs))"

lemma auxiliary_later:
  "p \<le> q \<Longrightarrow> auxiliary_ok p aux \<Longrightarrow> auxiliary_ok q aux"
  unfolding auxiliary_ok_def by (auto split: prod.splits; meson order_trans)

lemma batch_later:
  "p \<le> q \<Longrightarrow> batch_free p s \<Longrightarrow> batch_free q s"
  by (auto split: prod.splits intro: auxiliary_later)

lemma mask_set_wide:
  assumes X: "set Ps \<subseteq> V" and u: "wide_mask U ua" and sub: "U\<subseteq>set Ps"
  shows "wide_mask (set Ps) (fold (\<lambda>v a. a[v:=True]) Ps ua)"
    "wide_mask {} (fold (\<lambda>v a. a[v:=False]) Ps ua)"
proof -
  have n: "length ua=Suc (Suc N)" using u by (simp add: wide_mask_def)
  have ok: "set Ps \<subseteq> {..<Suc (Suc N)}" using X region by auto
  note marks = fold_mark[OF n ok]
  show "wide_mask (set Ps) (fold (\<lambda>v a. a[v:=True]) Ps ua)"
    using marks[of True] ok sub u unfolding wide_mask_def by auto
  show "wide_mask {} (fold (\<lambda>v a. a[v:=False]) Ps ua)"
    using marks[of False] sub u unfolding wide_mask_def by auto
qed

lemma listed_region:
  assumes X: "X\<subseteq>V"
  shows "set (scheduled_vertices X) = X"
   "sorted_wrt (<) (scheduled_vertices X)"
   "length (scheduled_vertices X) = card X"
   "length (scheduled_vertices X) < max_snat LENGTH('l)"
   "length (scheduled_vertices X) \<le> G.vol X"
proof -
  have f: "finite X" by (rule G.finite_sub[OF X])
  show "set (scheduled_vertices X)=X" "sorted_wrt (<) (scheduled_vertices X)"
    "length (scheduled_vertices X)=card X" using f by (simp_all add: strict_sorted_iff)
  show "length (scheduled_vertices X)<max_snat LENGTH('l)"
    "length (scheduled_vertices X)\<le>G.vol X"
    using wide_space(4)[OF X] G.card_le_vol[OF X] f by simp_all
qed

end

context nested_word_ram
begin

definition open_state where
  "open_state X p s \<longleftrightarrow> (\<exists>pa qa env bs.
     s = (wide_capacity X,((remaining_array X,True,no_residual,pa,qa),env),map Some bs) \<and>
     zeroed pa \<and> zeroed qa \<and> collected (wide_capacity X) X [] (fst env) \<and>
     auxiliary_ok p (snd env) \<and> emptied N bs)"

abbreviation "opening_time X \<equiv> 13 * G.vol X + 10"

lemma open_wide_bound:
  assumes X: "X \<subseteq> V" and mem: "batch_free p s"
  shows "wopen_wide TYPE('l) (scheduled_vertices X) (length (scheduled_vertices X)) (G.vol X) s \<le>
     SPECT (emb (open_state X p) (lift_acost (opening_time X *m Ksplit_start)))"
proof -
  let ?n = "wide_capacity X"
  let ?vs = "scheduled_vertices X"
  obtain ua pa qa aux bk where s: "s=(ua,pa,qa,aux,bk)" by (cases s)
  have u: "wide_mask {} ua" and usable: "zeroed pa" "zeroed qa" "auxiliary_ok p aux"
    "\<exists>bs. bk=map Some bs \<and> emptied N bs" using mem[unfolded s prod.case] by blast+
  obtain bs where bs: "bk=map Some bs" "emptied N bs" using usable(4) by blast
  have nt: "length ua=Suc (Suc N)" using u by (simp add: wide_mask_def)
  note l = listed_region[OF X]
  have ok: "set ?vs \<subseteq> {..<length ua}" unfolding nt l using X region by auto
  have small: "4 < max_snat LENGTH('l)" using wide_room by linarith
  let ?a = "fold (\<lambda>v a. a[v:=True]) ?vs ua"
  have mask: "wide_mask X ?a"
    using mask_set_wide(1)[where Ps="?vs", OF _ u] l(1) X by simp
  note mark = spec_weaken[OF piece_mark[OF l(4) ok, of True]
    costmult_mono_right[OF split_start_parts(2)]]
  note cp = spec_weaken[OF clone_nat_bound[OF l(4)] costmult_mono_right[OF split_start_parts(1)]]
  have n0: "cost'_narray_new 0 \<le> Ksplit_start"
    using narray_new_K[OF split_start_parts(4), of 0] by (simp only: add_0_left costmult_one)
  note alloc = spec_weaken[OF oarray_new_spec[where n="?n"] narray_new_K[OF split_start_parts(4)]]
  have post: "open_state X p (?n,(((length ?vs,?vs),True,no_residual,pa,qa),
     ((?a,G.vol X,(0,replicate ?n None),(0,replicate ?n None)),aux)),bk)"
    unfolding open_state_def
    apply (rule exI[of _ pa], rule exI[of _ qa], rule exI[of _ "((?a,G.vol X,(0,replicate ?n None),(0,replicate ?n None)),aux)"],
       rule exI[of _ bs])
    using usable(1-3) bs mask by (simp add: collected_def l)
  show ?thesis unfolding wopen_wide_def s prod.case
    apply (rule spec_assertK[OF small], rule spec_assertK[OF wide_space(4)[OF X]])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF split_start_parts(5)]], hypsubst)
     apply (rule spec_bindK[OF mark], hypsubst)
     apply (rule spec_bindK[OF cp], hypsubst)
     apply (rule spec_bindK[OF wenode_spec[OF n0]], hypsubst)+
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_bindK[OF alloc], hypsubst)
     apply (rule spec_retK[where n=0], rule post)
    using l(5) by linarith
qed

end

definition wclose_wide :: "'l::len2 itself \<Rightarrow> wwide_cfg \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
     (wresolved \<times> wbatch_env) \<Rightarrow> nat list option list \<Rightarrow> (wshape_args \<times> wwide_ws,ecost) nrest" where
  "wclose_wide TY cfg Ps np n z bk = (case z of (((nu,us),retry,x,pa,qa),(y,aux)) \<Rightarrow> doN {
      (i,wide,mid,ua,bk) \<leftarrow> wassemble_wide TY cfg n Ps np y bk;
      ua \<leftarrow> wmark TY Ps np False ua;
      RETURN ((us,nu,x,i,wide,mid),(ua,pa,qa,aux,bk)) })"

sepref_register "wclose_wide TYPE('l::len2)"

sepref_def wclose_wide_impl is "uncurry5 (PR_CONST (wclose_wide TYPE('l::len2)))"
  :: "(wwide_cfg_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wresolved_assn TYPE('l) \<times>\<^sub>a wbatch_env_assn TYPE('l))\<^sup>d
      *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a shape_args_assn TYPE('l) \<times>\<^sub>a wide_ws_assn TYPE('l)"
  unfolding PR_CONST_def wclose_wide_def by sepref_solver

definition Ksplit_close :: "(char list,nat) acost" where
  "Ksplit_close = Kassemble + Kpiece"
lemma split_close_parts: "Kassemble \<le> Ksplit_close" "Kpiece \<le> Ksplit_close"
  unfolding Ksplit_close_def by (rule acost_le_add_nat, rule acost_le_add_left)
lemma wfR2_Ksplit_close: "wfR2 Ksplit_close"
  by (simp add: Ksplit_close_def wfR2_Kassemble wfR2_Kpiece)

context nested_word_ram
begin

definition complete_shape where
  "complete_shape X args \<longleftrightarrow> (case args of (us,nu,x,i,a,bx) \<Rightarrow>
    us=scheduled_vertices (rest_set X) \<and> nu=length us \<and> residual_layout us (rest_set X) (grid_end X Gr.en) (grid_inner X Gr.en) x \<and>
    dispatch_index X i \<and> sized_node (scheduled_vertices X) (grid_wide X Gr.en) a \<and>
    sized_node (scheduled_vertices X) (full_middle X) bx)"

abbreviation "closed_batch X p \<equiv> (\<lambda>(args,s). complete_shape X args \<and> batch_free p s)"
abbreviation "closing_time X \<equiv> 471*G.vol X + 83"

lemma clear_batch_mask:
  assumes X: "X \<subseteq> V" and U: "U \<subseteq> X" and ua: "wide_mask U a"
  shows "wmark TYPE('l) (scheduled_vertices X) (length (scheduled_vertices X)) False a \<le>
    SPECT (emb (wide_mask {}) (lift_acost ((3*length (scheduled_vertices X)+1) *m Ksplit_close)))"
proof -
  let ?vs = "scheduled_vertices X"
  note l = listed_region[OF X]
  have v: "set ?vs \<subseteq> {..<length a}" using ua X region by (auto simp: wide_mask_def l)
  show ?thesis
    apply (rule spec_postK[OF spec_weaken[OF piece_mark[OF l(4) v] costmult_mono_right[OF split_close_parts(2)]]])
    by (hypsubst, rule mask_set_wide(2)[OF _ ua], simp_all only: l X U)
qed

lemma close_wide_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and on: "enabled X"
    and y: "driver_result (wide_capacity X) X p mem (z,work)"
    and bs: "emptied N bs"
  shows "wclose_wide TYPE('l) wide_cfg (scheduled_vertices X) (length (scheduled_vertices X))
    (wide_capacity X) z (map Some bs) \<le>
    SPECT (emb (closed_batch X (p+epochs_for (grid_pass_list X Gr.en)))
         (lift_acost (closing_time X *m Ksplit_close)))"
proof -
  let ?vs = "scheduled_vertices X"
  let ?A = "rest_set X"
  let ?t = "p+epochs_for (grid_pass_list X Gr.en)"
  note l = listed_region[OF X]
  obtain vs retry x pa qa env aux where z: "z=((vs,retry,x,pa,qa),env,aux)"
    by (cases z) auto
  have vv: "vs=remaining_array ?A" "residual_layout (snd vs) ?A (grid_end X Gr.en) (grid_inner X Gr.en) x"
    "zeroed pa" "zeroed qa" "auxiliary_ok ?t aux"
    "\<exists>ts. stored_history X (grid_cuts X Gr.en) ts ?A \<and> collected (wide_capacity X) ?A ts env"
    using y[unfolded z driver_done_def prod.case driver_env_def prod.sel] by blast+
  obtain ts where ts: "stored_history X (grid_cuts X Gr.en) ts ?A" "collected (wide_capacity X) ?A ts env"
    using vv(6) by blast
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  have vol: "0 < G.vol X" using on by (rule less_le_trans[rotated], simp)
  note sub = grid_wide_plan(2)[OF X inv vol e]
  note r = listed_region[OF subset_trans[OF sub X]]
  have xx: "residual_layout (scheduled_vertices ?A) ?A (grid_end X Gr.en) (grid_inner X Gr.en) x" using vv(2) by (simp only: vv(1) prod.sel)
  note asm = spec_weaken[OF assemble_wide[OF X inv on l(2,1) ts bs] costmult_mono_right[OF split_close_parts(1)]]
  have after: "doN { a \<leftarrow> wmark TYPE('l) ?vs (length ?vs) False ua;
      RETURN ((scheduled_vertices ?A,card ?A,x,i,wide,mid),(a,pa,qa,aux,bk)) }
      \<le> SPECT (emb (closed_batch X ?t) (lift_acost ((3*length ?vs+1) *m Ksplit_close)))"
    if out: "supplied_wide X ?vs bs (i,wide,mid,ua,bk)" for i wide mid ua bk
  proof -
    have u: "wide_mask ?A ua" using out by (simp add: supplied_wide_def)
    have eq: "3*length ?vs+1=3*length ?vs+1+0" by simp
    show ?thesis
      apply (subst eq, rule spec_bindK[OF clear_batch_mask[OF X sub u]], rule spec_retK)
      using out vv(3-5) xx bs
      unfolding supplied_wide_def complete_shape_def prod.case
      by (simp only: r(3); blast)
  qed
  show ?thesis unfolding wclose_wide_def z vv(1) prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF asm])
     apply (simp only: split_paired_all prod.case)
     apply (rule after, assumption)
    using l(5) by linarith
qed

end

end
