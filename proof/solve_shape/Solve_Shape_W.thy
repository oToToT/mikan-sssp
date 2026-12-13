section \<open>Executing a complete shape\<close>
theory Solve_Shape_W
  imports "Mikan_Schedule_Cost.Schedule_Cost"
begin

hide_const (open) Correctness.cost

definition wrun_short :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wsized_node \<Rightarrow> 'a node_ws \<Rightarrow> ('a node_reply, ecost) nrest" where
  "wrun_short TY H vs n nd env = doN {
     arg \<leftarrow> wno_extra TY 0;
     wexecute_node TY H vs n nd arg env }"

definition woptional :: "'l::len2 itself \<Rightarrow> wsized_node \<Rightarrow> (wextra,ecost) nrest" where
  "woptional TY y = (case y of (nk,no,nd) \<Rightarrow> doN {
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) nk 0;
     MIf empty (doN { wdrop_node TY nd; wno_extra TY 0 })
       (wmake_extra TY (nk,no,nd)) })"

sepref_register "woptional TYPE('l::len2)"

sepref_def woptional_impl is "(PR_CONST (woptional TYPE('l::len2)))"
  :: "(wsized_node_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wextra_assn TYPE('l)"
  unfolding PR_CONST_def woptional_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

definition wrun_residual :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wresidual \<Rightarrow> 'a node_ws \<Rightarrow> ('a node_reply, ecost) nrest" where
  "wrun_residual TY H vs n pair env = (case pair of (inner,y) \<Rightarrow> doN {
     arg \<leftarrow> woptional TY y;
     wexecute_node TY H vs n inner arg env })"

type_synonym wshape_args = "nat list \<times> nat \<times> wresidual \<times> nat \<times> wsized_node \<times> wsized_node"
abbreviation "shape_args_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wresidual_assn TY \<times>\<^sub>a
   wbcw TY \<times>\<^sub>a wsized_node_assn TY \<times>\<^sub>a wsized_node_assn TY"

definition wrun_grid :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wshape_args \<Rightarrow> 'a node_ws \<Rightarrow> ('a node_reply, ecost) nrest" where
  "wrun_grid TY H vs n args env = (case args of (us,nu,inner,i,wide,mid) \<Rightarrow> doN {
     (ok,ls,g,W,z) \<leftarrow> wrun_residual TY H us nu inner env;
     mop_free us;
     arg \<leftarrow> wmake_extra TY mid;
     wrun_wide TY H vs n wide arg (g,W,0,i,ok,ls,z) })"

context
  fixes H :: "'a node_ws wbsolve_callback" and HI
  fixes A :: "'a \<Rightarrow> 'ai::llvm_rep \<Rightarrow> assn"
  assumes H_rule [sepref_fr_rules]:
    "(uncurry3 HI, uncurry3 (PR_CONST H)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a node_out_assn TYPE('l) A"
begin

lemmas shape_nodes[sepref_fr_rules] = wexecute_node_impl.refine[OF H_rule] wrun_wide_impl.refine[OF H_rule]
sepref_register "wexecute_node TYPE('l::len2) H" "wrun_wide TYPE('l::len2) H"
  "wrun_short TYPE('l::len2) H" "wrun_grid TYPE('l::len2) H" "wrun_residual TYPE('l::len2) H"

sepref_def wrun_short_impl is "uncurry3 (PR_CONST (wrun_short TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d
    *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wrun_short_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wrun_residual_impl is "uncurry3 (PR_CONST (wrun_residual TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wresidual_assn TYPE('l))\<^sup>d
    *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wrun_residual_def
  by sepref_solver

sepref_def wrun_grid_impl is "uncurry3 (PR_CONST (wrun_grid TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (shape_args_assn TYPE('l))\<^sup>d
    *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wrun_grid_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

end

lemma dispatch_cost_open: "Kdispatch \<le> C \<Longrightarrow> Kopen_schedule \<le> C"
  by (rule acost_le_trans_nat[OF run_node_parts(1)], rule acost_le_trans_nat[OF dispatch_parts(1)])

abbreviation "short_fee vs U \<equiv> vs + 2073 * (U::nat)"

abbreviation "residual_fee vs U \<equiv> vs + 2080 * (U::nat)"

definition extra_input where
  "extra_input Ps nd extra y \<longleftrightarrow>
     (extra=None \<and> y=no_layout) \<or>
     (\<exists>P t bi xs h bm. extra=Some (xs,h,bm) \<and>
       sized_node Ps (Band_Node P (node_kids nd) t bi xs h bm) y \<and> fst y \<noteq> 0)"

context node_schedule
begin

lemma optional_bound:
  assumes src: "extra_input Ps nd extra y"
    and fit: "units < max_snat LENGTH('l::len2)" and k: "Kdispatch \<le> C"
  shows "woptional TYPE('l) y \<le> SPECT (emb (\<lambda>r. r=extra_code extra) (lift_acost ((8*units) *m C)))"
proof -
  note cmp = specc2_K[OF acost_le_trans_nat[OF dispatch_parts(3) k]]
  note branch = mif_K[OF _ _ acost_le_trans_nat[OF dispatch_parts(4) k]]
  note K = costmult_mono_right[OF dispatch_cost_open[OF k]]
  from src[unfolded extra_input_def] show ?thesis
  proof
    assume "extra=None \<and> y=no_layout"
    then have a: "extra=None" "y=no_layout" by auto
    show ?thesis unfolding a woptional_def prod.case
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF cmp], hypsubst)
       apply (rule branch)
        apply (rule spec_bindK[OF wdrop_node_spec])
        apply (rule spec_weaken[OF empty_schedule K])
       apply simp
      using sizes(1)[unfolded a] by linarith
  next
    assume "\<exists>P t bi xs h bm. extra=Some (xs,h,bm) \<and>
       sized_node Ps (Band_Node P (node_kids nd) t bi xs h bm) y \<and> fst y \<noteq> 0"
    then obtain P t bi xs h bm where s: "extra=Some (xs,h,bm)"
      "sized_node Ps (Band_Node P (node_kids nd) t bi xs h bm) y" "fst y \<noteq> 0" by blast
    note use_extra = spec_weaken[OF make_extra_bound[OF s(1,2) fit] K]
    obtain nk no n where y: "y=(nk,no,n)" by (cases y, blast)
    have nz: "nk \<noteq> 0" using s(3) y by simp
    show ?thesis unfolding y woptional_def prod.case
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF cmp], hypsubst)
       apply (rule branch)
        apply (simp add: nz)
       apply (rule use_extra[unfolded y])
      using sizes(1) by linarith
  qed
qed

lemma run_short_bound:
  assumes x: "sized_node primary_vertices nd x" "extra=None" and cost: "Kdispatch \<le> C" "wfR2 C"
    and init: "node_memory N join_graph (R p) env"
    and mono: "\<And>a b z. a \<le> b \<Longrightarrow> R a z \<Longrightarrow> R b z"
    and rec: "all_prepaid H C B (\<lambda>a. node_memory N join_graph (R a)) S price child_requests"
    and cap: "p + short_fee (kid_time price child_requests) units \<le> B"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "wrun_short TYPE('l) H primary_vertices (length primary_vertices) x env \<le>
    SPECT (emb (node_reply N join_graph (R (p+short_fee (kid_time price child_requests) units)) answer)
      (lift_acost (short_fee (kid_time price child_requests) units *m C)))"
proof -
  have lim: "p + kid_time price child_requests \<le> B" using cap by linarith
  note run = paid_node[OF x(1) acost_le_trans_nat[OF dispatch_parts(1) cost(1)] cost(2)
        init _ rec lim fit room]
  note arg = spec_weaken[OF empty_schedule costmult_mono_right[OF dispatch_cost_open[OF cost(1)]]]
  have time: "1 + (kid_time price child_requests + 2072*units) \<le> short_fee (kid_time price child_requests) units"
    using sizes(1) by linarith
  have more: "p+kid_time price child_requests \<le> p+short_fee (kid_time price child_requests) units" by simp
  show ?thesis unfolding wrun_short_def
    apply (rule spec_moreK[OF _ time], rule spec_bindK[OF arg], hypsubst)
    apply (subst x(2)[symmetric])
    apply (rule spec_postK[OF run])
    apply (rule mono, assumption+)
    apply (rule node_reply_mono[where R=R, OF _ more])
    by (rule mono, assumption+)
qed

lemma run_residual_bound:
  assumes x: "sized_node primary_vertices nd (fst x)" "extra_input Ps nd extra (snd x)" and cost: "Kdispatch \<le> C" "wfR2 C"
    and init: "node_memory N join_graph (R p) env"
    and mono: "\<And>a b z. a \<le> b \<Longrightarrow> R a z \<Longrightarrow> R b z"
    and rec: "all_prepaid H C B (\<lambda>a. node_memory N join_graph (R a)) S price child_requests"
    and cap: "p + residual_fee (kid_time price child_requests) units \<le> B"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "wrun_residual TYPE('l) H primary_vertices (length primary_vertices) x env \<le>
    SPECT (emb (node_reply N join_graph (R (p+residual_fee (kid_time price child_requests) units)) answer)
      (lift_acost (residual_fee (kid_time price child_requests) units *m C)))"
proof -
  have lim: "p + kid_time price child_requests \<le> B" using cap by linarith
  note run = paid_node[OF x(1) acost_le_trans_nat[OF dispatch_parts(1) cost(1)] cost(2)
        init _ rec lim fit room]
  note arg = optional_bound[OF x(2) fit_units[OF room fit(2)] cost(1)]
  have time: "8*units + (kid_time price child_requests + 2072*units) \<le> residual_fee (kid_time price child_requests) units"
    using sizes(1) by linarith
  have more: "p+kid_time price child_requests \<le> p+residual_fee (kid_time price child_requests) units" by simp
  show ?thesis unfolding wrun_residual_def case_prod_unfold
    apply (rule spec_moreK[OF _ time], rule spec_bindK[OF arg], hypsubst)
    apply (rule spec_postK[OF run])
    apply (rule mono, assumption+)
    apply (rule node_reply_mono[where R=R, OF _ more])
    by (rule mono, assumption+)
qed

end
abbreviation "scheduled_vertices X \<equiv> sorted_list_of_set (X::nat set)"

definition replies_ok where
  "replies_ok E c S ks \<longleftrightarrow> (\<forall>(K,e)\<in>set ks. region_answer E c K (scheduled_vertices K) (S K e))"

lemma replies_at: "replies_ok E c S ks \<Longrightarrow> (K,e)\<in>set ks \<Longrightarrow> region_answer E c K (scheduled_vertices K) (S K e)"
  by (auto simp: replies_ok_def)

context nested_word_ram
begin

abbreviation "main_graph \<equiv> (st True,to True,eid True,cst)"
abbreviation "main_join \<equiv> signed_rows.combine N (st True) (to True) (eid True) cst"
abbreviation "main_room M u \<equiv> mag cst + 5*N + 16*(2048*u) + 4 \<le> (M::nat)"
abbreviation "main_schedules X nd extra S \<equiv> node_schedule N (st True) (to True)
    (eid True) cst E c X d nd extra S G.vol"
abbreviation "inner_answer X S \<equiv> execute_layers scheduled_vertices main_join S (rest_set X)
   (grid_inner_requests X Gr.en) (inner_limit (grid_inner X Gr.en))
   (scheduled_rows (grid_inner X Gr.en) (inner_extra X))"
abbreviation "outer_solve X S \<equiv> reuse_answer (rest_set X) (inner_answer X S) S"
abbreviation "deep_answer X S \<equiv> execute_deep_shape scheduled_vertices main_join S (grid_shape X Gr.en)"
abbreviation "short_answer X S \<equiv> execute_band scheduled_vertices main_join S (small_node X)"

lemma row_measure:
  assumes A: "A \<subseteq> V"
  shows "length (scheduled_vertices A) + sum_list (map (deg (st True)) (scheduled_vertices A)) \<le> G.vol A"
proof -
  have eq: "length vs + sum_list (map (deg (st True)) vs) =
           sum_list (map (\<lambda>u. Suc (deg (st True) u)) vs)" for vs by (induction vs) auto
  have f: "finite A" by (rule G.finite_sub[OF A])
  show ?thesis unfolding eq G.vol_def
    by (simp only: sum_list_distinct_conv_sum_set[OF distinct_sorted_list_of_set]
            set_sorted_list_of_set[OF f], rule sum_mono)
       (simp only: Suc_le_eq, rule degree, use A region in auto)
qed

lemma picked_slot:
  assumes h: "dispatch_index X j" and i: "i < length (wide_kids X)"
  shows "(fst (wide_kids X ! i) = rest_set X) = (i=j)"
proof -
  obtain ls rs where j: "length ls=j"
    and ks: "wide_kids X = ls @ (rest_set X,d)#rs"
    and ex: "\<forall>z\<in>set (ls@rs). fst z \<noteq> rest_set X" using h unfolding dispatch_index_def by blast
  show ?thesis
  proof (cases "i<length ls")
    case True
    have "fst (ls!i) \<noteq> rest_set X" using ex nth_mem[OF True] by simp
    then show ?thesis using True j by (simp add: ks nth_append)
  next
    case False
    obtain a where a: "i=length ls + a" using False by (meson le_iff_add not_less)
    have r: "a<length ((rest_set X,d)#rs)" using i by (simp add: ks a)
    show ?thesis unfolding ks a nth_append_length_plus using ex r j by (cases a) auto
  qed
qed

lemma residual_argument:
  assumes src: "extra_layout Ps (rest_set X) (grid_end X Gr.en) y"
  shows "extra_input Ps (grid_inner X Gr.en) (inner_extra X) y"
proof (cases "grid_end X Gr.en")
  case None with src show ?thesis by (simp add: extra_input_def extra_layout_def)
next
  case (Some T)
  let ?U = "rest_set X"
  let ?N = "narrow_node ?U T"
  have sz: "sized_node Ps ?N y" using src by (simp only: Some extra_layout_def option.case)
  have n: "fst y \<noteq> 0" using sz
    by (simp add: sized_node_def case_prod_unfold deep_band_node_def Wide.thin_plan_def)
  have plan: "?N = Band_Node ?U (grid_inner_requests X Gr.en) B.ht (128*B.hS)
        (node_outer ?N) Wide.narrow_peel grid_narrow_rounds"
    unfolding grid_inner_def Some option.case Wide.thin_node_def deep_band_node_def band_node.sel by (rule refl)
  have s: "sized_node Ps (Band_Node ?U (grid_inner_requests X Gr.en) B.ht (128*B.hS)
        (node_outer ?N) Wide.narrow_peel grid_narrow_rounds) y"
    by (subst plan[symmetric], rule sz)
  have a: "inner_extra X=Some (node_outer ?N,Wide.narrow_peel,grid_narrow_rounds)"
    by (simp only: Some option.map deep_band_node_def band_node.sel)
  show ?thesis unfolding extra_input_def using a s n by blast
qed

lemma middle_plan:
  "full_middle X = Band_Node X (wide_kids X) (pad_width (full_middle X))
    (inner_limit (full_middle X)) (node_outer (full_middle X)) (band_width (full_middle X))
      (outer_limit (full_middle X))"
  unfolding grid_wide_def deep_band_node_def band_node.sel by (rule refl)

context
  assumes signed: "signed_rows N (st True) (to True) (eid True) cst E c"
begin

interpretation J: signed_rows N "st True" "to True" "eid True" cst E c by (rule signed)

lemma valid_schedule:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and sub: "node_domain nd \<subseteq> X" and ok: "admissible_schedule E c d nd extra"
    and A: "replies_ok E c S (node_kids nd)"
  shows "main_schedules X nd extra S"
proof (rule node_schedule.intro[OF signed], rule node_schedule_axioms.intro)
  show "node_domain nd \<subseteq> X" "X \<subseteq> {..<N}" "call_inv E c X d" "1 \<le> d"
    using sub X region inv diam by auto
  show "admissible_schedule E c d nd extra" by (rule ok)
  show "\<And>K e. (K,e)\<in>set (node_kids nd) \<Longrightarrow> region_answer E c K (scheduled_vertices K) (S K e)"
    by (rule replies_at[OF A])
  show "\<And>A. A\<subseteq>node_domain nd \<Longrightarrow> J.row_size (scheduled_vertices A) \<le> G.vol A"
    by (rule row_measure, use sub X in blast)
qed

lemma basic_schedule:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and A: "replies_ok E c S (node_kids (small_node X))"
  shows "main_schedules X (small_node X) None S"
  by (rule valid_schedule[OF X inv _ _ A]) (simp_all add: cap_node_lawful[OF X inv])

lemma double_schedule:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and A: "replies_ok E c S (grid_requests X Gr.en)"
  shows "main_schedules X (grid_inner X Gr.en) (inner_extra X) S"
    "main_schedules X (grid_wide X Gr.en) (wide_extra X) (outer_solve X S)"
    "J.schedule_answer (outer_solve X S) (grid_wide X Gr.en) (wide_extra X) = deep_answer X S"
proof -
  let ?inner = "grid_inner X Gr.en"
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  note plan = grid_inner_post[OF X inv M e]
  have sub: "node_domain ?inner \<subseteq> X" unfolding plan(1) by (rule grid_wide_plan(2)[OF X inv M e])
  have kid: "replies_ok E c S (grid_inner_requests X Gr.en)"
    using A by (simp add: schedule_requests replies_ok_def)
  show "main_schedules X ?inner (inner_extra X) S"
    by (rule valid_schedule[OF X inv sub inner_admissible[OF X inv M] kid])
  have order: "distinct (scheduled_vertices A) \<and> set (scheduled_vertices A) = A" if "A\<subseteq>X" for A
    using G.finite_sub[OF subset_trans[OF that X]] by simp
  have x: "X \<subseteq> {..<N}" "finite X" "call_inv E c X d" "1 \<le> d"
    using X inv G.finite_sub region diam by auto
  have stages: "padded_refinement E c (pad_width ?inner) (node_domain ?inner) (map fst (node_kids ?inner))"
    "1 \<le> pad_width ?inner" "2*d \<le> Suc (inner_limit ?inner) * pad_width ?inner"
    "layers_ok E c d (node_kids ?inner) (node_domain ?inner)
      (all_layers ?inner (grid_residual_layers X Gr.en))"
    using plan(2) grid_residual_lawful[OF X inv M e] by (cases ?inner; simp add: band_lawful_def)+
  have inner_ok: "region_answer E c (rest_set X) (scheduled_vertices (rest_set X)) (inner_answer X S)"
    unfolding schedule_residual unfolding plan(1)[symmetric]
    by (rule J.execute_layers_correct[OF stages sub x], rule order, assumption, rule replies_at[OF kid], assumption)
  have ans: "replies_ok E c (outer_solve X S) (wide_kids X)"
  proof (unfold replies_ok_def, intro ballI, unfold case_prod_unfold)
    fix z assume z: "z\<in>set (wide_kids X)"
    have out: "z\<in>set (grid_requests X Gr.en)" if "fst z \<noteq> rest_set X"
      using z that by (simp add: schedule_requests)
    show "region_answer E c (fst z) (scheduled_vertices (fst z)) (outer_solve X S (fst z) (snd z))"
      using inner_ok replies_at[OF A, of "fst z" "snd z"] out by (auto split: if_splits)
  qed
  show "main_schedules X (grid_wide X Gr.en) (wide_extra X) (outer_solve X S)"
    by (rule valid_schedule[OF X inv _ wide_admissible[OF X inv M] ans],
        simp add: grid_wide_def deep_band_node_def)
  show "J.schedule_answer (outer_solve X S) (grid_wide X Gr.en) (wide_extra X) = deep_answer X S"
    by (simp only: grid_shape_def execute_deep_shape.simps execute_deep_def Let_def schedule_middle schedule_residual plan(1))
qed

end
end

abbreviation "increasing_memory R \<equiv> \<forall>a b z. a\<le>b \<longrightarrow> R a z \<longrightarrow> R b z"

lemma update_mem:
  assumes "increasing_memory R" "a\<le>b" "R a z"
  shows "R b z"
  using assms by blast

context nested_word_ram
begin

abbreviation "shape_mem R a \<equiv> node_memory N main_graph (R a)"
abbreviation "shape_reply R p a y \<equiv> node_reply N main_graph (R (p+a)) y"
abbreviation "request_fee price X \<equiv> kid_time price (grid_requests X Gr.en)"
abbreviation "basic_time price X \<equiv> short_fee (kid_time price (node_kids (small_node X))) (short_units X)"
abbreviation "inside_time price X \<equiv> residual_fee (kid_time price (grid_inner_requests X Gr.en)) (inner_units X)"
abbreviation "outside_time price X \<equiv> kid_time price (outside (rest_set X) (wide_kids X)) + 2076*wide_units X"
abbreviation "shape_time price X \<equiv> inside_time price X + (5*wide_units X + outside_time price X)"

lemma shape_time_sum:
  "shape_time price X = request_fee price X + 2080*inner_units X + 2081*wide_units X"
  by (simp only: schedule_requests map_append sum_list_append; linarith)

context
  assumes signed: "signed_rows N (st True) (to True) (eid True) cst E c"
begin

interpretation J: signed_rows N "st True" "to True" "eid True" cst E c by (rule signed)

theorem basic_shape_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d"
    and A: "replies_ok E c S (node_kids (small_node X))"
    and x: "sized_node (scheduled_vertices X) (small_node X) x"
    and K: "Kdispatch \<le> C" "wfR2 C"
    and init: "shape_mem R p env" and mono: "increasing_memory R"
    and rec: "all_prepaid F C B (shape_mem R) S price (node_kids (small_node X))"
    and cap: "p + basic_time price X \<le> B"
    and fit: "length (to True) \<le> B" "2*B+1 < max_snat LENGTH('l)"
    and room: "main_room B (short_units X)"
  shows "wrun_short TYPE('l) F (scheduled_vertices X) (length (scheduled_vertices X)) x env \<le>
    SPECT (emb (shape_reply R p (basic_time price X) (short_answer X S))
      (lift_acost (basic_time price X *m C)))"
proof -
  interpret T: node_schedule N "st True" "to True" "eid True" cst E c X d "small_node X" None S G.vol
    by (rule basic_schedule[OF signed X inv A])
  show ?thesis by (rule T.run_short_bound[where R=R, unfolded J.regular_answer, unfolded cap_node_lawful(1)[OF X inv],
    OF x refl K init _ rec cap fit room], rule update_mem[OF mono], assumption+)
qed

theorem grid_shape_bound:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X"
    and A: "replies_ok E c S (grid_requests X Gr.en)"
    and x: "residual_layout (scheduled_vertices (rest_set X)) (rest_set X) (grid_end X Gr.en) (grid_inner X Gr.en) inner"
      "dispatch_index X i" "sized_node (scheduled_vertices X) (grid_wide X Gr.en) wide"
      "sized_node (scheduled_vertices X) (full_middle X) mid"
    and K: "Kdispatch \<le> C" "wfR2 C"
    and init: "shape_mem R p env" and mono: "increasing_memory R"
    and rec: "all_prepaid F C B (shape_mem R) S price (grid_requests X Gr.en)"
    and cap: "p + shape_time price X \<le> B"
    and fit: "length (to True) \<le> B" "2*B+1 < max_snat LENGTH('l)"
    and room: "main_room B (inner_units X)" "main_room B (wide_units X)"
  shows "wrun_grid TYPE('l) F (scheduled_vertices X) (length (scheduled_vertices X))
      (scheduled_vertices (rest_set X),length (scheduled_vertices (rest_set X)),inner,i,wide,mid) env \<le>
    SPECT (emb (shape_reply R p (shape_time price X) (deep_answer X S))
      (lift_acost (shape_time price X *m C)))"
proof -
  let ?vs = "scheduled_vertices X"
  let ?I = "grid_inner X Gr.en"
  let ?W = "grid_wide X Gr.en"
  let ?it = "inside_time price X"
  let ?ot = "outside_time price X"
  note both = double_schedule[OF signed X inv M A]
  interpret I: node_schedule N "st True" "to True" "eid True" cst E c X d ?I "inner_extra X" S G.vol by (rule both(1))
  interpret W: node_schedule N "st True" "to True" "eid True" cst E c X d ?W "wide_extra X"
      "outer_solve X S" G.vol by (rule both(2))
  have e: "2 \<le> Gr.tn" using Gr.nested_balance(1) by arith
  note dom = grid_inner_post(1)[OF X inv M e]
  have wdom: "node_domain ?W=X" by (simp only: grid_wide_def deep_band_node_def band_node.sel)
  have kids: "all_prepaid F C B (shape_mem R) S price (grid_inner_requests X Gr.en)"
     "all_prepaid F C B (shape_mem R) S price (outside (rest_set X) (wide_kids X))"
    unfolding all_prepaid_def using rec[unfolded schedule_requests all_prepaid_def set_append ball_Un] by blast+
  have c1: "p+?it \<le> B" and c2: "p+?it+?ot \<le> B" using cap by linarith+
  have s1: "sized_node I.primary_vertices ?I (fst inner)"
     "extra_input I.primary_vertices ?I (inner_extra X) (snd inner)"
    unfolding dom using x(1)[unfolded residual_layout_def] by (blast intro: residual_argument)+
  have s2: "sized_node W.primary_vertices ?W wide" unfolding wdom by (rule x(3))
  note run = I.run_residual_bound[where R=R, OF s1 K init _ kids(1) c1 fit room(1), unfolded dom]
  have extra: "wmake_extra TYPE('l) mid \<le> SPECT
      (emb (\<lambda>a. a=extra_code (wide_extra X)) (lift_acost ((5*wide_units X) *m C)))"
    apply (rule spec_weaken[OF W.make_extra_bound[OF refl _ W.fit_units[OF room(2) fit(2)]]
      costmult_mono_right[OF dispatch_cost_open[OF K(1)]]])
    by (rule x(4)[THEN iffD1[OF arg_cong[where f="\<lambda>nd. sized_node ?vs nd mid", OF middle_plan]]])
  have wide_run: "wrun_wide TYPE('l) F ?vs (length ?vs) wide (extra_code (wide_extra X))
       (g,W,0,i,ok,ls,z) \<le>
        SPECT (emb (shape_reply R p (shape_time price X) (deep_answer X S))
           (lift_acost (?ot *m C)))"
    if got: "node_reply N main_graph (R (p+?it)) (inner_answer X S) (ok,ls,g,W,z)" for ok ls g W z
  proof -
    have val: "mround_result (ok,ls)=inner_answer X S" and mm: "shape_mem R (p+?it) (g,W,z)"
      using got unfolding node_reply_def prod.case by auto
    have step: "p+?it+?ot \<le> p+shape_time price X" by linarith
    show ?thesis
      apply (rule spec_postK[OF W.paid_wide[where R=R and j=i and U="rest_set X" and solve=S,
        OF s2 K mm _ val _ refl kids(2) c2 fit room(2), unfolded both(3), unfolded wdom]])
        apply (rule update_mem[OF mono], assumption+)
       apply (rule picked_slot[OF x(2)], assumption)
      by (rule node_reply_mono[OF _ step], rule update_mem[OF mono], assumption+)
  qed
  show ?thesis unfolding wrun_grid_def prod.case mop_free_def nres_bind_left_identity
    apply (rule spec_bindK[OF run])
     apply (rule update_mem[OF mono], assumption+)
    apply (simp only: split_paired_all prod.case)
    apply (rule spec_bindK[OF extra], hypsubst)
    by (rule wide_run, assumption)
qed

lemmas basic_shape_llvm = llvm_costed_refinement[OF
  wrun_short_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF _ basic_shape_bound]
lemmas grid_shape_llvm = llvm_costed_refinement[OF
  wrun_grid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF _ grid_shape_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms basic_shape_llvm grid_shape_llvm}) then ()
  else error "Oracle in a complete merge schedule"
\<close>

end
end

end
