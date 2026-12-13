section \<open>Passing the inner result through the wide node\<close>
theory Dispatch_W
  imports "Mikan_Run_Node.Node_Credit"
begin

hide_const (open) Correctness.cost

text \<open>The residual has a known position in the ordered vector of requests.
  The cursor moves once for each call. At that position the callback hands
  ownership of the saved labels to the child table. If a previous child has
  already failed, the enclosing call still owns the labels and releases them.\<close>

type_synonym 'a saved_slot = "nat \<times> nat \<times> bool \<times> int list \<times> 'a"
abbreviation "saved_assn TY A \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a A"

definition wdispatch :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    'a saved_slot node_ws wbsolve_callback" where
  "wdispatch TY H vs n e env = (case env of (g,W,i,j,ok,ls,z) \<Rightarrow> doN {
     ASSERT (i + 1 < max_snat LENGTH('l));
     i' \<leftarrow> SPECc2 ''add'' (+) i 1;
     hit \<leftarrow> SPECc2 ''icmp_eq'' (=) i j;
     MIf hit
       (doN { empty \<leftarrow> wmsetup_labels TY 0;
              RETURN (vs,ok,ls,g,W,i',j,False,empty,z) })
       (doN { (vs',b,ys,g',W',z') \<leftarrow> H vs n e (g,W,z);
              RETURN (vs',b,ys,g',W',i',j,ok,ls,z') }) })"

definition wrun_wide :: "'l::len2 itself \<Rightarrow> 'a node_ws wbsolve_callback \<Rightarrow>
    nat list \<Rightarrow> nat \<Rightarrow> wsized_node \<Rightarrow> wextra \<Rightarrow> 'a saved_slot node_ws \<Rightarrow> ('a node_reply,ecost) nrest" where
  "wrun_wide TY H vs n nd extra_arg env = doN {
     (ok,ls,g,W,_,_,_,saved,z) \<leftarrow> wexecute_node TY (wdispatch TY H) vs n nd extra_arg env;
     mop_free saved;
     RETURN (ok,ls,g,W,z) }"

context
  fixes H :: "'a node_ws wbsolve_callback" and HI
  fixes A :: "'a \<Rightarrow> 'ai::llvm_rep \<Rightarrow> assn"
  assumes H_rule [sepref_fr_rules]:
    "(uncurry3 HI, uncurry3 (PR_CONST H)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (node_ws_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a node_out_assn TYPE('l) A"
begin

sepref_register "PR_CONST H" "wdispatch TYPE('l::len2) H" "wrun_wide TYPE('l::len2) H"
  "wexecute_node TYPE('l::len2) (wdispatch TYPE('l) H)"

sepref_def wdispatch_impl is "uncurry3 (PR_CONST (wdispatch TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (node_ws_assn TYPE('l) (saved_assn TYPE('l) A))\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a node_out_assn TYPE('l) (saved_assn TYPE('l) A)"
  unfolding PR_CONST_def wdispatch_def
  apply (subst PR_CONST_def[of H, symmetric])
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

lemmas run_dispatched[sepref_fr_rules] = wexecute_node_impl.refine[OF wdispatch_impl.refine]

sepref_def wrun_wide_impl is "uncurry4 (PR_CONST (wrun_wide TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wsized_node_assn TYPE('l))\<^sup>d
    *\<^sub>a (wextra_assn TYPE('l))\<^sup>d *\<^sub>a (node_ws_assn TYPE('l) (saved_assn TYPE('l) A))\<^sup>d
    \<rightarrow>\<^sub>a node_out_assn TYPE('l) A"
  unfolding PR_CONST_def wrun_wide_def by sepref_solver

end

definition Kdispatch :: "(char list,nat) acost" where
  "Kdispatch = Krun_node + (cost ''add'' 1 + cost ''icmp_eq'' 1)"
lemma dispatch_parts:
  "Krun_node \<le> Kdispatch" "cost ''add'' 1 \<le> Kdispatch" "cost ''icmp_eq'' 1 \<le> Kdispatch"
  "cost ''if'' 1 \<le> Kdispatch" "cost'_narray_new 0 \<le> Kdispatch"
  unfolding Kdispatch_def by (fast intro: acost_le_trans_nat[OF resolve_parts(4) run_node_parts(3)]
       acost_le_trans_nat[OF resolve_parts(3) run_node_parts(3)]
       acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
lemma wfR2_Kdispatch: "wfR2 Kdispatch"
  by (simp add: Kdispatch_def wfR2_Krun_node)

abbreviation "protect_slot j r i M \<equiv> (\<lambda>(g,W,h,k,ok,ls,z). h=i \<and> k=j \<and>
  (i\<le>j \<longrightarrow> mround_result (ok,ls)=r) \<and> M (g,W,z))"
abbreviation "forget_slot M \<equiv> (\<lambda>(g,W,h,k,ok,ls,z). M (g,W,z))"

lemma dispatch_one:
  assumes k: "Kdispatch \<le> C"
    and i: "i+1 < max_snat LENGTH('l::len2)"
    and init: "protect_slot j r i M env"
    and hit: "i=j \<Longrightarrow> y=r \<and> (\<forall>w. M w \<longrightarrow> F w)"
    and miss: "\<And>w. i\<noteq>j \<Longrightarrow> M w \<Longrightarrow> H vs (length vs) e w \<le>
      SPECT (emb (\<lambda>(xs,b,ys,z). xs=vs \<and> mround_result (b,ys)=y \<and> F z)
        (lift_acost (t *m C)))"
  shows "wdispatch TYPE('l) H vs (length vs) e env \<le>
    SPECT (emb (\<lambda>(xs,b,ys,z). xs=vs \<and> mround_result (b,ys)=y \<and> protect_slot j r (Suc i) F z)
       (lift_acost ((t+4) *m C)))"
proof -
  obtain g W h l ok ls z where env: "env=(g,W,h,l,ok,ls,z)" by (cases env)
  have hl: "h=i" "l=j" and val: "i\<le>j \<Longrightarrow> mround_result (ok,ls)=r" and m: "M (g,W,z)"
    using init by (auto simp: env)
  have full: "i=j \<Longrightarrow> F (g,W,z)" using hit m by blast
  have result: "i=j \<Longrightarrow> mround_result (ok,ls)=y" using hit val by simp
  have eq: "t+4 = 1+(1+((t+1)+1))" by simp
  note a = specc2_K[OF acost_le_trans_nat[OF dispatch_parts(2) k]]
  note b = specc2_K[OF acost_le_trans_nat[OF dispatch_parts(3) k]]
  note c = spec_oneK[OF wmsetup_labels_spec[where 'l='l and n=0] acost_le_trans_nat[OF dispatch_parts(5) k]]
  show ?thesis unfolding wdispatch_def env prod.case hl eq
    apply (rule spec_assertK[OF i])
    apply (rule spec_bindK[OF a], hypsubst)
    apply (rule spec_bindK[OF b], hypsubst)
    apply (rule mif_K[OF _ _ acost_le_trans_nat[OF dispatch_parts(4) k]])
     apply (rule spec_moreK)
      apply (rule spec_bindK[OF c, where b=0])
      apply (rule spec_retK)
      apply (simp only: prod.case)
      apply (simp add: full result)
     apply simp
    apply (rule spec_bindK[OF miss[OF _ m]], assumption)
    apply (simp only: split_paired_all prod.case)
    apply (rule spec_retK)
    using val by auto
qed

abbreviation "outside U ks \<equiv> filter (\<lambda>z. fst z \<noteq> U) ks"
abbreviation "reuse_price U price z \<equiv> (if fst z = U then 0 else price z) + (4::nat)"
abbreviation "reuse_answer U r S \<equiv> (\<lambda>K e. if K=U then r else S K e)"

lemma reuse_sum:
  "kid_time (reuse_price U price) ks = kid_time price (outside U ks) + 4*length ks"
  by (induction ks) (simp_all add: algebra_simps split: if_splits)

lemma dispatch_calls:
  assumes fit: "length ks < max_snat LENGTH('l::len2)" and k: "Kdispatch \<le> C"
    and unique: "\<And>i. i<length ks \<Longrightarrow> (fst (ks!i) = U) = (i=j)"
    and rec: "all_prepaid H C B M S price (outside U ks)"
    and cap: "p + kid_time (reuse_price U price) ks \<le> B"
    and mono: "\<And>a b z. a \<le> b \<Longrightarrow> M a z \<Longrightarrow> M b z"
  shows "node_calls (wdispatch TYPE('l) H)
    (\<lambda>i. protect_slot j r i (M (slot_time p (reuse_price U price) ks i)))
    (forget_slot (M (p + kid_time (reuse_price U price) ks)))
    (\<lambda>i. slot_cost C (reuse_price U price) ks i) (reuse_answer U r S) ks"
proof (unfold node_calls_def Let_def, intro allI impI)
  fix i w assume i: "i<length ks"
  let ?pr = "reuse_price U price"
  let ?M = "\<lambda>a. M (slot_time p ?pr ks a)"
  let ?Q = "\<lambda>a. protect_slot j r a (?M a)"
  let ?F = "forget_slot (M (p + kid_time ?pr ks))"
  let ?z = "ks!i"
  let ?vs = "sorted_list_of_set (fst ?z)"
  let ?v = "reuse_answer U r S (fst ?z) (snd ?z)"
  let ?b = "if fst ?z=U then 0 else price ?z"
  assume mem: "?Q i w"
  note time = slot_budget[OF i, where p=p and price="?pr"]
  have add: "i+1 < max_snat LENGTH('l)" using i fit by simp
  have hit: "?v=r \<and> (\<forall>w. ?M i w \<longrightarrow> ?M (Suc i) w)" if "i=j"
    unfolding time(1) by (intro conjI, use that unique[OF i] in simp, intro allI impI, rule mono[OF le_add1], assumption)
  have miss: "H ?vs (length ?vs) (snd ?z) z \<le> SPECT (emb (\<lambda>(xs,b,ys,z).
       xs=?vs \<and> mround_result (b,ys)=?v \<and> ?M (Suc i) z) (lift_acost (?b *m C)))"
    if ne: "i\<noteq>j" and z: "?M i z" for z
  proof -
    have out: "fst ?z \<noteq> U" using unique[OF i] ne by simp
    have at: "?z\<in>set (outside U ks)" using nth_mem[OF i] out by simp
    have ok: "prepaid H C B M (fst ?z) (snd ?z) (S (fst ?z) (snd ?z)) (price ?z)"
      using bspec[OF rec[unfolded all_prepaid_def] at] by (simp add: case_prod_unfold)
    have room: "slot_time p ?pr ks i + price ?z \<le> B" using time(2) cap out by simp
    show ?thesis unfolding time(1) if_not_P[OF out]
      by (rule spec_postK[OF prepaid_call[OF ok room z]]) (auto; erule mono[rotated]; simp)
  qed
  show "wdispatch TYPE('l) H ?vs (length ?vs) (snd ?z) w \<le>
       SPECT (emb (child_call_post ?Q ?F (reuse_answer U r S) i (fst ?z) (snd ?z))
        (lift_acost (slot_cost C ?pr ks i)))"
    apply (rule spec_postK[OF dispatch_one[where M="?M i" and F="?M (Suc i)" and H=H and y="?v" and t="?b" and vs="?vs" and e="snd ?z", OF k add mem hit miss]])
       apply assumption+
    apply (simp only: split_paired_all prod.case time(1))
    by (split if_split; blast intro: mono[OF time(2)])
qed

lemma release_saved:
  assumes run: "wexecute_node TYPE('l::len2) (wdispatch TYPE('l) H) vs n x a env \<le>
      SPECT (emb (node_reply N gr (\<lambda>(_,_,_,_,z). R z) y) (lift_acost (t *m C)))"
  shows "wrun_wide TYPE('l) H vs n x a env \<le>
      SPECT (emb (node_reply N gr R y) (lift_acost (t *m C)))"
proof -
  have e: "t = t+0" by simp
  show ?thesis unfolding wrun_wide_def mop_free_def nres_bind_left_identity
    apply (subst e)
    apply (rule spec_bindK[OF run])
    apply (simp only: split_paired_all prod.case node_reply_def node_memory_def)
    by (rule spec_retK, simp add: node_reply_def node_memory_def)
qed

context node_schedule
begin

theorem paid_wide:
  assumes x: "sized_node primary_vertices nd x" and cost: "Kdispatch \<le> C" "wfR2 C"
    and init: "node_memory N join_graph (R p) (g,W,z)"
    and mono: "\<And>a b z. a \<le> b \<Longrightarrow> R a z \<Longrightarrow> R b z"
    and saved: "mround_result (ok,ls)=r"
    and slot: "\<And>i. i<length child_requests \<Longrightarrow> (fst (child_requests!i) = U) = (i=j)"
    and S: "S = reuse_answer U r solve"
    and rec: "all_prepaid H C B (\<lambda>a. node_memory N join_graph (R a)) solve price (outside U child_requests)"
    and cap: "p + (kid_time price (outside U child_requests) + 2076*units) \<le> B"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "wrun_wide TYPE('l) H primary_vertices (length primary_vertices) x (extra_code extra)
           (g,W,0,j,ok,ls,z) \<le>
    SPECT (emb (node_reply N join_graph (R (p + (kid_time price (outside U child_requests) + 2076*units))) answer)
      (lift_acost ((kid_time price (outside U child_requests) + 2076*units) *m C)))"
proof -
  let ?M = "\<lambda>a. node_memory N join_graph (R a)"
  let ?pr = "reuse_price U price"
  let ?Q = "\<lambda>i. protect_slot j r i (?M (slot_time p ?pr child_requests i))"
  let ?F = "forget_slot (?M (p + kid_time ?pr child_requests))"
  let ?t = "kid_time price (outside U child_requests) + 2076*units"
  let ?R = "\<lambda>(_,_,_,_,z). R (p+?t) z"
  have step: "p + kid_time ?pr child_requests \<le> p + ?t" unfolding reuse_sum using sizes(2) by linarith
  have cap': "p + kid_time ?pr child_requests \<le> B" by (rule order_trans[OF step cap])
  have n: "length child_requests < max_snat LENGTH('l)"
    using sizes(2) fit_units[OF room fit(2)] by arith
  have pre: "node_calls (wdispatch TYPE('l) H) ?Q ?F (\<lambda>i. slot_cost C ?pr child_requests i) S child_requests"
    unfolding S by (rule dispatch_calls[OF n cost(1) slot rec cap' node_memory_mono[where R=R, OF mono]])
  have post: "node_memory N join_graph ?R w" if "?Q (length child_requests) w \<or> ?F w" for w
  proof -
    have "?F w" using that by (auto split: prod.splits)
    then show ?thesis unfolding node_memory_def
      by (auto split: prod.splits intro: mono[OF step])
  qed
  have start: "?Q 0 (g,W,0,j,ok,ls,z)" using init saved by simp
  note paid = paid_sum_node[OF acost_le_trans_nat[OF dispatch_parts(1) cost(1)],
    where price="?pr" and ks=child_requests and units=units]
  note exec = execute_node_bound[where C="\<lambda>i. slot_cost C ?pr child_requests i",
       OF x wfR2_costmult[OF cost(2)] start pre post fit room]
  have pay: "kid_time ?pr child_requests + 2072*units \<le> ?t"
    unfolding reuse_sum using sizes(2) by linarith
  show ?thesis by (rule spec_moreK[OF release_saved[OF spec_weaken[OF exec paid]] pay])
qed

lemmas wrun_wide_llvm = llvm_costed_refinement[OF
  wrun_wide_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF _ paid_wide]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wrun_wide_llvm wfR2_Kdispatch})
  then () else error "Oracle in the wide node"
\<close>
end

end
