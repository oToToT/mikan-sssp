section \<open>Prefix budgets for recursive calls\<close>
theory Node_Credit
  imports Run_Node_W
begin

abbreviation "kid_time price ks \<equiv> sum_list (map price ks)"
abbreviation "slot_time p price ks i \<equiv> p + kid_time price (take i ks)"
abbreviation "slot_cost K price ks i \<equiv> price (ks!i) *m K"

definition prepaid where
  "prepaid H C B M K e res t \<longleftrightarrow>
     (\<forall>p env. p+t \<le> B \<longrightarrow> M p env \<longrightarrow>
       (let vs=sorted_list_of_set K in H vs (length vs) e env \<le>
         SPECT (emb (\<lambda>(xs,ok,ls,y). xs=vs \<and> mround_result (ok,ls)=res \<and> M (p+t) y)
             (lift_acost (t *m C)))) )"

definition all_prepaid where
  "all_prepaid H C B M S price ks \<longleftrightarrow>
     (\<forall>(K,e)\<in>set ks. prepaid H C B M K e (S K e) (price (K,e)))"

lemma prepaid_call:
  assumes rec: "prepaid H C B M K e res t" and p: "p+t \<le> B" and w: "M p env"
  shows "H (sorted_list_of_set K) (length (sorted_list_of_set K)) e env \<le>
    SPECT (emb (\<lambda>(xs,ok,ls,y). xs=sorted_list_of_set K \<and>
       mround_result (ok,ls)=res \<and> M (p+t) y) (lift_acost (t *m C)))"
  by (rule rec[unfolded prepaid_def, rule_format, OF p w, unfolded Let_def])

lemma slot_budget:
  fixes price :: "'a \<Rightarrow> nat"
  assumes i: "i<length ks"
  shows "slot_time p price ks (Suc i) = slot_time p price ks i + price (ks!i)"
    "slot_time p price ks i + price (ks!i) \<le> p + kid_time price ks"
proof -
  have e: "slot_time p price ks (Suc i) = slot_time p price ks i + price (ks!i)"
    by (simp add: take_Suc_conv_app_nth[OF i] add.assoc)
  show "slot_time p price ks (Suc i) = slot_time p price ks i + price (ks!i)" by (rule e)
  show "slot_time p price ks i + price (ks!i) \<le> p + kid_time price ks"
    unfolding e[symmetric] by (rule add_mono[OF order_refl sum_take_le])
qed

lemma slot_sum:
  "call_cost (\<lambda>i. slot_cost C price ks i) ks = kid_time price ks *m (C::(char list,nat) acost)"
proof -
  have eq: "map (\<lambda>i. price (ks!i)) [0..<length ks] = map price ks"
    by (subst map_map[symmetric, where g="(!) ks" and f=price, unfolded comp_def]) (simp only: map_nth)
  show ?thesis unfolding sum_list_costmult eq by (rule refl)
qed

lemma prepaid_calls:
  assumes ready: "all_prepaid H C B M S price ks" and room: "p+kid_time price ks \<le> B"
    and mono: "\<And>a b w. a \<le> b \<Longrightarrow> M a w \<Longrightarrow> M b w"
  shows "node_calls H (\<lambda>i. M (slot_time p price ks i)) (M (p+kid_time price ks))
          (\<lambda>i. slot_cost C price ks i) S ks"
  unfolding node_calls_def Let_def
proof (intro allI impI)
  fix i w assume i: "i<length ks" and m: "M (slot_time p price ks i) w"
  let ?z = "ks!i"
  have r: "prepaid H C B M (fst ?z) (snd ?z) (S (fst ?z) (snd ?z)) (price ?z)"
    using bspec[OF ready[unfolded all_prepaid_def] nth_mem[OF i]] by (simp add: case_prod_unfold)
  note time = slot_budget[OF i, where p=p and price=price]
  note rec = prepaid_call[OF r order_trans[OF time(2) room] m]
  show "H (sorted_list_of_set (fst ?z)) (length (sorted_list_of_set (fst ?z))) (snd ?z) w \<le>
       SPECT (emb (child_call_post (\<lambda>j. M (slot_time p price ks j))
        (M (p+kid_time price ks)) S i (fst ?z) (snd ?z)) (lift_acost (slot_cost C price ks i)))"
    by (rule spec_postK[OF rec]) (auto simp: time(1) intro: mono[OF time(2)])
qed

lemma paid_sum_node:
  fixes C :: "(char list,nat) acost"
  assumes "Krun_node \<le> C"
  shows "call_cost (\<lambda>i. slot_cost C price ks i) ks + (2072*units) *m Krun_node
    \<le> (kid_time price ks + 2072*units) *m C"
  unfolding slot_sum costmult_add_left[of "kid_time price ks"]
  by (rule acost_add_mono_nat[OF acost_le_refl costmult_mono_right[OF assms]])

lemma node_memory_mono:
  assumes mono: "\<And>p q z. p \<le> q \<Longrightarrow> R p z \<Longrightarrow> R q z"
    and pq: "p\<le>q" and mem: "node_memory N gr (R p) w"
  shows "node_memory N gr (R q) w"
  using mem unfolding node_memory_def by (auto split: prod.splits intro: mono[OF pq])

lemma node_reply_mono:
  assumes mono: "\<And>p q z. p \<le> q \<Longrightarrow> R p z \<Longrightarrow> R q z"
    and pq: "p\<le>q" and mem: "node_reply N gr (R p) r w"
  shows "node_reply N gr (R q) r w"
  using mem unfolding node_reply_def by (auto split: prod.splits intro: node_memory_mono[OF mono pq])

context node_schedule
begin

theorem paid_node:
  assumes x: "sized_node primary_vertices nd x" and cost: "Krun_node \<le> C" "wfR2 C"
    and init: "node_memory N join_graph (R p) env"
    and mono: "\<And>a b z. a \<le> b \<Longrightarrow> R a z \<Longrightarrow> R b z"
    and rec: "all_prepaid H C B (\<lambda>a. node_memory N join_graph (R a)) S price child_requests"
    and cap: "p + kid_time price child_requests \<le> B"
    and fit: "length to \<le> B" "2*B+1 < max_snat LENGTH('l::len2)"
    and room: "word_limit B (2048*units)"
  shows "wexecute_node TYPE('l) H primary_vertices (length primary_vertices) x (extra_code extra) env \<le>
    SPECT (emb (node_reply N join_graph (R (p+kid_time price child_requests)) answer)
      (lift_acost ((kid_time price child_requests + 2072*units) *m C)))"
proof -
  let ?Q = "\<lambda>i. node_memory N join_graph (R (slot_time p price child_requests i))"
  let ?F = "node_memory N join_graph (R (p+kid_time price child_requests))"
  note pre = prepaid_calls[OF rec cap node_memory_mono[where R=R, OF mono]]
  have post: "?F w" if "?Q (length child_requests) w \<or> ?F w" for w using that by simp
  have start: "?Q 0 env" using init by simp
  show ?thesis
    by (rule spec_weaken[OF execute_node_bound[where C="\<lambda>i. slot_cost C price child_requests i",
       OF x wfR2_costmult[OF cost(2)] start pre post fit room] paid_sum_node[OF cost(1)]])
qed

end
end
