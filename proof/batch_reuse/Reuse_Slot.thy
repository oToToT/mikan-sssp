section \<open>Paying for each child except the saved one\<close>
theory Reuse_Slot
  imports Reuse_W
begin

abbreviation "node_reply cfg vs res Q \<equiv> \<lambda>(xs,ok,ls,w'). xs = vs \<and>
    mround_result (ok,ls) = res \<and> (if ok then Q w' else node_fail cfg w')"

definition slot_mem where
  "slot_mem j ys i Q y \<longleftrightarrow> (case y of (m,u,v,saved,z) \<Rightarrow>
      u=i \<and> v=j \<and> (i \<le> j \<longrightarrow> saved=ys) \<and> Q (m,z))"

lemma serve_slot:
  fixes C :: "(char list,nat) acost"
  assumes C: "Kreuse \<le> C" and fit: "Suc i < max_snat LENGTH('l::len2)"
    and kept: "i \<le> j \<Longrightarrow> saved = ys"
    and hit: "i=j \<Longrightarrow> res = Return ys \<and> Q (m,z)"
    and rec: "i\<noteq>j \<Longrightarrow> H vs (length vs) e (m,z) \<le>
        SPECT (emb (node_reply cfg vs res Q) (lift_acost (t *m C)))"
  shows "wserve TYPE('l) H vs (length vs) e (m,i,j,saved,z) \<le>
    SPECT (emb (node_reply cfg vs res (slot_mem j ys (Suc i) Q)) (lift_acost ((t+4) *m C)))"
proof -
  note K = reuse_parts[THEN acost_le_trans_nat[OF _ C]]
  have suc: "i+1 < max_snat LENGTH('l)" using fit by simp
  have emp: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>x. x=[]) (lift_acost (1 *m C)))"
    using spec_oneK[OF wmsetup_labels_spec[where n=0] K(6)] by simp
  let ?P = "node_reply cfg vs res (slot_mem j ys (Suc i) Q)"
  have use: "doN { empty \<leftarrow> wmsetup_labels TYPE('l) 0;
             RETURN (vs,True,saved,m,Suc i,j,empty,z) } \<le>
       SPECT (emb ?P (lift_acost ((t+1) *m C)))" if h: "i=j"
    apply (rule spec_moreK[OF spec_bindK[OF emp, where b=t]])
    apply (rule spec_retK)
    using kept hit h by (simp_all add: mround_result_def slot_mem_def)
  have pass: "doN { (xs,ok,ls,m',z') \<leftarrow> H vs (length vs) e (m,z);
             RETURN (xs,ok,ls,m',Suc i,j,saved,z') } \<le>
       SPECT (emb ?P (lift_acost ((t+1) *m C)))" if h: "i\<noteq>j"
    apply (rule spec_bindK[OF rec[OF h]])
    apply (simp only: split_paired_all prod.case)
    apply (rule spec_retK)
    using kept by (auto simp: slot_mem_def split: if_splits)
  have eq: "t+4 = 1+(1+(t+1+1))" by simp
  note add = wsuc_simr[OF suc K(3), unfolded simr_def tick_simps]
  show ?thesis
    unfolding wserve_def prod.case
    apply (subst eq)
    apply (rule spec_bindK[OF add], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
    by (rule mif_K[OF use pass K(5)])
qed


abbreviation "kid_time price req \<equiv> sum_list (map price req)"
abbreviation "slot_time p price req i \<equiv> p + kid_time price (take i req)"

lemma serve_total:
  fixes price :: "'k \<Rightarrow> nat"
  shows "sum_list (map (\<lambda>i. price (req!i) + 4) [0..<length req]) =
         kid_time price req + 4 * length req"
proof -
  have eq: "map (\<lambda>i. price (req!i) + 4) [0..<length req] = map (\<lambda>v. price v + 4) req"
    by (subst map_map[symmetric, where g="(!) req" and f="\<lambda>v. price v + 4", unfolded comp_def])
       (simp only: map_nth)
  show ?thesis unfolding eq by (induction req) (simp_all add: algebra_simps)
qed

context band_word_ram
begin

abbreviation "merge_room B p t \<equiv> p + 16 * t + mag cst + 5 * N + 4 \<le> B"
abbreviation "node_mem K cfg B R p \<equiv> \<lambda>y. merge_memory K cfg B p (fst y) \<and> R p (snd y)"

definition priced_child where
  "priced_child H C K cfg B R X e res t \<longleftrightarrow>
    (\<forall>vs p y. sorted_wrt (<) vs \<longrightarrow> set vs = X \<longrightarrow> merge_room B p t \<longrightarrow> node_mem K cfg B R p y \<longrightarrow>
     H vs (length vs) e y \<le> SPECT (emb (node_reply cfg vs res (node_mem K cfg B R (p+t)))
        (lift_acost (t *m C))))"

definition slot_plan where
  "slot_plan H C K cfg B R S price req j ys \<longleftrightarrow> (\<forall>i<length req.
    if i=j then S (fst (req!i)) (snd (req!i)) = Return ys \<and> price (req!i) = 0
    else priced_child H C K cfg B R (fst (req!i)) (snd (req!i))
      (S (fst (req!i)) (snd (req!i))) (price (req!i)))"

abbreviation "slot_inv K cfg B R p price req j ys \<equiv> \<lambda>i.
    slot_mem j ys i (node_mem K cfg B R (slot_time p price req i))"

lemma slot_budget:
  assumes i: "i < length req" and t: "merge_room B p (kid_time price req)"
  shows "merge_room B (slot_time p price req i) (price (req!i))"
    "slot_time p price req (Suc i) = slot_time p price req i + price (req!i)"
proof -
  have d: "kid_time price (take (Suc i) req) \<le> kid_time price req" by (rule sum_take_le)
  have e: "kid_time price (take (Suc i) req) = kid_time price (take i req) + price (req!i)"
    by (simp add: take_Suc_conv_app_nth[OF i])
  show "merge_room B (slot_time p price req i) (price (req!i))" using t d e by linarith
  show "slot_time p price req (Suc i) = slot_time p price req i + price (req!i)" by (simp only: e add.assoc)
qed


lemma slot_calls:
  assumes C: "Kreuse \<le> C" and fit: "length req < max_snat LENGTH('l::len2)"
    and t: "merge_room B p (kid_time price req)"
    and plan: "slot_plan H C K cfg B R S price req j ys"
  shows "node_calls cfg (wserve TYPE('l) H) (slot_inv K cfg B R p price req j ys)
      (\<lambda>i. (price (req!i)+4) *m C) S req"
  unfolding node_calls_def
proof (intro allI impI)
  fix i vs y assume i: "i < length req" and s: "sorted_wrt (<) vs" and dom: "set vs = fst (req!i)"
    and inv: "slot_inv K cfg B R p price req j ys i y"
  let ?r = "req!i"
  let ?t = "slot_time p price req i"
  let ?Q = "node_mem K cfg B R"
  let ?res = "S (set vs) (snd ?r)"
  obtain m u v saved z where a: "y = (m,u,v,saved,z)" by (cases y rule: prod_cases5) blast
  have u: "u=i" "v=j" and keep: "i \<le> j \<Longrightarrow> saved=ys" and mem: "?Q ?t (m,z)"
    using inv unfolding a slot_mem_def prod.case by blast+
  have fi: "Suc i < max_snat LENGTH('l)" using i fit by simp
  note P = plan[unfolded slot_plan_def, rule_format, OF i]
  note bounds = slot_budget[OF i t]
  have hit: "?res = Return ys \<and> ?Q (?t + price ?r) (m,z)" if h: "i=j"
  proof -
    have v: "?res = Return ys" "price ?r = 0" using P h dom by simp_all
    show ?thesis using mem by (simp only: v add_0_right)
  qed
  have solve: "H vs (length vs) (snd ?r) (m,z) \<le>
     SPECT (emb (node_reply cfg vs ?res (?Q (?t + price ?r))) (lift_acost (price ?r *m C)))" if h: "i\<noteq>j"
  proof -
    have a: "priced_child H C K cfg B R (fst ?r) (snd ?r) ?res (price ?r)" using P h dom by simp
    show ?thesis by (rule a[unfolded priced_child_def, rule_format, OF s dom bounds(1) mem])
  qed
  show "wserve TYPE('l) H vs (length vs) (snd ?r) y \<le>
     SPECT (emb (node_reply cfg vs ?res (slot_inv K cfg B R p price req j ys (Suc i)))
       (lift_acost ((price ?r + 4) *m C)))"
    unfolding a u bounds(2)
    by (rule serve_slot[OF C fi]) (rule keep, assumption, rule hit, assumption, rule solve, assumption)
qed

end
end
