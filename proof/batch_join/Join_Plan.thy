section \<open>Discharging the two child schedules\<close>
theory Join_Plan
  imports Join_Facts
begin

context band_word_ram
begin

abbreviation "answers_for S req \<equiv>
    \<forall>(Y,e)\<in>set req. region_answer edges c Y (sorted_list_of_set Y) (S Y e)"

abbreviation "priced_for H C K cfg B R S price req \<equiv>
    \<forall>z\<in>set req. priced_child H C K cfg B R (fst z) (snd z) (S (fst z) (snd z)) (price z)"

end

context batch_word_call
begin

lemma inner_answers:
  assumes ans: "answers_for S join_reqs"
  shows "answers_for S (node_kids inner_tr)"
    "region_answer edges c (A.rest_set X) (sorted_list_of_set (A.rest_set X)) (node_answer S inner_tr)"
proof -
  show inner: "answers_for S (node_kids inner_tr)" using ans unfolding join_facts(5) by simp
  have a: "region_answer edges c Y (sorted_list_of_set Y) (S Y e)"
    if k: "(Y,e) \<in> set (node_kids inner_tr)" for Y e using bspec[OF inner k] by simp
  have sub: "node_domain inner_tr \<subseteq> X" by (simp only: join_facts)
  have fin: "finite X" by (rule A.G.finite_sub[OF dom(1)])
  have e: "distinct (sorted_list_of_set Y) \<and> set (sorted_list_of_set Y)=Y" if "Y \<subseteq> X" for Y
    using finite_subset[OF that fin] by simp
  have n: "X \<subseteq> {..<N}" using dom(1) by simp
  have d: "1 \<le> delta" using diam(1) by simp
  show "region_answer edges c (A.rest_set X) (sorted_list_of_set (A.rest_set X)) (node_answer S inner_tr)"
    apply (subst join_facts(1)[symmetric])+
    apply (rule Bs.rows.execute_band_correct[OF join_facts(3) sub n fin dom(3) d])
    by (rule e, assumption, rule a, assumption)
qed

lemma wide_answers:
  assumes ans: "answers_for S join_reqs"
  shows "answers_for (saved_solve S) (node_kids wide_tr)"
proof (intro ballI)
  fix z assume z: "z \<in> set (node_kids wide_tr)"
  obtain Y e where y: "z=(Y,e)" by (cases z)
  show "case z of (Y,e) \<Rightarrow> region_answer edges c Y (sorted_list_of_set Y) (saved_solve S Y e)"
  proof (cases "Y=A.rest_set X")
    case True then show ?thesis by (simp add: y inner_answers(2)[OF ans])
  next
    case False
    have k: "z \<in> set join_reqs" using False z by (simp add: join_facts(5) y)
    then show ?thesis using bspec[OF ans k] by (simp add: y False)
  qed
qed

lemma inner_plan:
  assumes rec: "priced_for H C K cfg B R S price join_reqs"
  shows "slot_plan H C K cfg B R S price (node_kids inner_tr) (length (node_kids inner_tr)) []"
  unfolding slot_plan_def
proof (intro allI impI)
  fix i assume i: "i < length (node_kids inner_tr)"
  have h: "node_kids inner_tr ! i \<in> set join_reqs" unfolding join_facts(5) using i by simp
  show "if i=length (node_kids inner_tr) then
        S (fst (node_kids inner_tr!i)) (snd (node_kids inner_tr!i)) = Return [] \<and> price (node_kids inner_tr!i)=0
      else priced_child H C K cfg B R (fst (node_kids inner_tr!i)) (snd (node_kids inner_tr!i))
        (S (fst (node_kids inner_tr!i)) (snd (node_kids inner_tr!i))) (price (node_kids inner_tr!i))"
    using bspec[OF rec h] i by simp
qed

lemma wide_plan:
  assumes rec: "priced_for H C K cfg B R S price join_reqs"
    and slot: "A.dispatch_index X j" and res: "node_answer S inner_tr = Return ys"
  shows "slot_plan H C K cfg B R (saved_solve S) (saved_price price) (node_kids wide_tr) j ys"
  unfolding slot_plan_def
proof (intro allI impI)
  fix i assume i: "i < length (node_kids wide_tr)"
  let ?z = "node_kids wide_tr!i"
  have neq: "i \<noteq> j \<Longrightarrow> ?z \<in> set join_reqs"
    using i saved_index[OF slot i] unfolding join_facts(5) by simp
  show "if i=j then saved_solve S (fst ?z) (snd ?z) = Return ys \<and> saved_price price ?z = 0
      else priced_child H C K cfg B R (fst ?z) (snd ?z) (saved_solve S (fst ?z) (snd ?z)) (saved_price price ?z)"
    unfolding saved_index[OF slot i]
    by (cases "i=j") (simp_all add: res bspec[OF rec neq])
qed

end
end
