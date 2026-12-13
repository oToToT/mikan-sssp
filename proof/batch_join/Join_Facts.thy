section \<open>The work and value of the two nodes\<close>
theory Join_Facts
  imports Join_W
begin

lemma unique_middle:
  assumes req: "req = xs @ (A,d) # ys" and j: "length xs = j"
    and other: "\<forall>z\<in>set (xs@ys). fst z \<noteq> A" and i: "i < length req"
  shows "(fst (req!i) = A) = (i=j)"
proof (cases "i=j")
  case True then show ?thesis by (simp add: req flip: j)
next
  case neq: False
  have "req!i \<in> set (xs@ys)"
  proof (cases "i < length xs")
    case True then show ?thesis by (simp add: req nth_append)
  next
    case beyond: False
    have a: "length xs < i" using neq beyond j by simp
    obtain r where b: "i - length xs = Suc r" using a by (cases "i - length xs") auto
    have l: "r < length ys" using i a b unfolding req length_append list.size by arith
    show ?thesis by (simp add: req nth_append b beyond l)
  qed
  then show ?thesis using other neq by blast
qed

lemma execute_negative_child:
  assumes neg: "(A,d) \<in> set (node_kids tree)" "S A d = NegCycle"
  shows "execute_band order combine S tree = NegCycle"
proof (cases tree)
  case (Band_Node P ks t bi os v bo)
  have hit: "(A,d) \<in> set ks" using neg(1) unfolding Band_Node by simp
  have n: "None \<in> set (map (\<lambda>(K,e). done_labels (S K e)) ks)"
    using imageI[OF hit, of "\<lambda>(K,e). done_labels (S K e)"] by (simp add: neg(2))
  show ?thesis by (simp only: Band_Node execute_band.simps Let_def n if_True)
qed

context word_rows
begin

fun join_overhead where
  "join_overhead (Deep_Frontier tr wd) = node_overhead tr + node_overhead wd + 2"
| "join_overhead (Deep_Heavy tr) = node_overhead tr"

end

context batch_word_call
begin

abbreviation "inner_tr \<equiv> A.batch_inner X A.e_pass"
abbreviation "wide_tr \<equiv> A.batch_wide X A.e_pass"
abbreviation "join_reqs \<equiv> A.batch_requests X A.e_pass"
abbreviation "join_answer S \<equiv> execute_deep_shape sorted_list_of_set Bs.rows.combine S (batch_shape_at c X delta)"
abbreviation "saved_solve S \<equiv> \<lambda>Y e. if Y=A.rest_set X then node_answer S inner_tr else S Y e"
abbreviation "saved_price price \<equiv> \<lambda>z. if fst z=A.rest_set X then (0::nat) else price z"

lemma join_facts:
  "node_domain inner_tr = A.rest_set X" "A.rest_set X \<subseteq> X"
  "band_lawful edges c delta inner_tr" "band_lawful edges c delta wide_tr"
  "join_reqs = node_kids inner_tr @ filter (\<lambda>z. fst z \<noteq> A.rest_set X) (node_kids wide_tr)"
proof -
  have u: "node_domain inner_tr = A.rest_set X" by (cases "A.batch_end X A.e_pass")
    (simp_all add: A.batch_inner_def A.seed_node_def A.residual_band_node_def deep_band_node_def)
  note sh = conjunct1[OF batch_shape_at_post[OF low dom diam active], unfolded shape A.batch_shape_def deep_shape_ok.simps u]
  show "node_domain inner_tr = A.rest_set X" by (rule u)
  show "A.rest_set X \<subseteq> X" "band_lawful edges c delta inner_tr" "band_lawful edges c delta wide_tr" using sh by blast+
  show "join_reqs = node_kids inner_tr @ filter (\<lambda>z. fst z \<noteq> A.rest_set X) (node_kids wide_tr)"
    unfolding A.batch_shape_def deep_requests.simps u by (rule refl)
qed

lemma saved_value: "join_answer S = node_answer (saved_solve S) wide_tr"
  unfolding shape A.batch_shape_def execute_deep_shape.simps execute_deep_def Let_def join_facts(1) by (rule refl)

lemma saved_failure:
  assumes j: "A.dispatch_index X j" and neg: "node_answer S inner_tr = NegCycle"
  shows "join_answer S = NegCycle"
proof -
  have h: "(A.rest_set X,delta) \<in> set (node_kids wide_tr)"
    using nth_mem[OF A.skip_wide_slot(1)[OF j]] by (simp only: A.skip_wide_slot(2)[OF j])
  show ?thesis unfolding saved_value by (rule execute_negative_child[OF h]) (simp add: neg)
qed

lemma saved_work:
  "kid_time price join_reqs = kid_time price (node_kids inner_tr) +
    kid_time (saved_price price) (node_kids wide_tr)"
proof -
  have "kid_time (saved_price price) ks = kid_time price (filter (\<lambda>z. fst z \<noteq> A.rest_set X) ks)" for ks
    by (induction ks) simp_all
  then show ?thesis unfolding join_facts(5) by simp
qed

lemma saved_index:
  assumes j: "A.dispatch_index X j" and i: "i < length (node_kids wide_tr)"
  shows "(fst (node_kids wide_tr ! i) = A.rest_set X) = (i=j)"
proof -
  obtain ls rs where idx: "length ls = j" and req: "node_kids wide_tr = ls @ (A.rest_set X,delta) # rs"
    and ne: "\<forall>z\<in>set (ls@rs). fst z \<noteq> A.rest_set X"
    using j unfolding A.dispatch_index_def by blast
  show ?thesis by (rule unique_middle[OF req idx ne i])
qed

end
end
