section \<open>Paying for empty rows as well as padded vertices\<close>
theory Join_Overhead
  imports Join_Mass
begin

lemma join_extra:
  fixes m a b i j u v t x y :: nat
  assumes "0 < m" "a + b \<le> 3* m" "i \<le> 4* m+1" "j \<le> 2* m+1"
    "u \<le> 2*i" "v \<le> 2*j" "t \<le> i+j"
  shows "4*i + 256*(x+a+i+u+1) + (4*j + 256*(y+b+j+v+1)) + 2 + t \<le>
        256*(x+y) + 8192* m"
  using assms unfolding distrib_left by linarith

context batch_word_call
begin

text \<open>One allowance per request remains available even for the empty
  sets that disappear when the correction tree is constructed.\<close>

lemma join_extra_time:
  "join_overhead (batch_shape_at c X delta) + length join_reqs \<le>
     256 * A.batch_merges X A.e_pass + 8192 * A.G.vol X"
proof -
  let ?f = "A.G.vol \<circ> fst"
  have m: "kid_time ?f (node_kids inner_tr) + kid_time ?f (node_kids wide_tr) \<le> 3*A.G.vol X"
    using join_mass pad_mass wide_mass A.G.vol_mono[OF join_facts(2) dom(1)] by linarith
  have l: "length join_reqs \<le> length (node_kids inner_tr) + length (node_kids wide_tr)"
    unfolding join_facts(5) by simp
  have eq: "region_mass = A.G.vol" by (simp add: A.G.vol_def ms fun_eq_iff)
  have layout: "join_overhead (batch_shape_at c X delta) = node_overhead inner_tr + node_overhead wide_tr + 2"
    by (simp only: shape A.batch_shape_def join_overhead.simps)
  show ?thesis unfolding layout node_overhead_def merge_ticks_def eq
    by (rule join_extra[OF join_parameters(1) m inner_count(1) wide_count(1) inner_count(2) wide_count(2) l])
qed

lemma join_real_bound:
  "real (join_overhead (batch_shape_at c X delta) + length join_reqs) \<le> 256 * batch_node_bill c X delta"
proof -
  let ?m = "A.batch_v X" and ?bill = "real (A.batch_merges X A.e_pass)"
  let ?z = "real (A.batch_division_work X A.e_pass)"
  have one: "1 \<le> ((2::nat)^bb)^4" by simp
  have t0: "1 \<le> real (((2::nat)^bb)^4)" using of_nat_mono[OF one, where 'a=real] by simp
  have t: "1 \<le> 2 * real (((2::nat)^bb)^4)" using t0 by linarith
  have q: "32 * ?m \<le> 2 * real (((2::nat)^bb)^4) * (?z + 32 * ?m)"
    using mult_right_mono[OF t, of "?z + 32 * ?m"] by simp
  have eq: "batch_node_bill c X delta = A.batch_work X A.e_pass" unfolding batch_node_bill_def pf by (rule refl)
  have a: "real (join_overhead (batch_shape_at c X delta) + length join_reqs) \<le>
      256 * ?bill + 8192 * ?m" using of_nat_mono[OF join_extra_time, where 'a=real] by simp
  have combine: "y \<le> 256*b + 8192* m \<Longrightarrow> 32* m \<le> h \<Longrightarrow> y \<le> 256*(b+h)"
    for y b m h :: real unfolding distrib_left by linarith
  show ?thesis unfolding eq A.batch_work_def by (rule combine[OF a q])
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms batch_word_call.join_real_bound
    batch_word_call.join_mass batch_word_call.inner_count batch_word_call.wide_count})
  then () else error "Oracle in the overhead bound"
\<close>
end
