section \<open>A time budget for the recursive solver\<close>
theory Batch_Clock
  imports "Mikan_Batch_Accounting.Join_Overhead"
begin

text \<open>The clock is a ghost quantity. No machine program constructs a
  call tree or evaluates a logarithm to compute the charge. A child
  with empty domain consumes a small constant but contributes no
  node to the tree. We charge that constant to the parent's table.\<close>

context word_rows
begin

definition join_allowance where
  "join_allowance c X d = join_overhead (batch_shape_at c X d) +
                        length (deep_requests (batch_shape_at c X d))"

definition batch_units where
  "batch_units c s = (let P = piece s in
     if children s = [] then
        (if batch_enabled P then 65536 * region_mass P
         else 4096 * (7*2^25 * batch_tau * bandL * region_mass P))
     else 2 * pair_limit P + 512 * join_allowance c P (dpar s))"

definition batch_ticks where
  "batch_ticks c f X incoming = ntsum (batch_units c) (batch_calls c f X incoming)"

lemma empty_ticks: "batch_ticks c f {} incoming = 0"
  by (cases f) (simp_all add: batch_ticks_def batch_units_def Let_def)

lemma ticks_real:
  "real (ntsum (batch_units c) s) = Recursion_Cost.tsum (real \<circ> batch_units c) s"
proof (induction s)
  case (Call P d cs)
  have "real (sum_list (map (ntsum (batch_units c)) cs)) =
        sum_list (map (Recursion_Cost.tsum (real \<circ> batch_units c)) cs)"
    unfolding real_sum_list by (rule arg_cong[where f=sum_list], rule map_cong[OF refl], rule Call.IH)
  then show ?case by (simp only: ntsum.simps Recursion_Cost.tsum.simps of_nat_add comp_def)
qed

lemma ticks_leaf:
  assumes leaf: "children s = []"
  shows "real (batch_units c s) \<le>
     (4096 * (7 * 2^25)) * real batch_tau * real bandL * real (region_mass (piece s))"
proof -
  have a: "1 \<le> real batch_tau" by simp
  have b: "1 \<le> real bandL" by (simp add: band_levels_def)
  have k: "65536 \<le> 4096 * (7 * 2^25) * real batch_tau * real bandL"
  proof -
    have x: "65536 \<le> 4096 * (7 * 2^25) * real batch_tau"
      using mult_mono[OF _ a, of 65536 "4096 * (7 * 2^25)"] by simp
    show ?thesis using mult_mono[OF x b] by simp
  qed
  show ?thesis unfolding batch_units_def Let_def if_P[OF leaf]
    using mult_right_mono[OF k, of "real (region_mass (piece s))"]
    by (cases "batch_enabled (piece s)") (simp_all add: mult.assoc del: of_nat_sum)
qed

end

context batch_word_call
begin

lemma join_payment:
  "real (join_allowance c X delta) \<le> 256 * batch_node_bill c X delta"
  using join_real_bound by (simp only: join_allowance_def shape)

lemma ticks_internal:
  assumes x: "piece s = X" "dpar s = delta" and live: "children s \<noteq> []"
  shows "real (batch_units c s) \<le>
      (2*2^32 + 512*256*5441680) * real bandL / (real bandb * real batch_tau) *
       node_credit (region_mass X) delta region_mass (deep_requests (batch_shape_at c X delta))"
proof -
  let ?cr = "node_credit (region_mass X) delta region_mass (deep_requests (batch_shape_at c X delta))"
  have b: "6 \<le> bandb" using active by (simp add: batch_enabled_def)
  note exp = batch_exponent_choice[OF b]
  interpret K: batch_parameters bandb "batch_exponent bandb" "2^bandb" bandL "16*(2^bandb)^2" batch_tau
    by (rule batch_parameters.intro[OF b exp(1) refl _ refl refl exp(2,3)]) (rule band_levels_def)
  have make: "real (pair_limit X) \<le> 2^32 * real bandL / (real bandb * real batch_tau) * ?cr"
    by (rule pair_node_units[OF K.batch_search_price(1) _ _ batch_node_facts(5)[OF low dom diam active]])
       (use b in simp_all)
  note work = batch_node_facts(1)[OF low dom diam active]
  have add: "2 * a + 512 * j \<le> (2*2^32 + 512*256*5441680) * y / z * r"
    if "a \<le> 2^32 * y / z * r" "j \<le> 256 * v" "v \<le> 5441680 * y / z * r"
    for a j y z r v :: real using that by (simp only: divide_inverse algebra_simps; linarith)
  show ?thesis
    unfolding batch_units_def Let_def if_not_P[OF live] x of_nat_add of_nat_mult of_nat_numeral
    by (rule add[OF make join_payment work])
qed

end
end
