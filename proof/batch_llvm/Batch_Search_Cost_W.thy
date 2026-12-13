section \<open>Summing the search bounds over all divisions at a split\<close>
theory Batch_Search_Cost_W
  imports Batch_Rows_W
begin

text \<open>These are the credit limits of calls on the actual path of
  cuts. A skipped target makes no call. An optional heavy ending
  uses the remaining mass just once.\<close>

fun seed_charges :: "nat \<Rightarrow> (nat set \<Rightarrow> nat) \<Rightarrow> nat set option \<Rightarrow> nat wide_cut list \<Rightarrow> nat set \<Rightarrow> nat" where
  "seed_charges rate vol last_hit [] U = (if last_hit = None then 0 else rate * vol U + 38)"
| "seed_charges rate vol last_hit (z#zs) U =
     (let R = after_wide_cut U (Some z) in rate * (2 * vol (U-R)) + 38 + seed_charges rate vol last_hit zs R)"

context band_ram
begin

abbreviation "seed_rate \<equiv> 12 * (4*(179+15*k+7*RK.hc)+5+2) + 218"

lemma path_seed_cost:
  assumes path: "cut_path (recorded X e) A zs R" and A: "A \<subseteq> V"
  shows "seed_charges rate G.vol last_hit zs A \<le> (2*rate+38) * G.vol A + 38"
  using path A
proof (induction zs arbitrary: A)
  case Nil then show ?case by (simp only: seed_charges.simps distrib_right mult.assoc; split if_splits; arith)
next
  case (Cons z zs)
  let ?U = "after_wide_cut A (Some z)"
  have hit: "recorded X e A z" and tail: "cut_path (recorded X e) ?U zs R" using Cons.prems(1) by simp_all
  have pos: "0 < G.vol (A-?U)" using hit unfolding recorded_def wide_receipt_def Let_def by blast
  have sub: "?U \<subseteq> A" by (rule after_wide_sub)
  have eq: "G.vol A = G.vol (A-?U) + G.vol ?U"
    using G.vol_diff[OF sub Cons.prems(2)] G.vol_mono[OF sub Cons.prems(2)] by arith
  have pay: "rate * (2 * G.vol (A-?U)) + 38 \<le> (2*rate+38) * G.vol (A-?U)"
    using pos by (simp only: distrib_right mult.assoc[symmetric] mult.commute[of rate 2]; arith)
  note ih = Cons.IH[OF tail subset_trans[OF sub Cons.prems(2)]]
  show ?case unfolding seed_charges.simps Let_def
    by (rule order_trans[OF add_le_mono[OF pay ih]]) (simp only: eq distrib_left add.assoc order_refl)
qed

end
context band_ram
begin

abbreviation "wide_search_limits X e \<equiv>
  seed_charges seed_rate G.vol (batch_end X e) (batch_cuts X e) X"

theorem all_wide_search_limits:
  assumes X: "X \<subseteq> V" and inv: "call_inv E c X d" and M: "0 < G.vol X" and b: "6 \<le> b"
  shows "wide_search_limits X (batch_exponent b) \<le> (2*seed_rate + 76) * G.vol X"
proof -
  have e: "2 \<le> (2::nat)^batch_exponent b"
    using power_increasing[OF batch_exponent_choice(1)[OF b], of "2::nat"] by simp
  note path = batch_output(1)[OF X inv M e]
  show ?thesis by (rule order_trans[OF path_seed_cost[OF path X]])
    (use M in \<open>simp only: distrib_right; arith\<close>)
qed

end

context batch_instance
begin

lemma light_price:
  assumes hit: "search_outcome = Some z"
  shows "seed_price = seed_rate * (2 * G.vol (U - after_wide_cut U (Some z))) + 38"
  unfolding hit option.case by (rule refl)

lemma heavy_price:
  assumes hit: "search_outcome = None"
  shows "seed_price = seed_rate * G.vol U + 38"
  unfolding hit option.case by (rule refl)

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.all_wide_search_limits batch_instance.light_price
      batch_instance.heavy_price batch_instance.wsearch_seeds_llvm band_ram.live_target})
  then () else error "Unexpected oracle in the aggregate search bound"
\<close>

end
