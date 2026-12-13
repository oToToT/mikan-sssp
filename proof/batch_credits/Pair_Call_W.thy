section \<open>The costed refinement at an internal batched call\<close>
theory Pair_Call_W
  imports Pair_Tree
begin

locale batch_word_call = band_word_ram +
  fixes X :: "nat set" and delta :: nat
  assumes dom: "X \<subseteq> V" "X \<noteq> {}" "call_inv edges c X delta"
    and diam: "2 \<le> delta" "delta \<le> 4*card X" and active: "batch_enabled X"
begin

lemma dmax: "delta \<le> 4*N"
proof -
  have "card X \<le> N" using card_mono[OF _ dom(1)] by simp
  then show ?thesis using diam(2) by linarith
qed

sublocale A: candidate_ram V ms bL N st to eid cl edges c "delta div 32" delta
    "\<lambda>_ h. h" bb r k w lt btab Tm by (rule candidate_at[OF diam(1) dmax])

lemma enabled: "6 \<le> bb" "(2::nat)^(2*2^A.e_pass) \<le> A.G.vol X"
  using active unfolding batch_enabled_def A.G.vol_def pf by simp_all

lemma shape: "batch_shape_at c X delta = A.batch_shape X A.e_pass"
  unfolding batch_shape_at_def pf by (rule refl)

text \<open>An internal call does have a nonempty child. The proof uses
  coverage before the empty requests are removed from the call tree.\<close>

lemma pair_internal:
  fixes inc f :: nat
  assumes more: "trial_region N (st True) (to True) (eid True) cl (sorted_list_of_set X) = potential_ops.GMore"
    and many: "16 < card X" and clip: "min inc (4*card X) = delta"
  shows "children (batch_calls c (Suc f) X inc) \<noteq> []"
proof -
  let ?ks = "deep_requests (batch_shape_at c X delta)"
  have cover: "region_mass X \<le> (\<Sum>(K,k)\<leftarrow>?ks. region_mass K)"
    by (rule batch_node_facts(3)[OF low dom diam active])
  also have "\<dots> = (\<Sum>(K,k)\<leftarrow>filter (\<lambda>(K,k). K \<noteq> {}) ?ks. region_mass K)"
    by (rule sum_list_filter_zero[symmetric]) auto
  finally have live: "filter (\<lambda>(K,k). K \<noteq> {}) ?ks \<noteq> []"
    using A.G.vol_pos[OF dom(1,2)] unfolding A.G.vol_def ms
    by (cases "filter (\<lambda>(K,k). K \<noteq> {}) ?ks") simp_all
  show ?thesis unfolding batch_calls.simps Let_def clip cl
    using dom(2) active more many diam(1) live[unfolded cl] by simp
qed

lemma pair_fit:
  assumes SQ: "SHw \<le> 1270 * Suc (floor_sqrt bandL)"
  shows "A.pair_price X \<le> pair_limit X" "A.all_builds X \<le> pair_limit X"
    "72 * A.G.vol X \<le> pair_limit X"
proof -
  have h: "A.SH \<le> 1270 * Suc (floor_sqrt bL)" using SQ unfolding pf by simp
  have pos: "0 < A.G.vol X" using A.G.vol_pos[OF dom(1,2)] by simp
  show fit: "A.pair_price X \<le> pair_limit X"
    using A.pair_budget[OF h enabled(1) pos] unfolding pf A.G.vol_def A.B.bG_def by simp
  show "A.all_builds X \<le> pair_limit X" "72 * A.G.vol X \<le> pair_limit X" using fit by linarith+
qed

theorem pair_call:
  assumes SQ: "SHw \<le> 1270 * Suc (floor_sqrt bandL)"
    and ps: "sorted_wrt (<) Ps" "set Ps = X"
    and ml: "length ms = N" and C: "BC B" and bt: "Tm < length btab"
    and fit: "(2*(4*B)+10)*(2*(4*B)+10)*(2*(4*B)+10) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and side: "A.side_memory t store0" and work: "A.build_memory X (4*B) p w0"
    and bud: "t + pair_limit X \<le> 4*B" "p + pair_limit X \<le> 4*B"
  shows "A.make_at TYPE('l) X Ps store0 w0 \<le>
    SPECT (emb (A.pair_result X Ps (t+pair_limit X) (4*B) (p+pair_limit X)) (lift_acost (pair_limit X *m Kmake_pair)))"
proof -
  note bound = pair_fit[OF SQ]
  note const = candidate_constants(1)[OF diam(1) dmax C]
  note a = add_left_mono[OF bound(3), of t] and w = add_left_mono[OF bound(2), of p]
  note run = A.make_pair[OF dom(1,3) enabled(2,1) ml bt const fit ps side work order_trans[OF a bud(1)] order_trans[OF w bud(2)]]
  show ?thesis by (rule spec_postK[OF spec_moreK[OF run bound(1)]], rule A.pair_result_mono[OF _ a w], assumption)
qed

lemmas pair_call_llvm = llvm_costed_refinement[OF
    wmake_pair_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] pair_call]

end

end
