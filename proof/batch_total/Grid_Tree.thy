section \<open>The two-grid correction tree with band subtrees collapsed\<close>
theory Grid_Tree
  imports "Mikan_Batch_Signed.Grid_Public"
begin

context word_rows
begin

abbreviation "grid_tau \<equiv> ((2::nat)^grid_exponent bandb)"

abbreviation "grid_factor \<equiv> ((2::nat)^bandb)^4"

fun grid_calls where
  "grid_calls c 0 X incoming = Call X (min incoming (4*card X)) []"
| "grid_calls c (Suc k) X incoming = (let d = min incoming (4*card X) in
     if X = {} \<or> \<not> grid_enabled X \<or>
       trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
       \<or> card X \<le> 16 \<or> d < 2 then Call X d []
     else Call X d (map (\<lambda>(K,e). grid_calls c k K e)
       (filter (\<lambda>(K,e). K \<noteq> {}) (deep_requests (grid_shape_at c X d)))))"

lemma grid_calls_top:
  "piece (grid_calls c k X incoming) = X"
  "dpar (grid_calls c k X incoming) = min incoming (4*card X)"
  by (cases k; simp add: Let_def)+

context
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "\<And>u v. (u,v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
begin

lemma grid_calls_ok:
  assumes root: "X \<subseteq> V" "1 \<le> incoming" "call_inv edges c X incoming" "X \<noteq> {}"
    and at: "s \<in> Recursion_Cost.subtrees (grid_calls c k X incoming)"
  shows "piece s \<subseteq> V \<and> piece s \<noteq> {} \<and> 1 \<le> dpar s \<and>
    dpar s \<le> 4*card (piece s) \<and> call_inv edges c (piece s) (dpar s) \<and>
    (children s \<noteq> [] \<longrightarrow> 2 \<le> dpar s \<and> grid_enabled (piece s) \<and>
      map (\<lambda>i. (piece i,dpar i)) (children s) =
        map (\<lambda>(K,e). (K,min e (4*card K)))
          (filter (\<lambda>(K,e). K \<noteq> {}) (deep_requests (grid_shape_at c (piece s) (dpar s)))))"
using root at
proof (induction k arbitrary: X incoming s)
  case 0
  have f: "finite X" using 0(1) by (rule finite_subset) simp
  have "1 \<le> card X" using f 0(4) by (simp add: Suc_le_eq card_gt_0_iff)
  then show ?case using 0 call_inv_clip[OF 0(3)] by (simp add: Recursion_Cost.subtrees.simps)
next
  case (Suc k)
  let ?d = "min incoming (4*card X)"
  let ?go = "grid_enabled X \<and>
      trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) = potential_ops.GMore
        \<and> 16 < card X \<and> 2 \<le> ?d"
  let ?ks = "filter (\<lambda>(K,e). K \<noteq> {}) (deep_requests (grid_shape_at c X ?d))"
  have fin: "finite X" using Suc.prems(1) by (rule finite_subset) simp
  have c1: "1 \<le> card X" using fin Suc.prems(4) by (simp add: Suc_le_eq card_gt_0_iff)
  have inv: "call_inv edges c X ?d" by (rule call_inv_clip[OF Suc.prems(3)])
  have d: "1 \<le> ?d" "?d \<le> 4*card X" using c1 Suc.prems(2) by simp_all
  show ?case
  proof (cases ?go)
    case False
    have "grid_calls c (Suc k) X incoming = Call X ?d []" using False Suc.prems(4) by (auto simp: Let_def)
    then show ?thesis using Suc.prems d inv by (simp add: Recursion_Cost.subtrees.simps)
  next
    case True
    let ?kids = "map (\<lambda>(K,e). grid_calls c k K e) ?ks"
    have run: "\<not> (X = {} \<or> \<not> grid_enabled X \<or>
        trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
        \<or> card X \<le> 16 \<or> ?d < 2)"
      using True Suc.prems(4) by (simp only: not_less not_le de_Morgan_disj; blast)
    have eq: "grid_calls c (Suc k) X incoming = Call X ?d ?kids"
      by (simp only: grid_calls.simps Let_def if_not_P[OF run])
    have kids: "\<forall>(K,e)\<in>set ?ks. call_inv edges c K e \<and> K \<subseteq> X \<and> 1 \<le> e"
      using grid_shape_at_post[OF low Suc.prems(1,4) inv _ d(2)] True by auto
    show ?thesis
    proof (cases "s = Call X ?d ?kids")
      case True
      then show ?thesis using \<open>?go\<close> Suc.prems d inv
        by (simp add: map_map comp_def case_prod_unfold grid_calls_top)
    next
      case False
      then obtain K e where hit: "(K,e) \<in> set ?ks" and sub: "s \<in> Recursion_Cost.subtrees (grid_calls c k K e)"
        using Suc.prems(5) unfolding eq Recursion_Cost.subtrees.simps by auto
      have "K \<subseteq> V" "1 \<le> e" "call_inv edges c K e" "K \<noteq> {}"
        using hit kids Suc.prems(1) by auto
      then show ?thesis by (rule Suc.IH[OF _ _ _ _ sub])
    qed
  qed
qed

lemma grid_fallback_bill:
  assumes small: "\<not> grid_enabled X"
    and X: "X \<subseteq> V" "X \<noteq> {}" and incoming: "call_inv edges c X incoming" "1 \<le> incoming"
  shows "Recursion_Cost.tsum (call_work c) (band_calls c k X incoming) \<le> (7*2^25)*real grid_tau*real bandL*real (sum ((!) masses) X)"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  let ?m = "real (R.vol X)" and ?d = "real (min incoming (4*card X))"
  let ?b = "real bandb" and ?L = "real bandL"
  let ?price = "(143/128)*reconstruction_price ?L ?m ?d + Phi ?L ?m ?d"
  have L: "1 \<le> ?L" by (simp add: band_levels_def)
  have bp: "1 \<le> ?b" by (simp add: band_bits_def)
  have mn: "1 \<le> R.vol X" by (rule R.vol_pos[OF X])
  have m: "1 \<le> ?m" "log 2 ?m \<le> ?L"
    using of_nat_mono[OF mn, where 'a=real] R.log_vol_le[OF X] by (simp_all only: of_nat_1)
  have dcap: "min incoming (4*card X) \<le> 4*R.vol X"
    using R.card_le_vol[OF X(1)] by simp
  have fin: "finite X" by (rule R.finite_sub[OF X(1)])
  have "1 \<le> card X" using X(2) fin by (simp add: Suc_le_eq card_gt_0_iff)
  then have d: "1 \<le> ?d" "?d \<le> 4*?m"
    using incoming(2) of_nat_mono[OF dcap, where 'a=real] by simp_all
  let ?t = "real grid_tau"
  have tp: "1 \<le> ?t" by simp
  have small_nat: "R.vol X \<le> (2::nat)^(2*grid_tau)" using small unfolding grid_enabled_def R.vol_def by simp
  have small_real: "?m \<le> (2::real)^(2*grid_tau)"
    using of_nat_mono[OF small_nat, where 'a=real] by simp
  have "log 2 ?m \<le> log 2 ((2::real)^(2*grid_tau))"
    by (rule iffD2[OF log_le_cancel_iff[OF _ _ _] small_real]) (use m(1) in auto)
  also have "\<dots> = 2*?t" by (simp add: log_nat_power)
  also have "\<dots> \<le> 4*?t" using tp by linarith
  finally have logm: "log 2 ?m \<le> 4*?t" .
  have logd: "log 2 ?d \<le> 3*?L"
  proof -
    have positive: "0 < ?d" "0 < 4*?m" using d(1) m(1) by linarith+
    have two: "(1::real) < 2" by simp
    have "log 2 ?d \<le> log 2 (4*?m)" by (rule iffD2[OF log_le_cancel_iff[OF two positive] d(2)])
    also have "\<dots> = 2 + log 2 ?m"
    proof -
      have l4: "log 2 (4::real) = 2" using log_pow_cancel[of "2::real" 2] by simp
      show ?thesis using m by (simp add: log_mult l4)
    qed
    also have "\<dots> \<le> 3*?L" using L m(2) by linarith
    finally show ?thesis .
  qed
  have price: "?price \<le> 7*?t*?m"
    by (rule small_subtree_price[OF _ tp m(1) logm m(2) d logd]) (use L in simp)
  have "Recursion_Cost.tsum (call_work c) (band_calls c k X incoming) \<le> (2^25*?L/?b)*?price"
    using band_subtree_bill[OF low X incoming, where k=k] unfolding R.vol_def .
  also have "\<dots> \<le> (2^25*?L/?b)*(7*?t*?m)"
    by (rule mult_left_mono[OF price]) (use L bp in simp)
  also have "\<dots> = (7*2^25)*?t*?L*?m/?b" by (simp add: divide_inverse mult_ac)
  also have "\<dots> \<le> (7*2^25)*?t*?L*?m" proof -
    have "0 < ?b" using bp by linarith
    then show ?thesis by (subst pos_divide_le_eq, assumption) (use mult_left_mono[OF bp, of "(7*2^25)*?t*?L*?m"] in simp)
  qed
  finally show ?thesis unfolding R.vol_def .
qed

end

end

end
